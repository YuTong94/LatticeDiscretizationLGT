"""Fetch and verify the pinned source archives. This tool is independent of Lake."""

import argparse
import hashlib
from pathlib import Path, PurePosixPath
import tarfile
import tempfile
import urllib.request

# Alias, repository, commit, Git tree, path prefix of the submitted package,
# number of entries in SOURCES.sha256, SHA-256 of the observed download.
PINS = [
    ("OpenAI-YM", "OpenAI-YM-20261028",
     "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
     "7f4a40cdb1b5fc1586d9a2619be308dd28f45fe9", "", 9507,
     "2bca0cb4561b6e8cc78415b75733c05531a5c7d1e8155c33c8711134dd07655b"),
    ("Nov", "OpenAI-YM-20261104",
     "c1bb5a5566b2bad9d593980d470439f815895317",
     "2199e4c9b87901b5047cd25db546940d077d470b", "", 37673,
     "9055ae7fe7aef4f0719c48e88dbf19999c5f720ebabc96f0b623be9ea8ef96c5"),
    ("Review", "YM",
     "319ecd5274241200b27bb5b143a59133fd670ea6",
     "e47d5f4db93323e2c57895d84023f4008946eb36",
     "submissions/openai-20261028/submission/", 9507,
     "2b3268637fa948c9e7de9421d81fbc559a87376dde72ca22fdff7a162c1f7501"),
]


def git_id(kind, data):
    header = kind + b" " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).digest()


def git_tree(entries):
    """Git sorts a subdirectory as though its name ended with a slash."""
    result = {}
    for key, value in entries.items():
        name = key.encode()
        if isinstance(value, dict):
            result[name + b"/"] = b"40000 " + name + b"\0" + git_tree(value)
        else:
            result[name] = b"100644 " + name + b"\0" + value
    return git_id(b"tree", b"".join(result[k] for k in sorted(result)))


def verify(archive, pin):
    alias, repo, commit, tree, prefix, count, digest = pin
    entries, hashes, manifest = {}, {}, b""
    with tarfile.open(archive, "r|gz") as bundle:
        for member in bundle:
            path = PurePosixPath(member.name)
            if (path.is_absolute() or ".." in path.parts or not path.parts
                    or path.parts[0] != repo + "-" + commit):
                raise ValueError(member.name)
            if member.isdir():
                continue
            if not member.isfile() or member.mode & 0o111 or len(path.parts) < 2:
                raise ValueError(member.name)
            data = bundle.extractfile(member).read()
            relative = "/".join(path.parts[1:])
            if relative in hashes:
                raise ValueError("duplicate member " + relative)
            hashes[relative] = hashlib.sha256(data).hexdigest()
            parent = entries
            for part in path.parts[1:-1]:
                parent = parent.setdefault(part, {})
            parent[path.name] = git_id(b"blob", data)
            if relative == prefix + "SOURCES.sha256":
                manifest = data
    if git_tree(entries).hex() != tree:
        raise ValueError("Git tree mismatch in " + repo)
    lines = manifest.decode("utf-8").splitlines()
    if len(lines) != count:
        raise ValueError("manifest size mismatch in " + repo)
    for line in lines:
        expected, filename = line.split("  ", 1)
        if hashes[prefix + filename] != expected:
            raise ValueError("source mismatch in " + filename)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        print(alias, "has different archive packaging with a matching Git tree")
    print(repo, commit, "Git tree OK,", count, "manifest entries OK")
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory for the three .tar.gz archives")
    parser.add_argument("--fetch", action="store_true", help="download missing archives")
    args = parser.parse_args()
    if args.fetch:
        args.directory.mkdir(parents=True, exist_ok=True)
    manifests = {}
    for pin in PINS:
        alias, repo, commit = pin[:3]
        archive = args.directory / (alias + ".tar.gz")
        if not archive.exists() and args.fetch:
            url = f"https://codeload.github.com/yang-mills-group/{repo}/tar.gz/{commit}"
            with tempfile.TemporaryDirectory(dir=args.directory) as work:
                tmp = Path(work) / archive.name
                urllib.request.urlretrieve(url, tmp)
                manifests[alias] = verify(tmp, pin)
                archive.hardlink_to(tmp)
        else:
            manifests[alias] = verify(archive, pin)
    if manifests["OpenAI-YM"] != manifests["Review"]:
        raise ValueError("the two October manifests differ")
    print("October and review manifests are identical")


if __name__ == "__main__":
    main()
