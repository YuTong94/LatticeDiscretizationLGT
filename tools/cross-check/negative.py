"""Replace the final proof of an elementary identity by its proposition."""

import json
from pathlib import Path
import sys

source, target = map(Path, sys.argv[1:])
rows = source.read_text().splitlines()
last = json.loads(rows[-1])
thm = last["thm"]
if thm["value"] == thm["type"]:
    raise ValueError("the final term already equals its type")
# This keeps all identifiers, types, references and universe data unchanged.
thm["value"] = thm["type"]
rows[-1] = json.dumps(last, separators=(",", ":"))
with target.open("x") as output:
    output.write("\n".join(rows) + "\n")
