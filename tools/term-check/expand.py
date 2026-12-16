"""Beta-expand an identity proof or its type while preserving its validity."""

import json
from pathlib import Path
import sys

source, output = map(Path, sys.argv[1:])
lines = source.read_text().splitlines()
last = json.loads(lines.pop())["thm"]
next_id = 1 + max((json.loads(line).get("ie", -1) for line in lines))
for field in ("value", "type"):
    new = []

    def node(tag, data):
        index = next_id + len(new)
        new.append({"ie": index, tag: data})
        return index

    domain = last["type"] if field == "value" else node("sort", 0)
    identity = node("lam", {"name": 0, "body": node("bvar", 0),
                            "type": domain, "binderInfo": "default"})
    replacement = node("app", {"fn": identity, "arg": last[field]})
    new.append({"thm": {**last, field: replacement}})
    with (output / (field + ".jsonl")).open("x") as f:
        f.write("\n".join(lines + [json.dumps(row) for row in new]) + "\n")
