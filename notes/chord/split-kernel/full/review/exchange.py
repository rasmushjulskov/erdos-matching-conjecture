"""Reconcile both copies of the Linux results and list refusals on each host.

Run on the quiet Linux worker with the standard library only. Bring its
stdout back separately from the result archives. On the Mac use --match
with that file. No write or lock in either input tree.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile


ALLOCATION = "2784e3ffcbbde745baa44583fd65eee8fb94fd08a7b2a2f4c71d7097b95d667b"
PLAN = "b99a769c7ddf3136d25b03acfc665e8e03f97b8e77ef73097f9fcb3b7356cd0e"
PLATFORM = "3e458467fbd824f0ed2b17f411bd43ecb83946de6984f743948bf67d98980de3"
PILOT = "7c938d83f2a5ae9a2b16fcf49b1b0e017c99479f5b59446394e4d92cc92665ef"


def key(obj):
    raw = json.dumps(
        obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False
    )
    return sha256(raw.encode()).hexdigest()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def require(ok, label):
    if not ok:
        raise ValueError(label)


def page(root, tag, home):
    result = root / ("transfers" if home else "workers/linux")
    folder = (root if home else result) / "proof" / tag
    data = (folder / "sealed.json").read_bytes()
    seal = json.loads(data)
    require(seal["page"] == tag and seal["plan"] == PLAN, "different seal " + tag)
    require(0 < seal["peak_mb"] <= 4000, "unexpected memory " + tag)
    archive = result / (tag + ".zip")
    pin = digest(archive)
    with ZipFile(archive) as z:
        info = json.loads(z.read("manifest.json"))
        require(
            info["plan"] == PLAN and key(info["stamp"]) == PLATFORM, "platform " + tag
        )
        require(info["pages"] == {tag: key(seal)}, "different export " + tag)
        require(z.read(tag + "/sealed.json") == data, "different archive seal " + tag)
    if home:
        require(read(folder / "origin.json")["pin"] == pin, "different return " + tag)
    marker = None
    if tag == "leaf-1077":
        require(pin == PILOT, "different pilot")
    else:
        record = read(result / "ready" / (tag + ".json"))
        require(record["stop"] > record["start"], "duration " + tag)
        require(
            (record["sha"], record["seal"], record["tag"], record["platform"])
            == (pin, key(seal), tag, PLATFORM),
            "different worker record " + tag,
        )
        for field, attr in (
            ("pieces", "pieces"),
            ("owners", "owners"),
            ("cpu", "cpu_s"),
            ("peak", "peak_mb"),
        ):
            require(record[field] == seal[attr], "wrong " + field + " " + tag)
        marker = key(record)
    return dict(
        archive=pin,
        seal=key(seal),
        ready=marker,
        owners=seal["owners"],
        pieces=seal["pieces"],
    )


def check(root, other=None, first=107):
    assignment = read(root / "workers/linux/assignment.json")
    routes = assignment["allocation"]
    require(assignment["role"] == "linux" and key(routes) == ALLOCATION, "allocation")
    tags = routes["linux"]
    require(len(set(tags)) == len(tags) == 107 and 0 < first <= len(tags), "scope")
    pages = {tag: page(root, tag, other is not None) for tag in tags[:first]}
    if first == len(tags):
        require(sum(p["owners"] for p in pages.values()) == 371172, "owner count")
    refused = sorted([*root.rglob("split.json"), *root.rglob("*.failure.json")])
    files = {str(f.relative_to(root)): digest(f) for f in refused}
    if other is None:
        return dict(linux=pages, refusals=files)
    require(other["linux"] == pages, "different Linux and Mac results")
    return dict(
        scope="complete" if first == len(tags) else "partial",
        pages=len(pages),
        digest=key(pages),
        pieces=sum(p["pieces"] for p in pages.values()),
        owners=sum(p["owners"] for p in pages.values()),
        linux_refusals=other["refusals"],
        mac_refusals=files,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--match", type=Path)
    parser.add_argument("--first", type=int, default=107)
    args = parser.parse_args()
    result = check(
        args.base.resolve(), read(args.match) if args.match else None, args.first
    )
    print(json.dumps(result, indent=2, sort_keys=True))
