"""Access to an explicitly pinned second worker is confined to the admitted seals."""

import re
from proof import PINS, VERSION, key, load, require, digest, tools
from plan import PLAN

HEX = re.compile(r"[0-9a-f]{64}")


def local_stamp(work):
    binary = load(work / "binary.json")
    require(
        digest(work / "emit") == binary["emit"] and binary["test"]["sha"] == PINS["extremes"],
        "exporter check",
    )
    return dict(kernel=tools(), emit=binary["emit"], control=binary["test"]["sha"])


def check_stamp(stamp, sha):
    require(
        key(stamp) == sha
        and stamp["control"] == PINS["extremes"]
        and stamp["kernel"]["version"] == VERSION
        and all(
            HEX.fullmatch(v)
            for v in [stamp["kernel"]["nanoda"], stamp["kernel"]["catalog"], stamp["emit"]]
        ),
        "unapproved transfer platform",
    )
    return stamp


def page_stamp(base, folder, tag, local):
    origin = folder / "origin.json"
    if not origin.exists():
        return local
    source = load(origin)
    pin = source["pin"]
    require(HEX.fullmatch(pin), "unknown transfer")
    grant = load(base / "peers" / (pin + ".json"))
    require(
        grant["plan"] == PLAN
        and grant["pin"] == pin
        and key(grant) == source["grant"]
        and key(load(folder / "sealed.json")) == grant["pages"][tag],
        "import outside the pinned receipt set",
    )
    return check_stamp(grant["stamp"], grant["platform"])


def worker_roles(base, plan):
    """Use the original assignment, separate from the proposed handoff archives."""
    from routes import NAMES, validate

    path = base / "assignment.json"
    if not path.exists():
        require(not (base / "assign/original").exists(), "missing original assignment")
        return {}
    route = load(path)
    if route["role"] != "original":
        require(not (base / "assign/original").exists(), "changed original role")
        return {}
    schedule = validate(plan, route["allocation"])
    return {t: role for role in NAMES for t in schedule[role]}


def check_role(base, folder, tag, role, stamp, local):
    """Bind the final ledger to the same external approval used at admission."""
    if role != "original":
        require((folder / "origin.json").is_file(), "missing handoff record")
    if role != "linux":
        require(stamp == local, "unexpected toolchain for a local page")
        return
    approval = load(base / "assign/linux-platform.json")
    check_stamp(stamp, approval["platform"])
    source = load(base / "transfers" / (tag + ".json"))
    received = load(folder / "input.json.gz")
    del received["scan"]
    require(
        source["tag"] == tag and source["source"] == received,
        "receipt does not match the retained local export",
    )
    require(load(folder / "sealed.json")["peak_mb"] <= 4000, "oversized Linux page")
