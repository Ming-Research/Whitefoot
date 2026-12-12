"""Independent comparisons for the expansion experiment's normalized result rows.

Compiler output and graph traversal use different local indices. Callers pass
resolved, comparable keys here, including the phase and site on each edge.
The timing harness has no way to check sets of requests or refusal witnesses.
"""

from copy import deepcopy
from math import isfinite


class Mismatch(ValueError):
    pass


def expect(label, actual, expected):
    if actual != expected:
        raise Mismatch(f"{label}: got {actual!r}, expected {expected!r}")


def same_members(label, actual, expected):
    for direction, difference in (("missing", expected - actual), ("extra", actual - expected)):
        if difference:
            raise Mismatch(f"{label}: {direction} {min(difference, key=repr)!r}")


def reconcile(observed, modeled):
    # Multiplicities belong in the work counters. Two calls at distinct sites
    # are distinct edges even if both reach the very same instance.
    same_members("request", set(observed), set(modeled))


def check_limits(row, eligible, arrivals, union, minimum_b, minimum_c):
    same_members("eligible", set(row["eligible"]), set(eligible))
    same_members("origins", set(row["arrivals"]), set(arrivals))
    for site, vectors in arrivals.items():
        same_members(f"vectors at {site}", set(row["arrivals"][site]), set(vectors))
    same_members("union", set(row["union"]), set(union))
    expect("B", row["B"], minimum_b)
    expect("C", row["C"], minimum_c)


def check_walk(row, limit, expected):
    # An early refusal need only show enough distinct arrivals at the target.
    # Do not demand an exhaustive trace of the suffix it avoided.
    if expected is None:
        expect("walk", row["outcome"], "complete")
        expect("pending", row["pending"], 0)
        return
    expect("walk", row["outcome"], "excess")
    witness = row["witness"]
    expect("witness length", len(witness), limit + 1)
    expect("distinct witness", len(set(witness)), limit + 1)
    same_members("witness", set(witness), set(expected))


def check_reading(row, fields):
    for field in fields:
        if field not in row:
            raise Mismatch(f"absent {field}")
        value = row[field]
        if type(value) not in (float, int) or not isfinite(value) or value < 0:
            raise Mismatch(f"bad {field}: {value!r}")


def check_callback(row, called):
    expect("component", row["component"], True)
    expect("caller", row["caller"], "accept")
    expect("execution", row["execution"], called)
    expect("entry", row["entry"], "STOR-8" if called else "accept")


def check_pair(row, separate):
    # Written independently of the implementation's K calculation.
    if separate:
        check_limits(row, ("s", "t"), {"s": ("x", "y"), "t": ("z",)},
                     ("x", "y", "z"), 2, 2)
    else:
        check_limits(row, ("s", "t"), {"s": ("x", "y"), "t": ("x",)},
                     ("x", "y"), 2, 1)
    for name in ("A", "B1"):
        check_walk(row[name], 1, ("x", "y"))
    check_walk(row["C1"], 2, ("x", "y", "z") if separate else None)
    check_walk(row["B2"], 2, None)
    check_walk(row["C2"], 4, None)


def control():
    complete = {"outcome": "complete", "pending": 0}
    excess = {"outcome": "excess", "witness": ["x", "y"]}
    # Each call to the same target keeps its own written position.
    requests = [("concrete", "f<u8>", site, "call", "g", "Left<u8>")
                for site in ("first", "second")]
    return {
        "requests": requests,
        "pair": {"eligible": ["s", "t"], "arrivals": {"s": ["x", "y"], "t": ["x"]},
                 "union": ["x", "y"], "B": 2, "C": 1,
                 "A": deepcopy(excess), "B1": deepcopy(excess),
                 "C1": deepcopy(complete), "B2": deepcopy(complete), "C2": deepcopy(complete)},
        "callback": {"component": True, "caller": "accept", "execution": False, "entry": "accept"},
        "steps": 2, "shared_terms": 1, "terminal": "CONST-1", "proof_roots": 0,
    }


def check_control(row):
    reconcile(row["requests"], control()["requests"])
    check_pair(row["pair"], False)
    check_callback(row["callback"], False)
    expect("step keys", row["steps"], 2)
    expect("shared child", row["shared_terms"], 1)
    expect("terminal", row["terminal"], "CONST-1")
    check_reading(row, ["proof_roots"])


def negative_controls():
    # A wrong reading must fail at the intended comparison. Each mutation
    # starts over so that an earlier failed comparison cannot hide another.
    mutations = [
        ("request: missing", ("requests",), control()["requests"][:1]),
        ("request: extra", ("requests",), control()["requests"] + [
            ("concrete", "f<u8>", "third", "call", "g", "Right<u8>")]),
        ("eligible", ("pair", "eligible"), ["s", "t", "unrelated"]),
        ("origins", ("pair", "arrivals"), {"s": ["x", "y"], "closed-late": ["x"]}),
        ("vectors at s", ("pair", "arrivals", "s"), ["x"]),
        ("union", ("pair", "union"), ["x", "y", "z"]),
        ("B", ("pair", "B"), 1),
        ("C", ("pair", "C"), 2),
        ("distinct witness", ("pair", "B1", "witness"), ["x", "x"]),
        ("pending", ("pair", "C1", "pending"), 1),
        ("component", ("callback", "component"), False),
        ("caller", ("callback", "caller"), "reject"),
        ("execution", ("callback", "execution"), True),
        ("step keys", ("steps",), 3),
        ("shared child", ("shared_terms",), 2),
        ("terminal", ("terminal",), "accept"),
        ("absent proof_roots", ("proof_roots",), None),
    ]
    for label, path, value in mutations:
        row = control()
        record = row
        for field in path[:-1]:
            record = record[field]
        if value is None:
            del record[path[-1]]
        else:
            record[path[-1]] = value
        try:
            check_control(row)
        except Mismatch as error:
            if not str(error).startswith(label):
                raise
            yield str(error)
        else:
            raise Mismatch(f"missed control {label}")


if __name__ == "__main__":
    failures = list(negative_controls())
    if failures:
        raise Mismatch("\n".join(failures))
