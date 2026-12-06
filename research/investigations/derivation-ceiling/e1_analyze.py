"""E1 version 2 analysis (research/investigations/derivation-ceiling): reads
the shadow derivation's counter file and prints the tables that DESIGN.md's
"Version 2" criteria read. Experiment-branch tool; it runs inside the E1
collection test.

Usage: python3 -B e1_analyze.py ROWS.tsv
"""

import collections
import csv
import json
import sys
from pathlib import Path

CONFIGS = ("baseline", "chosen")

NUMBERS = (
    "queries", "refuted", "root_refuted", "atoms", "instances", "n1", "n3",
    "max_cases", "nodes", "max_depth", "probes_root", "probes_below", "decided",
    "split_choice", "split_read", "split_excl", "split_diseq", "theory_calls",
    "theory_lits", "theory_terms", "open_joins", "near_joins", "ref_nodes",
    "form_ns", "judge_ns", "ref_ns", "walk_ns",
)

LINEAR_STEPS = {
    "SourceBound", "SourceDistinct", "SourceGoal", "TransitiveBound",
    "StrengthenedBound", "SubsumedBound", "Equality", "DisequalityFromStrictBound",
    "GoalProjection", "L0Contradiction", "GoalContradiction", "IntegerDomain",
    "ConversionDomain", "AffineConsequence", "GoalNormalization",
    "GoalAffineConsequence", "BooleanIntroduction", "BooleanLiteral",
    "MaterializedBound", "MaterializedDistinct", "MaterializedGoal",
    "RequirementAffineImage", "IntegerExclusion", "implicit",
}
QUOTIENT_STEPS = {"UnsignedDivisionProduct"}
ORIGIN_STEPS = {"OriginTransport", "OriginEquality", "OriginProjection", "LetOrigin"}
JOIN_STEPS = {"JoinBound", "JoinDistinct", "JoinGoal", "JoinContradiction",
              "TransportedHeaderRelation"}
CALLEE_STEPS = {"PostconditionCall", "PostconditionDirectResult", "ResultTransport",
                "ContractCall"}
INVARIANT_ROUTES = {"auto-invariant", "loop-induction"}


def step_names(route):
    return {tag.split(":")[0] for tag in route.split("+")}


def route_item(route):
    """Classes 3 and 4 of criterion (1), by the ordinary proof's steps, or
    None. An S7 result range (items 1 and 2) comes first; then a quotient
    product (items 3 and 4: the ledger has no step of its own for item 3's
    power atom), an origin step (item 5) and a written certificate (item 8).
    Item 6's float decoding has no ledger step of its own."""
    names = step_names(route)
    if "OperationFact" in names:
        return "class 3: item 1/2 (S7 fact) not recovered by the remedy"
    if names & QUOTIENT_STEPS:
        return "class 4: item 3 or 4 (quotient product)"
    if names & ORIGIN_STEPS:
        return "class 4: item 5 (origin)"
    if route == "certificate":
        return "class 4: item 8 (written certificate)"
    return None


def ninth_group(route):
    names = step_names(route)
    if names & CALLEE_STEPS:
        return "ninth kind: callee postconditions and contracts"
    if route in INVARIANT_ROUTES or any("Invariant" in name for name in names):
        return "ninth kind: invariant routes"
    if names & JOIN_STEPS:
        return "ninth kind: ordinary join routes"
    if names <= LINEAR_STEPS:
        return "ninth kind: linear routes, facts the walk lacks"
    return "ninth kind: other routes"


def read(path):
    with open(path, newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t", quoting=csv.QUOTE_NONE)
        rows = list(reader)
    for row in rows:
        for column in NUMBERS:
            value = row.get(column)
            row[column] = int(value) if value not in ("", None) else 0
    return rows


def key(row):
    return (row["label"], row["scope"], row["function"], row["record"],
            row["kind"], row["site"])


def proved(row):
    return row is not None and row["shadow"] == "proved"


def splits(row):
    return row["split_choice"] + row["split_read"] + row["split_excl"] + row["split_diseq"]


def quantiles(values):
    if not values:
        return "n=0"
    values = sorted(values)
    pick = lambda q: values[min(len(values) - 1, int(q * (len(values) - 1)))]
    return (f"n={len(values)} sum={sum(values)} p50={pick(0.5)} p90={pick(0.9)}"
            f" p99={pick(0.99)} p999={pick(0.999)} max={values[-1]}")


def consistent(rows):
    """Every batch (one function's shadow walk in one configuration) holds
    one row per obligation record, as many as its total row states."""
    totals = {}
    counted = collections.Counter()
    for row in rows:
        if row["kind"] == "records-total":
            totals[row["batch"]] = int(row["site"])
        elif row["kind"] not in ("range-clause", "join"):
            counted[row["batch"]] += 1
    bad = [batch for batch, total in totals.items() if counted[batch] != total]
    bad += [batch for batch in counted if batch not in totals]
    return bad


def short(row):
    return (f"{row['label']} {row['function']} #{row['record']} {row['kind']}"
            f" {row['site'].split(' @')[-1]}")


def main(path):
    rows = read(path)
    print(f"rows {len(rows)}")
    bad = consistent(rows)
    if bad:
        print(f"record count mismatch in {len(bad)} batches: {sorted(bad)[:10]}")
        sys.exit(2)
    print(f"record counts consistent over {len({row['batch'] for row in rows})} batches")
    joins = [row for row in rows if row["kind"] == "join" and row["prelude"] != "1"
             and row["config"] == "chosen"]
    rows = [row for row in rows if row["kind"] not in ("records-total", "join")]
    by_config = {config: {} for config in CONFIGS}
    skipped = collections.Counter()
    for row in rows:
        if row["prelude"] == "1":
            skipped["prelude"] += 1
            continue
        table = by_config.setdefault(row["config"], {})
        k = key(row)
        if k in table:
            skipped[f"repeat {row['config']}"] += 1
        table[k] = row
    print("skipped", dict(skipped))
    base, chosen = by_config["baseline"], by_config["chosen"]

    for config in CONFIGS:
        table = by_config[config]
        print(f"\n== {config}: {len(table)} records")
        summary = collections.Counter()
        for row in table.values():
            summary[(row["kind"].split("#")[0], row["ordinary"], row["shadow"].split(":")[0],
                     row["reference"] if config == "chosen" else "")] += 1
        for (kind, ordinary, shadow, reference), count in sorted(summary.items()):
            print(f"  {kind:26} ordinary={ordinary:10} shadow={shadow:13}"
                  f"{' reference=' + reference if reference else ''} {count}")

    criterion_one(base, chosen)
    both_ways(base, chosen)
    conditions(chosen)
    work(chosen, joins)
    times(base, chosen, joins)
    verdicts(chosen)
    probes(base, chosen)


def today_proved(k, row, base):
    """Ordinary entailment discharges it; a range clause, the baseline proves it."""
    if row["kind"] == "condition":
        return False
    if row["kind"] == "range-clause":
        return proved(base.get(k))
    return row["ordinary"] == "proved"


def criterion_one(base, chosen):
    print("\n== criterion (1): today-proved, chosen-unproved")
    population = [k for k, row in chosen.items() if today_proved(k, row, base)]
    kept = [k for k in population if proved(chosen[k])]
    classes = collections.Counter()
    members = collections.defaultdict(list)
    for k in population:
        row = chosen[k]
        if proved(row):
            continue
        shadow = row["shadow"]
        if row["reference"] == "proved":
            label = "class 1: out of reach (the reference proves it)"
        elif proved(base.get(k)):
            label = "class 2: lost under the remedy (the baseline proves it)"
        elif route_item(row["route"]):
            label = route_item(row["route"])
        elif shadow.startswith("inconclusive") or shadow in ("unreached", "pending"):
            label = "class 5: walk gap: " + shadow
        elif shadow.startswith("not-posed"):
            label = "class 6: not posed: " + row["kind"].split("#")[0]
        else:
            label = ninth_group(row["route"])
        classes[label] += 1
        members[label].append(row)
    print(f"  today-proved records {len(population)}; chosen proves {len(kept)};"
          f" classified {sum(classes.values())}")
    for label, count in sorted(classes.items()):
        print(f"  {label:66} {count}")
    if len(kept) + sum(classes.values()) != len(population):
        print("  INSTRUMENT: the classes do not sum to the population")
    for label in sorted(members):
        if label.startswith(("class 1", "class 2", "class 3", "class 4", "class 5")):
            print(f"  -- {label}")
            for row in members[label][:12]:
                print(f"    {short(row)} reference={row['reference']}"
                      f" open/near={row['open_joins']}/{row['near_joins']}"
                      f" probes={row['probes_root']}/{row['probes_below']}"
                      f" route={row['route'][:50]} notes={row['notes'][:40]}")
    grouped = collections.Counter()
    for label in members:
        if label.startswith("ninth"):
            for row in members[label]:
                grouped[(label, row["kind"].split("#")[0])] += 1
    print("  ninth kind by kind of record:")
    for (label, kind), count in sorted(grouped.items()):
        print(f"    {label:52} {kind:24} {count}")
    labels = collections.Counter(row["label"].split(":")[0] if ":" in row["label"] else "case"
                                 for label in members if label.startswith("class 1")
                                 for row in members[label])
    print(f"  class 1 by family: {dict(labels)}")


def both_ways(base, chosen):
    print("\n== chosen and reference, both ways (records the chosen walk judged)")
    pairs = collections.Counter()
    odd = []
    for row in chosen.values():
        if row["kind"] == "condition" or row["queries"] == 0:
            continue
        capped = "reference-capped" in row["notes"]
        pairs[(row["shadow"].split(":")[0], row["reference"], capped)] += 1
        if proved(row) and row["reference"] != "proved" and not capped:
            odd.append(row)
    for (shadow, reference, capped), count in sorted(pairs.items()):
        print(f"  chosen={shadow:13} reference={reference:9} capped={capped!s:5} {count}")
    print(f"  chosen proves, reference does not, uncapped: {len(odd)}")
    for row in odd[:20]:
        print(f"    ODD {short(row)} notes={row['notes']}")
    flagged = [row for k, row in chosen.items()
               if row["kind"] not in ("range-clause", "condition")
               and row["ordinary"] == "unproved" and proved(row)]
    print(f"  chosen proves, ordinary entailment does not: {len(flagged)}")
    for row in sorted(flagged, key=lambda row: (row["label"], row["function"]))[:25]:
        print(f"    MORE {short(row)} rule={row['rule']}")
    base_more = [row for k, row in base.items()
                 if row["kind"] not in ("range-clause", "condition")
                 and row["ordinary"] == "unproved" and proved(row)]
    print(f"  baseline proves, ordinary entailment does not: {len(base_more)}")


def conditions(chosen):
    print("\n== [OP-5] conditions: today's answer, the bounds alone, the reference")
    table = collections.Counter()
    for row in chosen.values():
        if row["kind"] == "condition":
            table[(row["ordinary"], row["shadow"], row["reference"])] += 1
    for (ordinary, bounds, reference), count in sorted(table.items()):
        print(f"  today={ordinary:10} bounds={bounds:14} reference={reference:14} {count}")
    shown = [row for row in chosen.values() if row["kind"] == "condition"
             and (row["ordinary"] == "decided") != row["shadow"].startswith("decided")]
    print(f"  differing from today: {len(shown)}")
    for row in shown[:20]:
        print(f"    COND {short(row)} today={row['ordinary']} bounds={row['shadow']}"
              f" reference={row['reference']}")


def work(chosen, joins):
    print("\n== work of the chosen rule, per record judged (data; no ceiling)")
    posed = [row for row in chosen.values() if row["kind"] != "condition" and row["queries"] > 0]
    for column in ("atoms", "instances", "n1", "n3", "probes_root", "probes_below", "decided",
                   "split_choice", "split_read", "split_excl", "split_diseq", "theory_calls",
                   "theory_lits", "theory_terms", "open_joins", "near_joins", "nodes",
                   "max_depth", "ref_nodes"):
        print(f"  {column:13} {quantiles([row[column] for row in posed])}")
    print(f"  judge_us      {quantiles([row['judge_ns'] // 1000 for row in posed])}")
    print(f"  form_us       {quantiles([row['form_ns'] // 1000 for row in posed])}")
    print(f"  reference_us  {quantiles([row['ref_ns'] // 1000 for row in posed])}")
    alone = [row for row in posed if proved(row) and row["root_refuted"] == row["queries"]]
    split = [row for row in posed if proved(row) and splits(row) > 0]
    print(f"  proved records: {sum(1 for row in posed if proved(row))};"
          f" by the root's saturation alone: {len(alone)}; with a split: {len(split)}")
    kinds = collections.Counter()
    for row in split:
        for column in ("split_choice", "split_read", "split_excl", "split_diseq"):
            if row[column]:
                kinds[column] += 1
    print(f"  proved records that split, by kind: {dict(kinds)}")
    print(f"\n== joins of the chosen walk: {len(joins)}")
    parsed = []
    for row in joins:
        fields = dict(pair.split("=") for pair in row["site"].split(";"))
        parsed.append({name: int(value) for name, value in fields.items()})
    for column in ("arms", "places", "forms", "projections", "bounds", "offered",
                   "max_literals", "max_atoms", "over_ceiling"):
        print(f"  {column:13} {quantiles([join[column] for join in parsed])}")
    print(f"  join_us       {quantiles([join['ns'] // 1000 for join in parsed])}")
    slow = sorted(zip(parsed, joins), key=lambda pair: -pair[0]["ns"])[:8]
    for join, row in slow:
        print(f"    SLOW JOIN {join['ns'] / 1e6:.1f} ms {row['label']} {row['function']}"
              f" {row['record']} {row['site']}")


def times(base, chosen, joins):
    print("\n== time (shared runner; ranks, not a benchmark)")
    for name, table in (("baseline", base), ("chosen", chosen)):
        form = sum(row["form_ns"] for row in table.values())
        judge = sum(row["judge_ns"] for row in table.values())
        walks = {}
        for row in table.values():
            walks[(row["label"], row["scope"], row["function"])] = row["walk_ns"]
        print(f"  {name}: form {form / 1e9:.2f} s, judge {judge / 1e9:.2f} s,"
              f" walks {sum(walks.values()) / 1e9:.2f} s")
    reference = sum(row["ref_ns"] for row in chosen.values())
    join_ns = 0
    for row in joins:
        if row["config"] == "chosen":
            join_ns += int(dict(pair.split("=") for pair in row["site"].split(";"))["ns"])
    print(f"  reference (uncounted in the chosen time): {reference / 1e9:.2f} s;"
          f" chosen joins: {join_ns / 1e9:.2f} s")
    rows = sorted((row for row in chosen.values() if row["kind"] != "condition"),
                  key=lambda row: -(row["form_ns"] + row["judge_ns"]))
    for row in rows[:10]:
        print(f"  SLOW {short(row)[:110]} form_ms={row['form_ns'] / 1e6:.1f}"
              f" judge_ms={row['judge_ns'] / 1e6:.1f} ref_ms={row['ref_ns'] / 1e6:.1f}"
              f" atoms={row['atoms']} probes={row['probes_root']}/{row['probes_below']}"
              f" splits={splits(row)} shadow={row['shadow']}")


def declared():
    """Each conformance case's declared verdict, by id."""
    manifest = Path(__file__).resolve().parents[3] / "tests/conformance/manifest.jsonl"
    out = {}
    for line in manifest.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        case = json.loads(line)
        if "id" in case and "expect" in case:
            out[case["id"]] = case["expect"]["kind"]
    return out


def verdicts(chosen):
    """Per program, today's verdict from its records, the handoff (every
    record proved by ordinary entailment or the chosen rule) and the chosen
    rule alone (every posed record proved by it, no condition its bounds
    decide); an unposed record keeps its ordinary answer."""
    expect = declared()
    print("\n== verdicts per program, chosen configuration")
    per_label = collections.defaultdict(lambda: {"handoff": True, "alone": True,
                                                 "unposed": False, "today": True})
    for row in chosen.values():
        state = per_label[row["label"]]
        kind = row["kind"]
        if kind == "range-clause":
            continue
        if kind == "condition":
            state["today"] &= row["ordinary"] != "decided"
            state["handoff"] &= row["ordinary"] != "decided"
            state["alone"] &= not row["shadow"].startswith("decided")
            continue
        ordinary_ok = row["ordinary"] == "proved"
        state["today"] &= ordinary_ok
        state["handoff"] &= ordinary_ok or proved(row)
        if row["shadow"].startswith("not-posed"):
            state["unposed"] = True
            state["alone"] &= ordinary_ok
        else:
            state["alone"] &= proved(row)
    table = collections.Counter()
    changed = collections.defaultdict(list)
    for label, state in per_label.items():
        if label.startswith("probe:"):
            continue
        if label.startswith(("program:", "app:")):
            want = "accept"
        else:
            want = {"run": "accept", "accept": "accept", "reject": "reject"}.get(
                expect.get(label, "?"), "other")
        family = label.split(":")[0] if ":" in label else "case"
        today = "accept" if state["today"] else "reject"
        for verdict in ("today", "handoff", "alone"):
            got = "accept" if state[verdict] else "reject"
            table[(f"{verdict} {family}", want, got)] += 1
            if verdict != "today" and got != today:
                changed[f"{verdict} {family} today={today} reached={got}"].append(label)
    for (verdict, want, got), count in sorted(table.items()):
        print(f"  {verdict:20} declared={want:7} reached={got:7} {count}")
    for name, labels in sorted(changed.items()):
        print(f"  {name}: {len(labels)}: {' '.join(sorted(labels)[:25])}")


def probes(base, chosen):
    print("\n== criterion (5): version 1's probes (the question probes: e1_probes)")
    for k in sorted(k for k in chosen if k[0].startswith("probe:")
                    and not k[0].startswith("probe:q-") and k[4] != "condition"):
        row = chosen[k]
        print(f"  {k[0][6:]:32} #{k[3]:3} {k[4][:22]:22} ordinary={row['ordinary']:9}"
              f" baseline={(base.get(k) or {}).get('shadow', '-')[:14]:14}"
              f" chosen={row['shadow'][:14]:14} reference={row['reference']}")


if __name__ == "__main__":
    main(sys.argv[1])
