"""Writes `Fields.lean`: `Parses.lean` with each field of the two `LitFacts`
records proved by a theorem of its own, to time them apart."""
import re
src = open("proof/Whitefoot/SecondCaseProof/Parses.lean").read()
record = open("proof/Whitefoot/SyntaxProof/LiteralRecord.lean").read()
head = src[:src.index("set_option maxHeartbeats 4000000 in\nprivate theorem secondFacts")]
struct = record[record.index("structure LitFacts"):record.index("/-! ## Tokens and items")]
fields = re.findall(r"^  (\w+) : ", struct, re.M)
out = head + "set_option maxHeartbeats 4000000\nset_option Elab.async false\n"
for prefix, bs, items, offs in [("second", "secondCaseBytes", "secondCaseItems", "secondOffs"),
                                ("unbound", "unboundBytes", "secondCaseUnboundItems", "unboundOffs")]:
    for f in fields:
        body = struct[struct.index(f"  {f} : ") + len(f"  {f} : "):]
        end = re.search(r"\n  (/--|\w+ : )", body)
        statement = body[:end.start()] if end else body.rstrip()
        for name, value in [("bs", bs), ("items", items), ("ws", "secondWords"), ("offs", offs),
                            ("ranges", "secondRanges"), ("cut", "secondCut")]:
            statement = re.sub(rf"\b{name}\b", value, statement)
        out += f"\ntheorem {prefix}_{f} : {statement} := by\n  decide +kernel\n"
open("proof/Scratch/Fields.lean", "w").write(out + "\nend Kernel\n")
