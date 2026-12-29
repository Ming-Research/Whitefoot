import Fixtures.ReferentCombinations
import Whitefoot.DescribeProof.ReferentVersions.Remaining

/-! # Which binding does a call leave valid? (#2263) -/

namespace ReturnBinding

open Kernel Kernel.ReferentVersions Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

/-- CallEnded observes the final history and the store at the writes.
Changing the final placement leaves every one of its tests unchanged. -/
theorem other_place {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId}
    {ms : List (Machine SourcePt)} {p q : SPt} {a b c : ArrivalAt (R.setting src)}
    {args : SValuation → Prop} (ends : R.CallEnded src s id ms p q a b args c)
    (other : String → Option Place) :
    R.CallEnded src s id ms p q a b args { c with place := other } := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, control, last, params,
    sub, row, point, read, done, passed, leaves⟩ := ends
  exact ⟨now, prior, made, earlier, g, strand, store, events, control, last, params,
    sub, row, point, read, done, passed, leaves⟩

/-- Testing another live binding can make Back fail for an ended parameter. -/
theorem fails_back {σ : StateSetting} {b c : ArrivalAt σ}
    {known : List (String × FormalReads)} {used : String → Prop}
    {z : Place} (live : σ.refValid c.history z.root = true)
    {r : String} {d : FormalReads} (use : used r) (found : known.lookup r = some d)
    (ended : ¬ Unended b d) : ¬ Back known used b { c with place := fun _ => some z } :=
  fun back => ended (back r d use found live)

/-- q refers into p. The first assignment ends q before replace runs. -/
def sourceText := ReferentCombinations.programOf "writes(p)"
  ["set p^ = Missing();", "let c = replace(slot: p);", "return 1_u64;"]
  "Small(part: 3_u8)" "&s.Taken.amount"

def checkCall : Except String Unit := do
  let r ← followRun DeclaredPlaces.params sourceText
  let some fn := r.src.fn? "f" | throw "missing f"
  for (k, i) in r.carries.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != "f" then continue
    let rest := r.carries.drop (i + 1)
    let some (k', g, j) := rest.zipIdx.findSome? (fun (k', j) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g, j) else none) | continue
    for e in symEdgesOf r.prm r.params r.src fn f.point do
      if e.dst != g.point then continue
      let some call := e.call | continue
      let st ← r.stateOf f
      let (_, before, b, _) ← ReferentVersions.cuts (recorded (d := r.d)) "replace"
        (r.value k' g) st (r.read k f) (r.value k f) e.acts
      let some (last, _) := ReferentVersions.returnedAt r (rest.take j) | throw "no return"
      let some holder := before.formal? "p^" | throw "missing p"
      let some target := before.formal? "q^" | throw "missing q"
      let some z := b.place holder.parameter | throw "missing binding"
      let real := { b with history := last.trace }
      let other := { real with place := fun _ => some z }
      if formalValid before b "q^" || formalValid before real "q^" ||
          !formalValid before real "p^" || !formalValid before other "q^" ||
          b.place target.parameter == some z then throw s!"unexpected binding at {call.info.callee}"
      return ()
  throw "no call in f"

#eval show IO Unit from do
  let bad := ReferentCombinations.differs "ended before call" sourceText fun fixed _ =>
    [("q is fixed", fixed.contains "q^")]
  unless bad.isEmpty do throw (IO.userError (reprStr bad))
  if let .error msg := checkCall then throw (IO.userError msg)

end ReturnBinding
