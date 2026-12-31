import Fixtures.WordCalls
import Whitefoot.ConcurrencyProof.WordCalls

namespace Review2275
open Kernel Kernel.Prelude Kernel.WordOrigins Kernel.RootChanges Kernel.HandleTypes

-- At a held word with a typed root, how much does Port actually say?
example {T P Q : Type} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}
    {J : Judges Q} {calls : List BNode} {m : Machine P} {p : Place} {o : ObjId}
    {H : CreationList T} (types : CreationTypesAt m H)
    (roots : HandleOrigin.RootEvidence tc rootTy m H)
    (held : m.heldAt o (.place p) = true) (word : KindIs m o .word) :
    Port tc rootTy J calls m p ↔ (∃ t, rootTy m p.root = some t) ∧ J.reachesWord calls = true := by
  constructor
  · intro port
    refine ⟨?_, port.visible types roots held word⟩
    obtain ⟨t, _, _, _, decl, _⟩ := port
    exact ⟨t, decl⟩
  · rintro ⟨⟨t, decl⟩, yes⟩
    have get : m.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
    obtain ⟨v, stored, _⟩ := rel_get?_owned (s := m.store) (r := p.root) (path := p.path) get
    refine ⟨t, v, [], t, decl, stored, ⟨p.path, rfl⟩, rfl, ?_⟩
    intro _ _ _ _
    obtain ⟨i, seen, one⟩ := List.any_eq_true.mp yes
    cases i with
    | type i => exact ⟨i, seen, one⟩
    | callable => contradiction

open Probe.WordCalls
def exampleLink (taken claim : Bool) : Option (CallForms.Linked × Env) := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => taken }
  let l ← CallForms.link (FirstCaseCorners.textOf (parcel claim))
    ([("decision_cell_new", [], [])] ++ (if claim then [("claim_written", [], [])] else []) ++
      [("shared_new", [Ty.prelude "DecisionCell"], [])])
    [("main", binderName "saved" [0])] env
  return (l, env)

-- Inspect actual linked machines, without projecting the store or trace.
def checkLinked (taken claim : Bool) : Option Bool := do
  let (l, env) ← exampleLink taken claim
  let c := l.code.withSites l.src l.prm
  let sites := siteCodeOf {source := l.src, params := l.prm}
  let v := sites.launchView ∘ LinkedPoints.pointOf
  let mut m := Machine.start c
  for _ in [:100] do
    let n ← (nextMachines c env m).head?
    let V := viewsAt c v n
    if !wordCallsIn sites.judges V n then
      let w : ObjId := ([0], 0)
      let t : ObjId := ([0], 1)
      let a := Root.binding ([], 0) (binderName "saved" [0])
      let onlyCreation := {n with trace := n.trace.filter fun e => e.kind == .create w}
      let report := {sites.judges with oneWord := fun _ => true}
      let visible : Views SitePlace := fun _ _ => .run [{accesses := [], calls := [.type 0]}, {accesses := []}]
      return (m.store.root? a).isNone && (n.store.root? a).any (fun h => h.handleList.contains t) &&
        !ownRootB [0] a && n.members.contains ([0], ⟨[], 0, 0, taken⟩) &&
        (n.obj? w).any (fun ob => ob.kind == .word && ob.claims == (if claim then 1 else 0)) &&
        (n.obj? t).any (fun ob => ob.kind == .shared) &&
        (n.store.root? (.state t)).any (fun h => h.handleList.contains w) &&
        wordCallsIn sites.judges V m && !wordCallsIn sites.judges V onlyCreation &&
        wordCallsIn report visible n && !races n.trace && handlesCountedAt n
    m := n
  return false

def checkBare (taken claim : Bool) : Option Bool := do
  let (l, env) ← exampleLink taken claim
  let sites := siteCodeOf {source := l.src, params := l.prm}
  let c : Started SiteCode := ⟨sites, {}, EntryStart.formed_empty⟩
  let mut m := Machine.start c
  for _ in [:100] do
    if !wordCallsIn sites.judges (viewsAt c sites.launchView m) m then return false
    match (nextMachines c env m).head? with
    | some n => m := n
    | none =>
      return m.objects.isEmpty && m.strands.any fun st =>
        st.frames.head?.any fun f => f.point.fn == suppliedFn
  return false

#guard [true,false].all fun taken => [true,false].all fun claim =>
  checkLinked taken claim == some true
#guard [true,false].all fun taken => [true,false].all fun claim =>
  checkBare taken claim == some true
end Review2275
