import Whitefoot.Prelude.Supplied

/-! # L6 at an instantiated sharing call

The callee is the single supplied instance in this projection. The
source layout and the actual referent, including its dependencies, are
arbitrary. In particular the proofs do not assume a reference always
points directly at a binding in the calling frame.
-/

namespace SharingCall
open Kernel Kernel.Prelude

local instance : DecidableEq Ty := Ty.decEq

private abbrev PC := CallPoint Nat
private abbrev Func := Fn Ty RelClause
private def handleTy := Ty.prelude "Shared" [Ty.u64]
private def param : BoundaryParam Ty := ⟨"shared", .ref, handleTy⟩
private def path : CodePath := ⟨.binding "cell", []⟩
private def actual (q : Place) (ks : List Place) : Actual PC :=
  ⟨.ref [path], fun k => k (.ref q ks)⟩

/-- The cells of types that `supply` takes. The one parameter is a reference,
so none of them matters. -/
private def cells : TypeCells Ty := L3.actualCells (Inventory.of []) L3.segmentsLengths

private def share (f : Func) (next : PC) : Definition PC :=
  objectDefinition cells f param .share (.enter 0) next

private def site (f : Func) : CallSite := { callee := f.name, args := [.ref [path]] }

private def bindings (q : Place) (ks : List Place) : List (String × Held) :=
  [("shared", .ref q ks), (entryName "shared", .ref q ks)]

private def control (q : Place) (ks : List Place) (dest : Place) : Control PC :=
  .call (.enter 0) (bindings q ks) [dest] (.source 1)

private def code (f : Func) (q : Place) (ks : List Place) (next : PC) : LinkedCode Nat :=
  let d := share f next
  { start := 0, definitions := [d], source := fun i a =>
    if i == 0 then d.invoke [actual q ks] (Place.binding a "handle") (.source 1)
    else .finish (.ret []) }

private def layout (src : Realization Ty Nat) (f : Func) (q : Place) (ks : List Place) (next : PC) :=
  (code f q ks next).realization src (fun _ _ _ => 0)

#guard (instanceOf "shared_share" [Ty.u64]).any fun f =>
  f.boundary.params == [param] && f.boundary.results == [handleTy] &&
    !f.host && f.body.isNone && f.boundary.supplied &&
    match objectOp f.name Owned.handles with
    | some .share => true
    | _ => false

variable (src : Realization Ty Nat) (f : Func) (q : Place) (ks : List Place) (a : ActId)

-- A source layout cannot change the prelude's variant or forwarding tags.
example :
    let r := layout src f q ks (.resume 0)
    r.variantOf Ty.bool (.bool true) = some "True" ∧
    r.variantOf (Ty.option Ty.u8) (.agg false 0 .nil) = some "None" ∧
    r.okTag = 0 ∧ r.errTag = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lookup : Prog.fn? [f] f.name = some f := by
  simp [Prog.fn?, List.find?]

private theorem entry (next : PC) :
    (layout src f q ks next).entry f.name = some (.enter 0) := by
  simp [layout, LinkedCode.realization, code, share, objectDefinition]

private theorem invokes (params : f.boundary.params = [param]) :
    Code.rowAt (code f q ks (.resume 0)) (.source 0) a =
      .finish (control q ks (Place.binding a "handle")) := by
  change (share f (.resume 0)).invoke [actual q ks] (Place.binding a "handle") (.source 1) = _
  have h : (share f (.resume 0)).modes = [("shared", PassMode.ref)] := by
    change f.boundary.params.map _ = _
    rw [params]
    simp [passedAs, param, handleTy, Ty.prelude]
  have bound : boundArgs (referencesOf [("shared", PassMode.ref)]) [("shared", Held.ref q ks)] = bindings q ks := by
    simp [boundArgs, referencesOf, bindings]
  unfold Definition.invoke
  rw [h]
  exact congrArg (fun args => (Row.finish (.call (.enter 0) args [Place.binding a "handle"] (.source 1)) : Row PC)) bound

example (caller : Func) (b : BodyView Ty) (he : 0 ≠ b.normalExit) (hs : 0 ≠ b.returnSink)
    (hb : b.node 0 = .call (site f) 1) (params : f.boundary.params = [param])
    (results : f.boundary.results = [handleTy]) (host : f.host = false) :
    NodeRealized (code f q ks (.resume 0)) [f] (layout src f q ks (.resume 0))
      caller b (.source 0) a 0 := by
  have callee : Prog.fn? [f] (site f).callee = some f := lookup f
  simp only [NodeRealized, he, hs, ↓reduceIte, hb, callee, host, Bool.false_eq_true,
    invokes f q ks a params]
  apply RowEnds.finish
  exact ⟨.enter 0, bindings q ks, entry src f q ks _, Or.inl
    ⟨rfl, [Place.binding a "handle"], .source 1, rfl, by simp [results]⟩⟩

example (params : f.boundary.params = [param]) :
    CallControlRealized [f] (fun _ => [q]) a (.call (site f) 1) []
      (control q ks (Place.binding a "handle")) := by
  constructor
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨"handle", rfl⟩
  refine ⟨Nat.le_succ 1, ?_⟩
  intro i paths h hi hh
  cases i with
  | succ i => simp [site] at hi
  | zero =>
    simp [site] at hi
    subst paths
    simp [bindings] at hh
    subst h
    refine ⟨⟨path, by simp, rfl⟩, ?_⟩
    intro g p hg hp
    have eq : some f = some g := (lookup f).symm.trans hg
    have fg := Option.some.inj eq
    subst g
    simp [params] at hp
    subst p
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

-- A return into the object and a reference to another place violate
-- different halves of the same call-control judgment.
example (o : ObjId) :
    ¬ CallControlRealized [f] (fun _ => [q]) a (.call (site f) 1) []
      (control q ks ⟨.state o, []⟩) := by
  intro ok
  obtain ⟨_, eq⟩ := ok.1 ⟨.state o, []⟩ (by simp)
  cases eq

example (other : Place) (ne : q ≠ other) :
    ¬ CallControlRealized [f] (fun _ => [other]) a (.call (site f) 1) []
      (control q ks (Place.binding a "handle")) := by
  intro ok
  obtain ⟨_, _, ht⟩ := (ok.2.2 0 [path] (.ref q ks) rfl rfl).1
  exact ne (by simpa [Held.targets] using ht)

private def owns (r : Realization Ty PC) (f : Func) (ctl : Control PC) : Prop :=
  (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
    ∀ n ∈ ctl.continuations, r.supplied n = some f.name) ∨
  ∃ rs : List Owned, ctl = .ret rs ∧ rs.length = f.boundary.results.length

private theorem shareEnds (r : Realization Ty PC) (next : PC)
    (within : r.supplied next = some f.name) :
    RowEnds (owns r f) (fun why => ¬ L6Stuck why) ((share f next).first a) := by
  apply RowEnds.read
  intro arg
  cases arg with
  | owned | range => exact .outside _ (by unfold L6Stuck; decide)
  | ref p deps =>
    apply RowEnds.read
    intro h
    cases h with
    | ref | range => exact .outside _ (by unfold L6Stuck; decide)
    | owned v =>
      cases v with
      | handle o =>
        apply RowEnds.finish
        refine Or.inl ⟨trivial, rfl, ?_⟩
        intro n hn
        obtain rfl := List.mem_singleton.mp hn
        exact within
      | _ => exact .outside _ (by unfold L6Stuck; decide)

private theorem resultEnds (r : Realization Ty PC) (results : f.boundary.results = [handleTy]) :
    RowEnds (owns r f) (fun why => ¬ L6Stuck why) (takeResult a) := by
  apply RowEnds.consume
  intro h
  cases h with
  | owned v => exact .finish _ (Or.inr ⟨[v], rfl, by simp [results]⟩)
  | ref | range => exact .outside _ (by unfold L6Stuck; decide)

example (results : f.boundary.results = [handleTy]) :
    SuppliedCodeConfined (code f q ks (.resume 0)) [f] (layout src f q ks (.resume 0)) := by
  constructor
  · intro pt h
    cases pt with
    | source => exact False.elim (h rfl)
    | _ => rfl
  intro name g hg _ _
  have eq : f.name = name := by
    by_cases ne : f.name = name
    · exact ne
    · have miss : (f.name == name) = false := beq_eq_false_iff_ne.mpr ne
      simp [Prog.fn?, List.find?, miss] at hg
  subst name
  rw [lookup] at hg
  have fg := Option.some.inj hg
  subst g
  constructor
  · intro e he
    rw [entry] at he
    cases he
    rfl
  intro pt act h
  cases pt with
  | source => cases h
  | enter i =>
    cases i with
    | zero => exact shareEnds f act (layout src f q ks (.resume 0)) (.resume 0) rfl
    | succ => cases h
  | resume i =>
    cases i with
    | zero => exact resultEnds f act (layout src f q ks (.resume 0)) results
    | succ => cases h

-- Redirecting the share's internal continuation to a caller point
-- violates confinement, even though the callee's entry is still right.
example (body : f.body = none) (host : f.host = false) :
    ¬ SuppliedCodeConfined (code f q ks (.source 1)) [f] (layout src f q ks (.source 1)) := by
  intro ok
  have h := (ok.2 f.name f (lookup f) body host).2 (.enter 0) ([], 0) rfl
  cases h with
  | read _ _ h =>
    have target := h (.ref q [])
    cases target with
    | read _ _ k =>
      have done := k (.owned (.handle ([], 0)))
      cases done with
      | finish _ ctl =>
        rcases ctl with ⟨_, _, inside⟩ | ⟨_, bad, _⟩
        · have impossible := inside (.source 1) (by simp [Control.continuations])
          cases impossible
        · cases bad

end SharingCall
