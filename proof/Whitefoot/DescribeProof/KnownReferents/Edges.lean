module

public import Whitefoot.DescribeProof.KnownReferents.Code
public import Whitefoot.DescribeProof.KnownReferents.Destinations
public import Whitefoot.DescribeProof.KnownReferents.Expressions
public import Whitefoot.DescribeProof.KnownReferents.Places

/-!
# The acts of an edge (part L8, #2193)

Scope exits follow the acts on an ordinary edge and the continuation on
a call edge. Starts keep their argument acts separately. An edge that
returns from the function keeps its roots for the postconditions.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {F : Fixes}
  {q : Option Arrival} {k : Nat} {est : List String} {owns : List (String × String)}
  {acts after : List (Act σ)} {info : CallInfo σ} {applies : Option String} {exit : Option SymExit}

def EdgeList (F : Fixes) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, EdgeWalks F e

theorem edges_nil : EdgeList (σ := σ) F [] := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : EdgeList F xs) (h' : EdgeList F ys) :
    EdgeList F (xs ++ ys) := fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem edges_flat {α : Type} {xs : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ xs, EdgeList F (g x)) :
    EdgeList F (xs.flatMap g) := by
  intro e he
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 he
  exact h x hx e mem

theorem edges_object {xs : List (SymEdge σ)} (o : Option (List (Act σ) × String)) (h : EdgeList F xs) :
    EdgeList F (xs.map ({ · with object := o })) := by
  intro e he
  obtain ⟨e, member, rfl⟩ := List.mem_map.1 he
  have w := h e member
  exact ⟨w.acts, w.after, w.start⟩

theorem edges_start {xs : List (SymEdge σ)} {x : List (Act σ) × CallInfo σ} (w : Walks F x.1) (h : EdgeList F xs) :
    EdgeList F (xs.map ({ · with start := some x })) := by
  intro e he
  obtain ⟨e, member, rfl⟩ := List.mem_map.1 he
  refine ⟨(h e member).acts, (h e member).after, fun y eq => ?_⟩
  cases eq
  exact w

theorem ends_walk (w : Walks F acts) : EdgeList F (exit.toList.map fun x =>
    ({ src := pt, k, dst := pt, passed := [], acts, call := none, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  exact ⟨w, (fun _ eq => nomatch eq), fun _ eq => nomatch eq⟩

theorem ends_call_walk (w : Walks F acts) (u : Walks F after) : EdgeList F (exit.toList.map fun x =>
    ({ src := pt, k, dst := pt, passed := [], acts, call := some { info, after, applies }, exit := some x } : SymEdge σ)) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  refine ⟨w, fun _ eq => ?_, fun _ eq => nomatch eq⟩
  cases eq
  exact u

/-- A destination is either a normal arrival or the completion of this
very join. -/
def DestinationOK (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop :=
  ReachesSite f q ∨ (pt.phase = 5 ∧ q = some ((pt.pos, 6), []))

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
include reads hf formal

theorem leaving_walk (local_ : Locals est) (dest : DestinationOK f pt q) {pos : SPos} {phase : Nat}
    {passed : List Passed} (mem : ((pos, phase), passed) ∈ (q.map (throughCompletion f.body pt.pos pt.phase)).toList) :
    Walks (sourceFixes (prm.storage src) sp f) ((leavingRootsBy posInfo f pt.pos pt.phase pos phase est).map (Act.leave (σ := σ))) := by
  refine leaves_walk reads hf formal (leaving_local reads hf local_ ?_)
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 mem)
  rcases dest with dest | ⟨five, same⟩
  · have site := completion_site (p := pt.pos) (ph := pt.phase) (dest a ha)
    rw [eq] at site
    exact .inl site
  · cases same.symm.trans ha
    unfold throughCompletion at eq
    split at eq
    · cases eq
      exact .inl (ordinary 12 (by decide))
    · cases eq
      exact .inr ⟨rfl, five, rfl⟩

theorem edge_walk (local_ : Locals est) (dest : ReachesSite f q) (w : Walks (sourceFixes (prm.storage src) sp f) acts) :
    EdgeList (sourceFixes (prm.storage src) sp f) (mkEdge f pt est k q acts none owns) := by
  intro e he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, mem, rfl⟩ := List.mem_map.1 he
  exact ⟨w.append (leaving_walk reads hf formal local_ (.inl dest) mem), (fun _ e => nomatch e), fun _ e => nomatch e⟩

theorem call_edge_walk (local_ : Locals est) (dest : DestinationOK f pt q)
    (w : Walks (sourceFixes (prm.storage src) sp f) acts) (u : Walks (sourceFixes (prm.storage src) sp f) after) :
    EdgeList (sourceFixes (prm.storage src) sp f) (mkEdge f pt est k q acts (some { info, after, applies }) owns) := by
  intro e he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, mem, rfl⟩ := List.mem_map.1 he
  refine ⟨w, fun c eq => ?_, fun _ e => nomatch e⟩
  cases eq
  exact u.append (leaving_walk reads hf formal local_ dest mem)

omit formal in
theorem released_walk (fn : pt.fn = f.name) (gone : List String)
    (apart : ∀ r ∈ gone, ∀ y, r ≠ referentName y) (n : String → String) :
    Walks (sourceFixes (prm.storage src) sp f) ((releasedRoots prm pt gone).map fun r => Act.write (σ := σ) r [] .consumed (n r)) := by
  refine walks_all fun a ha => ?_
  obtain ⟨_, mem, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, each⟩ := reads.places.releases pt
  have left := mem
  rw [releasedRoots_filter each] at left
  exact ⟨released_clear reads hf fn mem, apart _ (List.mem_filter.1 left).1, fun e => nomatch e⟩

omit reads hf formal in
theorem object_arg {A : Tree → Prop} {e a : Tree} {op : ObjectOp} (ok : Args A e)
    (call : objectOf prm src e = some (op, [a])) : A a := by
  unfold objectOf at call
  split at call
  · next ck hk =>
    split at call
    · cases call
    · split at call
      · have eq : (callArgs ck).map (·.2) = [a] := (Prod.mk.inj (Option.some.inj call)).2
        exact args_call ok hk a (by rw [eq]; exact List.mem_cons_self)
      · cases call
  · cases call

end Kernel.DescribeProof.KnownReferents
