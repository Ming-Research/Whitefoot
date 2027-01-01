module

public import Whitefoot.MemberSteps

/-!
# Selections before an access of an ordered member

The cut discards only the comparison of final controls. Its stores still
use the exchange of the original pair of rows, even after a write.
-/

@[expose] public section


namespace Kernel.MemberSelections

variable {P T : Type} {g : Root → Root} {ok : Held → Prop} {s t : Store}

theorem cut {D : String → Control P → Prop} {C : Control P → Control P → Prop}
    {r u : Row P} (h : RowAlong g ok D C r u) (p q : P) (i : Nat) :
    RowAlong g ok D (fun _ _ => True) (Row.beforeAccess p i r) (Row.beforeAccess q i u) := by
  induction i generalizing r u with
  | zero => exact .finish trivial
  | succ i ih =>
    cases h with
    | read a k => exact .read a fun v hv => ih (k v hv)
    | consume a b k => exact .consume a b fun v hv => ih (k v hv)
    | write a v hv next => exact .write a v hv (ih next)
    | claim a hu ho k => exact .claim a hu ho fun v hv => ih (k v hv)
    | outside why => exact .outside why
    | refused bad => exact .refused bad
    | finish => exact .finish trivial

theorem prefixes {D : String → Control P → Prop} {C : Control P → Control P → Prop}
    {r u : Row P} (h : RowAlong g ok D C r u) (p q : P) (i : Nat)
    (names : RootMap g) (inj : ∀ a b, g a = g b → a = b) (owned : ∀ v, ok (.owned v))
    {R : StrandReach} (plain : R.redirect = []) (seen : NamedAs g ok s t) :
    ResultAlong g ok D (fun _ _ => True) (execRow R (Row.beforeAccess p i r) s [])
      (execRow R (Row.beforeAccess q i u) t []) :=
  (cut h p q i).run names inj owned plain [] seen

theorem home {m : Machine SourcePt} {xs ys : List (ActId × MemberAt)} {a : ActId} {w : MemberAt}
    (running : m.running = xs ++ (a, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom a y)
    (x : String) :
    (w.place a (Place.binding a x)).renamed (viewNames m.running) = Place.binding w.base x := by
  obtain ⟨names, fixed⟩ := viewNames_member apart
  rw [running, names]
  change ((w.place a (Place.binding a x)).renamed (w.exchange a)).renamed (viewNames (xs ++ ys)) = _
  rw [w.exchange_place]
  simp only [Place.renamed, Place.binding, w.inBase_own, fixed]

def renamed (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (Place.renamed g))

theorem capture (sel : Sel) : (renamed g sel).capture [] = (sel.capture []).renamed g := by
  cases sel <;> rfl

theorem word (seen : NamedAs g ok s t) (p : Place) (i : Nat) :
    wordAt t (p.renamed g) i = wordAt s p i := by
  unfold wordAt
  rw [show (p.renamed g).below [i] = (p.below [i]).renamed g from rfl, seen.get]
  cases s.get? (p.below [i]) with
  | none => rfl
  | some h => cases h <;> rfl

theorem index (seen : NamedAs g ok s t) (tc : TypeCells T) (v : Valuation)
    (u : Sel) (ty : T) (i : Sym) :
    selStep tc v t (renamed g u) (.index ty i) =
      (selStep tc v s u (.index ty i)).map (renamed g) := by
  cases u with
  | one p =>
    have eq : descriptor t (p.renamed g) = descriptor s p := by simp only [descriptor, word seen]
    simp only [renamed, selStep, eq]
    cases descriptor s p with
    | none => rfl
    | some d => obtain ⟨n, h, c⟩ := d; rfl
  | elems b es =>
    simp only [renamed, selStep, List.getElem?_map]
    cases es[v i]? <;> rfl

theorem frozenRoot (names : RootMap g) (p : Place) :
    (p.renamed g).root.isFrozen = p.root.isFrozen := by
  change (g p.root).isFrozen = _
  cases p.root with
  | binding a x => obtain ⟨_, h⟩ := names.binding a x; rw [h]; rfl
  | state o => rw [names.state]
  | frozen o => rw [names.frozen]
  | constant x => rw [names.constant]
  | word o => rw [names.word]

theorem indexed [DecidableEq T] (seen : NamedAs g ok s t) (names : RootMap g) (tc : TypeCells T) (v : Valuation)
    (a : ActId) (x : String) (ty : T) (i : Sym) (q : Place)
    (name : q.renamed g = Place.binding a x) {actual : Sel}
    (hit : (selStep tc v s (.one q) .deref).bind
      (fun u => selStep tc v s u (.index ty i)) = some actual) :
    ∃ viewed, concretize tc v t a ⟨.binding x, [.deref, .index ty i]⟩ = some viewed ∧
      viewed.capture [] = (actual.capture []).renamed g := by
  have deref : selStep tc v t (.one (q.renamed g)) .deref =
      (selStep tc v s (.one q) .deref).map (renamed g) := by
    simp only [selStep, seen.get, frozenRoot names]
    cases s.get? q with
    | none => rfl
    | some h => cases h <;> cases q.root.isFrozen <;> rfl
  refine ⟨renamed g actual, ?_, capture _⟩
  change (selStep tc v t (.one (Place.binding a x)) .deref).bind
    (fun u => selStep tc v t u (.index ty i)) = _
  rw [← name, deref]
  cases z : selStep tc v s (.one q) .deref with
  | none => rw [z] at hit; contradiction
  | some u =>
    rw [z] at hit
    exact (index seen tc v u ty i).trans (congrArg (Option.map (renamed g)) hit)

#print axioms prefixes
#print axioms home
#print axioms indexed

end Kernel.MemberSelections

namespace Kernel

/-- Evidence retained before execution, so each consumer can cut at its own access. -/
structure NamedRows (g : Root → Root) (ok : Held → Prop) (D : String → Control SourcePt → Prop)
    (C : Control SourcePt → Control SourcePt → Prop) (R : StrandReach) (s t : Store)
    (r u : Row SourcePt) : Prop where
  names : RootMap g
  inj : ∀ a b, g a = g b → a = b
  owned : ∀ v, ok (.owned v)
  plain : R.redirect = []
  seen : NamedAs g ok s t
  along : RowAlong g ok D C r u

theorem NamedRows.before {g ok D C R s t r u} (h : NamedRows g ok D C R s t r u)
    (p q : SourcePt) (i : Nat) :
    ResultAlong g ok D (fun _ _ => True) (execRow R (Row.beforeAccess p i r) s [])
      (execRow R (Row.beforeAccess q i u) t []) :=
  MemberSelections.prefixes h.along p q i h.names h.inj h.owned h.plain h.seen

theorem viewNames_live {s : Store} {xs : List (ActId × MemberAt)}
    (live : ∀ x ∈ xs, x.2.base ∈ s.acts ∧ ∀ n, x.2.home x.1 n ∈ s.acts) (r : Root) :
    s.rootExists (viewNames xs r) = s.rootExists r := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨here, there⟩ := live x List.mem_cons_self
    exact (ih (fun y hy => live y (List.mem_cons_of_mem _ hy)) (x.2.exchange x.1 r)).trans
      (swapOwner_live (act := x.2.base) (owner := x.2.home x.1) (by simpa using here)
        (fun n => by simpa using there n) r)

namespace MemberAt

theorem namedRows {m : Machine SourcePt} {xs ys : List (ActId × MemberAt)} {own : ActId} {w : MemberAt}
    (running : m.running = xs ++ (own, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom own y)
    (live : ∀ r, m.store.rootExists (viewNames m.running r) = m.store.rootExists r)
    (held : ∀ r v, m.store.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {prm : RowParams} (rd : RowsAlong.ReaderFollows prm) (src : Source) (info : PosLookup) (pt : SourcePt)
    {R : StrandReach} (plain : R.redirect = []) :
    NamedRows (viewNames m.running) (Sound (viewNames m.running) (viewNames (xs ++ ys) ∘ w.inBase own))
      (Refused (RowsAlong.ControlAlong (viewNames (xs ++ ys) ∘ w.inBase own)))
      (w.Ends own (RowsAlong.ControlAlong (viewNames (xs ++ ys) ∘ w.inBase own)))
      R m.store m.asSource.store (w.row own (sourceRowOf prm src info pt own))
      (sourceRowOf prm src info pt w.base) := by
  obtain ⟨eq, fixed⟩ := viewNames_member apart
  have names : viewNames m.running = viewNames (xs ++ ys) ∘ w.exchange own := by rw [running, eq]
  refine ⟨viewNames_rootMap _, viewNames_injective _, fun _ => rfl, plain, ?_, ?_⟩
  · apply Store.named (viewNames_injective _) live
    intro r v hv
    rw [names]
    exact w.sound_of own _ (held r v hv)
  · rw [names]
    exact w.row_along own (w.reads own _) (RowsAlong.sourceRow_along
      (fun n => (congrArg (viewNames (xs ++ ys)) (w.inBase_own own n)).trans (fixed n))
      rd ((viewNames_rootMap _).comp (w.inBase_rootMap own)) pt)

end MemberAt

#print axioms NamedRows.before
#print axioms viewNames_live
#print axioms MemberAt.namedRows

end Kernel
