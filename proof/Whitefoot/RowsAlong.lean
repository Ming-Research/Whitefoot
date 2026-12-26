import Whitefoot.RootNames
import Whitefoot.Rows

/-!
# A statement's row in two activations

The construct table's row at a point uses the activation that runs it only to
name the bindings of its scope. The rows of one statement in two activations
therefore make the same accesses, go on from the same values and end with the
same control, each binding named in the one or in the other (`RowAlong`).
-/

namespace Kernel

namespace RowsAlong

variable {P : Type} {f : Root → Root} {C : Control P → Control P → Prop}

/-- Two rows along one change of names, whatever values they meet. -/
abbrev Along (f : Root → Root) (C : Control P → Control P → Prop) (r r' : Row P) : Prop :=
  RowAlong f (fun _ => True) C r r'

theorem fromResult_along {r : Except String Owned} {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) : Along f C (fromResult r k) (fromResult r l) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why

theorem runBase_along (held : Bool) (p : Place) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (withRunBase held p k) (withRunBase held (p.renamed f) l) := by
  cases held with
  | true => exact .read p fun v _ => hk v
  | false => exact hk (.ref p)

theorem slotPlaces_renamed (sub : Subscript) (q : Place) (h c : Nat) (os : List Nat) :
    slotPlaces sub (q.renamed f) h c os = (slotPlaces sub q h c os).map (Place.renamed f) := by
  simp only [slotPlaces, List.map_map]
  rfl

theorem run_along (sub? : Option Subscript) (base lo hi : Held) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (withRun sub? base lo hi k) (withRun sub? (base.renamed f) (lo.renamed f) (hi.renamed f) l) := by
  cases lo with
  | ref _ _ => cases hi <;> exact .outside _
  | range _ _ _ => cases hi <;> exact .outside _
  | owned lo =>
    cases hi with
    | ref _ _ => cases lo <;> simp only [withRun, Held.renamed] <;> exact .outside _
    | range _ _ _ => cases lo <;> simp only [withRun, Held.renamed] <;> exact .outside _
    | owned hi =>
      cases base with
      | owned v =>
        simp only [withRun, Held.renamed]
        repeat' first
          | exact .outside _
          | split
      | range b es ks =>
        have cut : ∀ a n, ((es.map (Place.renamed f)).drop a).take n = ((es.drop a).take n).map (Place.renamed f) :=
          fun a n => by rw [List.map_take, List.map_drop]
        simp only [withRun, Held.renamed, List.length_map, cut]
        repeat' first
          | exact .outside _
          | exact hk (.range b _ ks)
          | split
      | ref q ks =>
        simp only [withRun, Held.renamed, slotPlaces_renamed]
        repeat' first
          | exact .outside _
          | exact hk (.range (Place.run q) _)
          | (refine .read ⟨q.root, _⟩ fun v _ => ?_
             cases v <;> simp only [Held.renamed])
          | split

theorem count_along {k l : Held → Row P} (hk : ∀ h, Along f C (k h) (l (h.renamed f))) (h : Held) :
    Along f C (withCount k h) (withCount l (h.renamed f)) := by
  cases h with
  | owned v => exact .outside _
  | ref p ks => exact .outside _
  | range b es ks =>
    simp only [withCount, Held.renamed, derefStep, List.length_map]
    exact hk (.owned _)

theorem entries_along {k l : Place → List Place → Row P}
    (hk : ∀ q ks, Along f C (k q ks) (l (q.renamed f) (ks.map (Place.renamed f)))) (h : Held) :
    Along f C (withEntriesLength k h) (withEntriesLength l (h.renamed f)) := by
  cases h with
  | owned v => exact .outside _
  | ref p ks => exact .outside _
  | range b es ks =>
    obtain ⟨m, keyed⟩ := b
    cases keyed with
    | false => exact .outside _
    | true =>
      simp only [withEntriesLength, Held.renamed, List.length_map]
      exact hk (m.below [Layout.lengths, es.length]) ks

theorem slot_along (sub : Subscript) (p : Place) (i : Nat) {k l : Place → Row P}
    (hk : ∀ q, Along f C (k q) (l (q.renamed f))) :
    Along f C (withSlot sub p i k) (withSlot sub (p.renamed f) i l) := by
  simp only [withSlot]
  split
  · refine .read ⟨p.root, _⟩ fun v _ => ?_
    cases v <;> simp only [Held.renamed]
    all_goals repeat' first
      | exact .outside _
      | exact hk ⟨p.root, _⟩
      | (refine .read ⟨p.root, _⟩ fun v _ => ?_
         cases v <;> simp only [Held.renamed])
      | split
  · exact hk ⟨p.root, _⟩

section Operands

variable {act act' : ActId} (names : ∀ n, f (.binding act n) = .binding act' n)
include names

/-- An atom may use a place or a run, and a step of the place may use an
atom. Each call decreases the same fuel. -/
theorem operands_along (prm : RowParams) (src : Source) (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k l : Held → Row P), (∀ h, Along f C (k h) (l (h.renamed f))) →
      Along f C (withAtom prm src act scope fuel n k) (withAtom prm src act' scope fuel n l)) ∧
    (∀ n (k l : Place → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withPlace prm src act scope fuel n k) (withPlace prm src act' scope fuel n l)) ∧
    (∀ (p : Place) ss (k l : Place → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withSteps prm src act scope fuel p ss k) (withSteps prm src act' scope fuel (p.renamed f) ss l)) ∧
    (∀ r (k l : Held → Row P), (∀ h, Along f C (k h) (l (h.renamed f))) →
      Along f C (withRunOf prm src act scope fuel r k) (withRunOf prm src act' scope fuel r l)) ∧
    (∀ (h : Held) s ss (k l : Place → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withRangeStep prm src act scope fuel h s ss k)
        (withRangeStep prm src act' scope fuel (h.renamed f) s ss l)) ∧
    (∀ (h : Held) ss (k l : Place → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withElement prm src act scope fuel h ss k)
        (withElement prm src act' scope fuel (h.renamed f) ss l)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;> exact .outside _
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k l hk
      rw [withAtom, withAtom]
      split
      · split
        · exact hk (.owned _)
        · exact .outside _
      · exact place _ _ _ fun q => .consume q false fun v _ => hk v
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          split
          · split
            · exact place _ _ _ fun q => .read q fun h _ => entries_along (fun m ks => hk (.ref m ks)) h
            · exact .outside _
          · exact place _ _ _ fun q => hk (.ref q)
        | some r => exact runOf _ _ _ hk
      · repeat' first
          | exact .outside _
          | exact place _ _ _ fun q => .read q fun v _ => hk v
          | exact place _ _ _ fun q => .read ⟨q.root, _⟩ fun v _ => hk v
          | exact place _ _ _ fun q => .read q fun v _ => count_along hk v
          | exact place _ _ _ fun q => .read q fun v _ => entries_along (fun m _ => .read m fun w _ => hk w) v
          | exact place _ _ _ fun _ => hk (.owned _)
          | exact runOf _ _ _ fun v => count_along hk v
          | split
      · exact .outside _
    · intro n k l hk
      rw [withPlace, withPlace]
      split
      · split
        · rename_i r _
          have at_ : Place.binding act' r = (Place.binding act r).renamed f := by
            simp only [Place.binding, Place.renamed, names]
          rw [at_]
          exact steps _ _ _ _ hk
        · exact .outside _
      · exact .outside _
    · intro p ss k l hk
      cases ss with
      | nil =>
        rw [withSteps, withSteps]
        exact hk p
      | cons s rest =>
        simp only [withSteps]
        split
        · split
          · exact steps ⟨p.root, _⟩ _ _ _ hk
          · exact .outside _
        · split
          · exact steps ⟨p.root, _⟩ _ _ _ hk
          · exact .outside _
        · refine .read p fun v _ => ?_
          cases v with
          | owned v => exact .outside _
          | ref q ks =>
            simp only [Held.renamed, derefStep]
            exact steps q _ _ _ hk
          | range b es ks =>
            cases rest with
            | nil => exact .outside _
            | cons s' more =>
              dsimp only [Held.renamed]
              split
              · exact range (.range b es ks) _ _ _ _ hk
              · exact element (.range b es ks) _ _ _ hk
        · split
          · exact range (.ref p) _ _ _ _ hk
          · refine atom _ _ _ fun v => ?_
            cases v with
            | ref _ _ => exact .outside _
            | range _ _ _ => exact .outside _
            | owned v =>
              simp only [Held.renamed]
              repeat' first
                | exact .outside _
                | exact slot_along _ p _ fun q => steps q _ _ _ hk
                | split
        · exact .outside _
    · intro r k l hk
      rw [withRunOf, withRunOf]
      exact place _ _ _ fun q => runBase_along _ q fun base =>
        atom _ _ _ fun lo => atom _ _ _ fun hi => run_along _ base lo hi hk
    · intro h s ss k l hk
      rw [withRangeStep, withRangeStep]
      split
      · exact atom _ _ _ fun lo => atom _ _ _ fun hi => run_along _ h lo hi fun run => element run _ _ _ hk
      · exact .outside _
    · intro h ss k l hk
      cases ss with
      | nil =>
        rw [withElement, withElement]
        exact .outside _
      | cons s rest =>
        rw [withElement, withElement]
        split
        · split
          · exact .outside _
          · split
            · exact .outside _
            · refine atom _ _ _ fun v => ?_
              cases v with
              | ref _ _ => exact .outside _
              | range _ _ _ => exact .outside _
              | owned v =>
                simp only [Held.renamed]
                split
                · rename_i n _
                  cases h with
                  | owned _ => exact .outside _
                  | ref _ _ => exact .outside _
                  | range b es ks =>
                    simp only [Held.renamed, derefStep, List.getElem?_map]
                    cases es[n.toNat]? with
                    | none => exact .outside _
                    | some q => exact steps q _ _ _ hk
                · exact .outside _
        · exact .outside _

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}

theorem atoms_along (ns : List Tree) {k l : List Held → Row P}
    (hk : ∀ hs, Along f C (k hs) (l (hs.map (Held.renamed f)))) :
    Along f C (withAtoms prm src act scope fuel ns k) (withAtoms prm src act' scope fuel ns l) := by
  induction ns generalizing k l with
  | nil => exact hk []
  | cons n ns ih =>
    simp only [withAtoms]
    exact (operands_along names prm src scope fuel).1 _ _ _ fun h => ih fun hs => hk (h :: hs)

omit names in
/-- Named arguments under their other names. -/
theorem zip_renamed (xs : List String) (hs : List Held) :
    xs.zip (hs.map (Held.renamed f)) = (xs.zip hs).map fun a => (a.1, a.2.renamed f) := by
  induction xs generalizing hs with
  | nil => rfl
  | cons x xs ih =>
    cases hs with
    | nil => rfl
    | cons h hs => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem args_along (as : List (String × Tree)) {k l : List (String × Held) → Row P}
    (hk : ∀ hs, Along f C (k hs) (l (hs.map fun a => (a.1, a.2.renamed f)))) :
    Along f C (withArgs prm src act scope fuel as k) (withArgs prm src act' scope fuel as l) := by
  unfold withArgs
  refine atoms_along names _ fun hs => ?_
  rw [zip_renamed]
  exact hk _

omit names in
theorem ownedAll_renamed (hs : List Held) : ownedAll (hs.map (Held.renamed f)) = ownedAll hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    cases h with
    | owned v => simp only [List.map_cons, Held.renamed, ownedAll, ih]
    | ref _ _ => rfl
    | range _ _ _ => rfl

omit names in
private theorem field_renamed (xs : List (Option String)) (hs : List Held) (x : String) :
    ((xs.zip (hs.map (Held.renamed f))).find? (·.1 == some x)).map (·.2) =
      (((xs.zip hs).find? (·.1 == some x)).map (·.2)).map (Held.renamed f) := by
  induction xs generalizing hs with
  | nil => rfl
  | cons y ys ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
      cases y == some x with
      | true => rfl
      | false => exact ih hs

omit names in
private theorem fields_renamed (xs : List (Option String)) (hs : List Held) (fields : List String) :
    (fields.map fun x => ((xs.zip (hs.map (Held.renamed f))).find? (·.1 == some x)).map (·.2)) =
      (fields.map fun x => ((xs.zip hs).find? (·.1 == some x)).map (·.2)).map (Option.map (Held.renamed f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => field_renamed xs hs x

omit names in
private theorem missing_renamed (ps : List (Option Held)) :
    (ps.map (Option.map (Held.renamed f))).any (·.isNone) = ps.any (·.isNone) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [List.map_cons, List.any_cons, ih] <;> rfl

omit names in
private theorem given_renamed (ps : List (Option Held)) :
    (ps.map (Option.map (Held.renamed f))).filterMap id = (ps.filterMap id).map (Held.renamed f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | none => exact ih
    | some h => exact congrArg (h.renamed f :: ·) ih

theorem expr_along (e : Tree) {k l : Held → Row P} (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (withExpr prm src act scope fuel e k) (withExpr prm src act' scope fuel e l) := by
  have operate : ∀ (row : String) (targs : List String) (hs : List Held),
      Along f C
        (match ownedAll hs with
          | some vs => fromResult (prm.operation row targs vs) k
          | none => .outside "an operation on a reference")
        (match ownedAll (hs.map (Held.renamed f)) with
          | some vs => fromResult (prm.operation row targs vs) l
          | none => .outside "an operation on a reference") := by
    intro row targs hs
    rw [ownedAll_renamed]
    split
    · exact fromResult_along hk
    · exact .outside _
  simp only [withExpr]
  split
  · exact atoms_along names _ fun hs => operate _ _ hs
  · exact (operands_along names prm src scope fuel).1 _ _ _ hk
  · exact atoms_along names _ fun hs => operate _ _ hs
  · split
    · exact atoms_along names _ fun hs => operate _ _ hs
    · refine atoms_along names _ fun hs => ?_
      rw [fields_renamed, missing_renamed, given_renamed, ownedAll_renamed]
      split
      · exact .outside _
      · split
        · exact hk (.owned _)
        · exact .outside _
    · refine atoms_along names _ fun hs => ?_
      rcases hs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
      · exact .outside _
      · cases x <;> exact .outside _
      · cases x <;> cases y <;> first
          | exact .outside _
          | exact .read _ fun a _ => .read _ fun b _ => .write _ b trivial (.write _ a trivial (hk (.owned .unit)))
      · cases x <;> cases y <;> exact .outside _
    · exact .outside _
    · exact .outside _
    · exact .outside _
    · exact .outside _
  · exact .outside _

theorem exprs_along (es : List Tree) {k l : List Held → Row P}
    (hk : ∀ hs, Along f C (k hs) (l (hs.map (Held.renamed f)))) :
    Along f C (withExprs prm src act scope fuel es k) (withExprs prm src act' scope fuel es l) := by
  induction es generalizing k l with
  | nil => exact hk []
  | cons e es ih =>
    simp only [withExprs]
    exact expr_along names e fun h => ih fun hs => hk (h :: hs)

omit names in
theorem boundArgs_renamed (refs : List String) (args : List (String × Held)) :
    boundArgs refs (args.map fun a => (a.1, a.2.renamed f)) =
      (boundArgs refs args).map fun a => (a.1, a.2.renamed f) := by
  simp only [boundArgs, List.map_append, List.map_map, List.filter_map]
  rfl

/-- A call of a function of the source: its arguments and destinations under
their other names, entering the same callee [FN-1]. -/
theorem callRow_along {mk : SourcePt → List Passed → P} (g : SourceFn) (as : List (String × Tree))
    (dests : List Place) (resume : Option P)
    (call : ∀ e args r, C (.call e args dests r)
      (.call e (args.map fun a => (a.1, a.2.renamed f)) (dests.map (Place.renamed f)) r)) :
    Along f C (callRow mk prm src act scope fuel g as dests resume)
      (callRow mk prm src act' scope fuel g as (dests.map (Place.renamed f)) resume) := by
  unfold callRow
  refine args_along names _ fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    dsimp only
    rw [boundArgs_renamed]
    exact .finish (call _ _ _)

end Operands

end RowsAlong

/-! ## The rows of a member -/

namespace MemberAt

variable (w : MemberAt) (own base : ActId)

/-- The name in the activation that reached the site of each binding a row of
the member names: `own` runs the member, `base` reached the site. -/
def inBase : Root → Root
  | .binding a n =>
    if a = own ∨ a = w.home own n then .binding base n
    else if a = base then .binding (w.home own n) n else .binding a n
  | r => r

/-- The names a store has as the activation that reached the site: each
binding the member names is exchanged with that activation's of its name. -/
def exchange : Root → Root := swapOwner base (w.home own)

theorem inBase_own (n : String) : w.inBase own base (.binding own n) = .binding base n := by
  simp only [inBase, true_or, if_true]

/-- The place the member's row names is, in the exchanged store, the place
the source's row names. -/
theorem exchange_place (p : Place) :
    (w.place own p).renamed (w.exchange own base) = p.renamed (w.inBase own base) := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a n =>
    by_cases h : a = own
    · subst h
      by_cases e : w.home a n = base <;> simp [place, Place.renamed, exchange, swapOwner, inBase, e]
    · by_cases e : a = w.home own n
      · by_cases b : a = base
        · subst b
          simp [place, Place.renamed, exchange, swapOwner, inBase, h, ← e]
        · simp [place, Place.renamed, exchange, swapOwner, inBase, h, ← e, b]
      · simp only [place, Place.renamed, exchange, swapOwner, inBase, h, e, if_false, or_self]
  | _ => rfl

theorem inBase_place (p : Place) :
    (w.place own p).renamed (w.inBase own base) = p.renamed (w.inBase own base) := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a n =>
    by_cases h : a = own
    · subst h
      simp [place, Place.renamed, inBase]
    · simp only [place, h, if_false]
  | _ => rfl

private theorem held_renamed {g f : Root → Root} (to : ∀ p, (w.place own p).renamed g = p.renamed f) (h : Held) :
    (w.held own h).renamed g = h.renamed f := by
  cases h with
  | owned v => rfl
  | ref p ks =>
    simp only [held, Held.renamed, to, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => to p
  | range b es ks =>
    simp only [held, Held.renamed, to, List.map_map]
    congr 1
    · exact List.map_congr_left fun p _ => to p
    · exact List.map_congr_left fun p _ => to p

/-- A value the store holds names a binding of the member's activation only
where the member's own rows do: under the two names a reference of it is one. -/
def Sound (h : Held) : Prop := h.renamed (w.exchange own base) = h.renamed (w.inBase own base)

/-- The control a row of the member ends with is made of one that the source's
row, in the activation that reached the site, ends with under `C`. -/
def Ends (C : Control SourcePt → Control SourcePt → Prop) (c c' : Control SourcePt) : Prop :=
  ∃ d, c = w.control own d ∧ C d c'

/-- A row of the member makes the accesses of the row it is made of, which
runs in the activation that reached the site [PAR-1]. -/
theorem row_along {C : Control SourcePt → Control SourcePt → Prop} {r r' : Row SourcePt}
    (along : RowsAlong.Along (w.inBase own base) C r r') :
    RowAlong (w.exchange own base) (w.Sound own base) (w.Ends own C) (w.row own r) r' := by
  have to := w.exchange_place own base
  have into := w.held_renamed own to
  have sound : ∀ h, w.Sound own base (w.held own h) := fun h =>
    (into h).trans (w.held_renamed own (w.inBase_place own base) h).symm
  induction along with
  | read p h ih =>
    rw [← to p]
    exact .read _ fun v hv => by rw [hv]; exact ih v trivial
  | consume p mark h ih =>
    rw [← to p]
    exact .consume _ mark fun v hv => by rw [hv]; exact ih v trivial
  | write p v hv h ih =>
    rw [← to p, ← into v]
    exact .write _ _ (sound v) ih
  | claim p hu ho h ih =>
    rename_i u u' k l
    rw [← to p]
    refine .claim _ (fun v hv => ?_) (fun v x _ e => ?_) fun v hv => by rw [hv]; exact ih v trivial
    · rw [hv, hu v trivial]
      cases u v with
      | none => rfl
      | some x => exact congrArg some (into x).symm
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp e
      exact sound y
  | outside why => exact .outside why
  | tail r => exact .tail r
  | finish h =>
    rename_i c c'
    cases c <;> first
      | exact .tail _
      | exact .finish ⟨_, rfl, h⟩

/-- The step of a member is the step of the source's row in the activation
that reached the site, from the exchanged store. -/
theorem row_run {C : Control SourcePt → Control SourcePt → Prop} {r r' : Row SourcePt}
    (along : RowsAlong.Along (w.inBase own base) C r r') {R : StrandReach} (inOrder : R.redirect = [])
    {s t : Store} (acc : List RowEvent) (seen : NamedAs (w.exchange own base) (w.Sound own base) s t) :
    ResultAlong (w.exchange own base) (w.Sound own base) (w.Ends own C) (execRow R (w.row own r) s acc)
      (execRow R r' t (acc.map (RowEvent.renamed (w.exchange own base)))) :=
  (w.row_along own base along).run (swapOwner_rootMap _ _) (fun _ _ => swapOwner_injective _ _) (fun _ => rfl)
    inOrder acc seen

end MemberAt

end Kernel
