module

public import Whitefoot.MemberRows
public import Whitefoot.RootNames
public import Whitefoot.MemberExchange

/-!
# A statement's row in two activations

The construct table's row at a point uses the activation that runs it only to
name the bindings of its scope. The rows of one statement in two activations
therefore make the same accesses, go on from the same values and end with the
same control, each binding named in the one or in the other (`RowAlong`).
-/

@[expose] public section


namespace Kernel

/-- A place under its root's other name, reached by the key sets under theirs. -/
abbrev KeyedPlace.renamed (f : Root → Root) (q : KeyedPlace) : KeyedPlace :=
  ⟨q.place.renamed f, q.keys.map (Place.renamed f)⟩

namespace RowsAlong

variable {P : Type} {f : Root → Root} {C : Control P → Control P → Prop}

/-- Two rows along one change of names, whatever values they meet. -/
abbrev Along (f : Root → Root) (C : Control P → Control P → Prop) (r r' : Row P) : Prop :=
  RowAlong f (fun _ => True) (fun _ _ => False) C r r'

theorem fromResult_along {r : Except String Owned} {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) : Along f C (fromResult r k) (fromResult r l) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why

theorem runBase_along (held : Bool) (p : KeyedPlace) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (withRunBase held p k) (withRunBase held (p.renamed f) l) := by
  cases held with
  | true => exact .read p.place fun v _ => hk v
  | false => exact hk p.borrowed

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
          | exact hk (.range (b.advance _) _ ks)
          | split
      | ref q ks =>
        simp only [withRun, Held.renamed, slotPlaces_renamed]
        repeat' first
          | exact .outside _
          | exact hk (.range (q.run.advance _) _ ks)
          | (refine .read ⟨q.root, _⟩ fun v _ => ?_
             cases v <;> simp only [Held.renamed])
          | split

theorem descriptor_along (d : DescriptorBorrow) (q : KeyedPlace) (i : Held) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (withDescriptor d q i k) (withDescriptor d (q.renamed f) (i.renamed f) l) := by
  have word (v : Held) : selectorWord (v.renamed f) = selectorWord v := by cases v <;> rfl
  have extent (n : Nat) (v : Held) : d.selector.extent n (v.renamed f) = d.selector.extent n v := by
    cases v <;> cases d.selector <;> rfl
  unfold withDescriptor
  rw [word]
  split
  · exact .outside _
  · refine .read (q.place.below [d.selector.word]) fun v _ => ?_
    rw [extent]
    split
    · exact .outside _
    · next lo hi _ => exact run_along _ q.borrowed (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) hk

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
    | some _ => exact .outside _
    | none =>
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

theorem keyBytes_along (ps : List Place) {k l : Prelude.MapKey → Row P}
    (hk : ∀ key, Along f C (k key) (l key)) :
    Along f C (Row.readKeyBytes ps k) (Row.readKeyBytes (ps.map (Place.renamed f)) l) := by
  induction ps generalizing k l with
  | nil => exact hk []
  | cons p ps ih =>
    simp only [List.map_cons, Row.readKeyBytes]
    refine .read p fun v _ => ?_
    cases v with
    | owned v =>
      simp only [Held.renamed]
      split
      · rename_i b _
        exact ih fun rest => hk (b :: rest)
      · exact .outside _
    | _ => exact .outside _

theorem mapEntries_along (m s : KeyedPlace) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (Row.mapEntries m.borrowed s.borrowed k)
      (Row.mapEntries (m.renamed f).borrowed (s.renamed f).borrowed l) := by
  simp only [KeyedPlace.borrowed, Row.mapEntries, Row.readKeySet]
  refine .read s.place fun v _ => ?_
  cases v with
  | owned v =>
    simp only [Held.renamed]
    split
    · rename_i keys _
      have h := hk ((Sel.entries m.place keys).capture (m.keys ++ s.keys ++ [s.place]))
      simp only [Sel.entries, Sel.capture, Held.renamed, List.map_map, List.map_append,
        List.map_cons, List.map_nil] at h
      exact h
    · exact .outside _
  | _ => exact .outside _

section Operands

variable {act act' : ActId} (names : ∀ n, f (.binding act n) = .binding act' n)
include names

/-- An atom may use a place or a run, and a step of the place may use an
atom. Each call decreases the same fuel. -/
theorem operands_along (prm : RowParams) (src : Source) (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k l : Held → Row P), (∀ h, Along f C (k h) (l (h.renamed f))) →
      Along f C (withAtom prm src act scope fuel n k) (withAtom prm src act' scope fuel n l)) ∧
    (∀ n (k l : KeyedPlace → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withPlace prm src act scope fuel n k) (withPlace prm src act' scope fuel n l)) ∧
    (∀ (p : KeyedPlace) ss (k l : KeyedPlace → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withSteps prm src act scope fuel p ss k) (withSteps prm src act' scope fuel (p.renamed f) ss l)) ∧
    (∀ r (k l : Held → Row P), (∀ h, Along f C (k h) (l (h.renamed f))) →
      Along f C (withRunOf prm src act scope fuel r k) (withRunOf prm src act' scope fuel r l)) ∧
    (∀ (h : Held) s ss (k l : KeyedPlace → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
      Along f C (withRangeStep prm src act scope fuel h s ss k)
        (withRangeStep prm src act' scope fuel (h.renamed f) s ss l)) ∧
    (∀ (h : Held) ss (k l : KeyedPlace → Row P), (∀ q, Along f C (k q) (l (q.renamed f))) →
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
      · exact place _ _ _ fun q => .consume q.place false fun v _ => hk v
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          split
          · exact place _ _ _ fun m => place _ _ _ fun s => mapEntries_along m s hk
          · split
            · split
              · exact place _ _ _ fun q => .read q.place fun h _ => entries_along (fun m ks => hk (.ref m ks)) h
              · exact .outside _
            · split
              · refine place _ _ _ fun q => ?_
                split
                · exact atom _ _ _ fun i => descriptor_along _ q i hk
                · exact descriptor_along _ q (.owned (.int 64 false 0)) hk
              · exact place _ _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ _ hk
      · repeat' first
          | exact .outside _
          | exact place _ _ _ fun q => .read q.place fun v _ => hk v
          | exact place _ _ _ fun q => .read (q.below _).place fun v _ => hk v
          | exact place _ _ _ fun q => .read q.place fun v _ => count_along hk v
          | exact place _ _ _ fun q => .read q.place fun v _ => entries_along (fun m _ => .read m fun w _ => hk w) v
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
          exact steps ⟨Place.binding act r, []⟩ _ _ _ hk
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
          · exact steps (p.below [_]) _ _ _ hk
          · exact .outside _
        · split
          · exact steps (p.below [_]) _ _ _ hk
          · exact .outside _
        · refine .read p.place fun v _ => ?_
          cases v with
          | owned v => exact .outside _
          | ref q ks =>
            simp only [Held.renamed, derefStep]
            exact steps ⟨q, ks⟩ _ _ _ hk
          | range b es ks =>
            cases rest with
            | nil => exact .outside _
            | cons s' more =>
              dsimp only [Held.renamed]
              split
              · exact range (.range b es ks) _ _ _ _ hk
              · exact element (.range b es ks) _ _ _ hk
        · split
          · exact range p.borrowed _ _ _ _ hk
          · split
            · refine atom _ _ _ fun v => ?_
              cases v with
              | ref _ _ => exact .outside _
              | range _ _ _ => exact .outside _
              | owned v =>
                simp only [Held.renamed]
                repeat' first
                  | exact .outside _
                  | exact slot_along _ p.place _ fun q => steps ⟨q, p.keys⟩ _ _ _ hk
                  | split
            · refine atom _ _ _ fun v => ?_
              cases v with
              | range _ ps _ =>
                exact keyBytes_along ps fun key =>
                  steps { p with place := p.place.entry key } _ _ _ hk
              | _ => exact .outside _
            · exact .outside _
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
                    simp only [derefStep, List.getElem?_map]
                    cases es[n.toNat]? with
                    | none => exact .outside _
                    | some q => exact steps ⟨q, ks⟩ _ _ _ hk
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

/-- Changing binding names leaves each handle's object unchanged, in order. -/
theorem handles_along (ps : List Tree) {k l : List ObjId → Row P}
    (hk : ∀ os, Along f C (k os) (l os)) :
    Along f C (withHandles prm src act scope fuel ps k) (withHandles prm src act' scope fuel ps l) := by
  induction ps generalizing k l with
  | nil => exact hk []
  | cons p ps ih =>
    simp only [withHandles]
    refine (operands_along names prm src scope fuel).2.1 _ _ _ fun q => .read q.place fun h _ => ?_
    cases h with
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
    | owned v =>
      simp only [Held.renamed]
      split
      · exact ih fun os => hk (_ :: os)
      · exact .outside _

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

/-! ## The controls -/

/-- A guard's test, its places under their other names. -/
inductive TestAlong (f : Root → Root) : Test → Test → Prop
  | read (p : Place) {k l : Held → Test} (h : ∀ v, TestAlong f (k v) (l (v.renamed f))) :
      TestAlong f (.read p k) (.read (p.renamed f) l)
  | result (b : Bool) : TestAlong f (.result b) (.result b)
  | outside (why : String) : TestAlong f (.outside why) (.outside why)

/-- An atomic statement's header, its places under their other names. -/
structure HeaderAlong (f : Root → Root) (h h' : Atomic) : Prop where
  beside : h'.beside = h.beside
  readOnly : h'.readOnly = h.readOnly
  words : h'.words = h.words.map (Place.renamed f)
  test : ∀ seen, TestAlong f (h.test seen) (h'.test (seen.map (Held.renamed f)))

/-- Named arguments under their other names. -/
def argsRenamed (f : Root → Root) (args : List (String × Held)) : List (String × Held) :=
  args.map fun a => (a.1, a.2.renamed f)

/-- Releases under their places' other names. -/
def releasesRenamed (f : Root → Root) (rel : List (Place × (Owned → List ObjId))) :
    List (Place × (Owned → List ObjId)) :=
  rel.map fun e => (e.1.renamed f, e.2)

/-- One control of the construct table in two activations: the same points,
values, names and walks, and each place under its other name. No row of the
table launches a site. -/
inductive ControlAlong (f : Root → Root) : Control P → Control P → Prop
  | goto (q : P) : ControlAlong f (.goto q) (.goto q)
  | call (e : P) (args : List (String × Held)) (dests : List Place) (r : P) :
      ControlAlong f (.call e args dests r) (.call e (argsRenamed f args) (dests.map (Place.renamed f)) r)
  | ret (vs : List Owned) : ControlAlong f (.ret vs) (.ret vs)
  | tail (e : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))) :
      ControlAlong f (.tail e args rel) (.tail e (argsRenamed f args) (releasesRenamed f rel))
  | start (e : P) (args : List (String × Held)) (dest : Option Place) (q : P)
      (walk : Option (Owned → List ObjId)) :
      ControlAlong f (.start e args dest q walk) (.start e (argsRenamed f args) (dest.map (Place.renamed f)) q walk)
  | join (q : P) : ControlAlong f (.join q) (.join q)
  | joinOne (dest : Place) (q : P) : ControlAlong f (.joinOne dest q) (.joinOne (dest.renamed f) q)
  | create (kind : ObjKind) (walk : Owned → List ObjId) (v : Owned) (dest : Place) (q : P) :
      ControlAlong f (.create kind walk v dest q) (.create kind walk v (dest.renamed f) q)
  | share (o : ObjId) (dest : Place) (q : P) : ControlAlong f (.share o dest q) (.share o (dest.renamed f) q)
  | scopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) (q : P) :
      ControlAlong f (.scopeExit ends rel q) (.scopeExit ends (releasesRenamed f rel) q)
  | atomicBegin (o : ObjId) {h h' : Atomic} (q : P) (header : HeaderAlong f h h') :
      ControlAlong f (.atomicBegin o h q) (.atomicBegin o h' q)
  | atomicEnd (q : P) : ControlAlong f (.atomicEnd q) (.atomicEnd q)
  | host (fn : HostFn) (vs : List Owned) (waits : Bool) (dest : Place) (writes : List Place) (q : P) :
      ControlAlong f (.host fn vs waits dest writes q)
        (.host fn vs waits (dest.renamed f) (writes.map (Place.renamed f)) q)
  | endExecution (fn : HostFn) (vs : List Owned) (status : Held) (dest : Option Place) :
      ControlAlong f (.endExecution fn vs status dest)
        (.endExecution fn vs (status.renamed f) (dest.map (Place.renamed f)))

/-- Two rows of the construct table along one change of names. -/
abbrev Follows (f : Root → Root) (r r' : Row P) : Prop := Along f (ControlAlong f) r r'

theorem rowTest_along {r r' : Row Bool} (h : Follows f r r') : TestAlong f (rowTest r) (rowTest r') := by
  induction h with
  | read p h ih => exact .read p fun v => ih v trivial
  | consume _ _ _ _ => exact .outside _
  | write _ _ _ _ _ => exact .outside _
  | claim _ _ _ _ _ => exact .outside _
  | outside why => exact .outside why
  | refused h => exact h.elim
  | finish h => cases h <;> first | exact .result _ | exact .outside _

/-- How a point takes a value apart, its temporaries under their other names. -/
def _root_.Kernel.TakenParts.renamed (f : Root → Root) (p : TakenParts) : TakenParts where
  copy := p.copy
  covered := p.covered.map fun c => (c.1, c.2.1.renamed f, c.2.2)

/-- What the later parts give the rows names the activation only as the
owner of its bindings: a change of names that takes one activation's bindings
to another's takes the releases of the one to those of the other. -/
structure ReaderFollows (prm : RowParams) : Prop where
  release : ∀ {f : Root → Root} {a a' : ActId}, (∀ n, f (.binding a n) = .binding a' n) → ∀ pt gone,
    prm.release pt a' gone = releasesRenamed f (prm.release pt a gone)
  remaining : ∀ {f : Root → Root} {a a' : ActId}, (∀ n, f (.binding a n) = .binding a' n) → ∀ pt gone,
    prm.remaining pt a' gone = (prm.remaining pt a gone).map (releasesRenamed f)
  displaced : ∀ src pt a a', prm.displaced src pt a' = prm.displaced src pt a
  parts : ∀ {f : Root → Root} {a a' : ActId}, (∀ n, f (.binding a n) = .binding a' n) → ∀ pt,
    prm.parts pt a' = (prm.parts pt a).map (TakenParts.renamed f)

/-! ## The statements' rows -/

theorem writeAll_along {ws ws' : List (Place × Held)} {n n' : Row P}
    (hw : ws' = ws.map fun w => (w.1.renamed f, w.2.renamed f)) (h : Along f C n n') :
    Along f C (writeAll ws n) (writeAll ws' n') := by
  subst hw
  induction ws with
  | nil => exact h
  | cons w ws ih => exact .write w.1 w.2 trivial ih

theorem takeOne_along (p : Place) (copy : Option Bool) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) : Along f C (takeOne p copy k) (takeOne (p.renamed f) copy l) := by
  cases copy with
  | none => exact .outside _
  | some b =>
    cases b with
    | true => exact .read p fun v _ => hk v
    | false => exact .consume p false fun v _ => hk v

theorem takeHeld_along {ps ps' : List (Place × Option Bool)} {k l : List Held → Row P}
    (hp : ps' = ps.map fun e => (e.1.renamed f, e.2))
    (hk : ∀ hs, Along f C (k hs) (l (hs.map (Held.renamed f)))) : Along f C (takeHeld ps k) (takeHeld ps' l) := by
  subst hp
  induction ps generalizing k l with
  | nil => exact hk []
  | cons e ps ih => exact takeOne_along e.1 e.2 fun h => ih fun hs => hk (h :: hs)

theorem takeParts_along (parts : Option TakenParts) (p : Place) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C (takeParts parts p k) (takeParts (parts.map (TakenParts.renamed f)) (p.renamed f) l) := by
  cases parts with
  | none => exact .outside _
  | some t => exact takeOne_along p (some t.copy) hk

private theorem coveredWrites_renamed (v : Owned) (cs : List (Nat × Place × (Owned → List ObjId))) :
    coveredWrites v (cs.map fun c => (c.1, c.2.1.renamed f, c.2.2)) =
      (coveredWrites v cs).map fun ws => ws.map fun w => (w.1.renamed f, w.2.renamed f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i, q, walk⟩ := c
    simp only [List.map_cons, coveredWrites, ih]
    cases (partsOf v)[i]?.bind id <;> cases coveredWrites v cs <;> rfl

private theorem covering_renamed (parts : Option TakenParts) (left : List Nat) (v : Owned) :
    (parts.map (TakenParts.renamed f)).bind (·.covering left v) =
      (parts.bind (·.covering left v)).map fun e =>
        (e.1.map fun w => (w.1.renamed f, w.2.renamed f), releasesRenamed f e.2) := by
  cases parts with
  | none => rfl
  | some p =>
    have index : (p.renamed f).covered.map (·.1) = p.covered.map (·.1) := by
      simp only [TakenParts.renamed, List.map_map]
      rfl
    have owed : (p.renamed f).covered.map (·.2) = releasesRenamed f (p.covered.map (·.2)) := by
      simp only [TakenParts.renamed, releasesRenamed, List.map_map]
      rfl
    have writes : coveredWrites v (p.renamed f).covered =
        (coveredWrites v p.covered).map fun ws => ws.map fun w => (w.1.renamed f, w.2.renamed f) :=
      coveredWrites_renamed v p.covered
    show (p.renamed f).covering left v = (p.covering left v).map _
    unfold TakenParts.covering
    rw [index, owed, writes]
    split
    · cases coveredWrites v p.covered <;> rfl
    · rfl

private theorem parts_copy (parts : Option TakenParts) :
    (parts.map (TakenParts.renamed f)).any (·.copy) = parts.any (·.copy) := by
  cases parts <;> rfl

theorem withCovered_along (parts : Option TakenParts) (left : List Nat) (v : Owned)
    {k l : List (Place × Held) → List (Place × (Owned → List ObjId)) → Row P}
    (hk : ∀ ws rel, Along f C (k ws rel)
      (l (ws.map fun w => (w.1.renamed f, w.2.renamed f)) (releasesRenamed f rel))) :
    Along f C (withCovered parts left v k) (withCovered (parts.map (TakenParts.renamed f)) left v l) := by
  unfold withCovered
  rw [covering_renamed]
  generalize parts.bind _ = made
  by_cases none_ : left.isEmpty = true
  · rw [if_pos none_, if_pos none_]
    exact hk [] []
  · rw [if_neg none_, if_neg none_]
    cases made with
    | none => exact .outside _
    | some e => exact hk e.1 e.2

theorem propagate_along (outcome : Owned → Except String (Bool × Owned)) {ok ok' : Owned → Row P}
    {err err' : Held → Row P} (good : ∀ x, Along f C (ok x) (ok' x))
    (bad : ∀ x, Along f C (err (.owned x)) (err' (.owned x))) (h : Held) :
    Along f C (propagateCont outcome ok err h) (propagateCont outcome ok' err' (h.renamed f)) := by
  cases h with
  | owned v =>
    simp only [propagateCont, Held.renamed]
    split
    · exact good _
    · exact bad _
    · exact .outside _
  | ref _ _ => exact .outside _
  | range _ _ _ => exact .outside _

theorem ite_along {c : Prop} [Decidable c] {a b a' b' : Row P} (yes : Along f C a a') (no : Along f C b b') :
    Along f C (if c then a else b) (if c then a' else b') := by
  split
  · exact yes
  · exact no

theorem iteTo_along {α : Type} {c : Prop} [Decidable c] {F G F' G' : α → Row P} {x : α}
    (yes : Along f C (F x) (F' x)) (no : Along f C (G x) (G' x)) :
    Along f C ((if c then F else G) x) ((if c then F' else G') x) := by
  split
  · exact yes
  · exact no

theorem take_along {c : Prop} [Decidable c] (q : Place) {k l : Held → Row P}
    (hk : ∀ h, Along f C (k h) (l (h.renamed f))) :
    Along f C ((if c then (fun p k => Row.consume p k) else Row.read) q k)
      ((if c then (fun p k => Row.consume p k) else Row.read) (q.renamed f) l) := by
  split
  · exact .consume q false fun v _ => hk v
  · exact .read q fun v _ => hk v

theorem apply_along (op : ObjectOp) (h : Held) (dest : Place) (next : P) :
    Follows f (op.apply h dest next) (op.apply (h.renamed f) (dest.renamed f) next) := by
  cases op with
  | create kind walk =>
    cases h with
    | owned v => exact .finish (.create kind walk v dest next)
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
  | share =>
    cases h with
    | owned _ => exact .outside _
    | range _ _ _ => exact .outside _
    | ref q _ =>
      refine .read q fun x _ => ?_
      cases x with
      | owned v => cases v <;> first | exact .finish (.share _ dest next) | exact .outside _
      | ref _ _ => exact .outside _
      | range _ _ _ => exact .outside _

private theorem passArgs_renamed (ps : List (String × PassMode)) (hs : List Held) :
    passArgs ps (hs.map (Held.renamed f)) = (passArgs ps hs).map (argsRenamed f) := by
  induction ps generalizing hs with
  | nil => cases hs <;> rfl
  | cons p ps ih =>
    obtain ⟨x, mode⟩ := p
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [List.map_cons, passArgs, ih]
      cases passArgs ps hs with
      | error why => rfl
      | ok args => cases mode <;> cases h <;> rfl

theorem passed_along (ps : List (String × PassMode)) (hs : List Held) {k l : List (String × Held) → Row P}
    (hk : ∀ args, Along f C (k args) (l (argsRenamed f args))) :
    Along f C (withPassed ps hs k) (withPassed ps (hs.map (Held.renamed f)) l) := by
  unfold withPassed
  rw [passArgs_renamed]
  cases passArgs ps hs with
  | error why => exact .outside why
  | ok args =>
    show Along f C (k (boundArgs (referencesOf ps) args)) (l (boundArgs (referencesOf ps) (argsRenamed f args)))
    rw [argsRenamed, boundArgs_renamed]
    exact hk _

private theorem values_renamed (F : Held → Option Owned) (hs : List Held) (same : ∀ h, F (h.renamed f) = F h) :
    (hs.map (Held.renamed f)).filterMap F = hs.filterMap F := by
  rw [List.filterMap_map]
  exact congrArg (fun F => List.filterMap F hs) (funext same)

private theorem targets_renamed (args : List (String × Held)) (x : String) :
    (((argsRenamed f args).lookup x).bind (·.targets)).getD [] =
      (((args.lookup x).bind (·.targets)).getD []).map (Place.renamed f) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨y, h⟩ := a
    simp only [argsRenamed, List.map_cons, List.lookup_cons] at ih ⊢
    cases x == y with
    | false => exact ih
    | true => cases h <;> rfl

theorem enterTarget_along (mk : SourcePt → List Passed → P) (t : CallTarget) (hs : List Held) (dest : Place)
    (resume : Option P) :
    Follows f (enterTarget mk t hs dest resume)
      (enterTarget mk t (hs.map (Held.renamed f)) (dest.renamed f) resume) := by
  unfold enterTarget
  refine passed_along _ _ fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    dsimp only
    cases t.kind with
    | supplied entry => exact .finish (.call _ args [dest] r)
    | host fn writes ends =>
      dsimp only
      rw [values_renamed]
      rotate_left
      · intro h
        cases h <;> rfl
      refine ite_along ?_ ?_
      · split
        · exact .finish (.endExecution fn _ (.owned _) (some dest))
        · exact .outside _
      · have to : (writes.flatMap fun x => (((argsRenamed f args).lookup x).bind (·.targets)).getD []) =
            (writes.flatMap fun x => ((args.lookup x).bind (·.targets)).getD []).map (Place.renamed f) := by
          rw [List.map_flatMap]
          exact congrArg (fun F => List.flatMap F writes) (funext fun x => targets_renamed args x)
        rw [to]
        exact .finish (.host fn _ _ dest _ r)

theorem ownedAll_args (args : List (String × Held)) :
    ownedAll ((argsRenamed f args).map (·.2)) = ownedAll (args.map (·.2)) := by
  rw [← ownedAll_renamed (f := f) (args.map (·.2))]
  simp only [argsRenamed, List.map_map]
  rfl

theorem header_along {act act' : ActId} (names : ∀ n, f (.binding act n) = .binding act' n) (prm : RowParams)
    (src : Source) (pt : SourcePt) (pi : PosInfo) (readOnly : Bool) (beside : List ObjId) :
    HeaderAlong f { atomicHeader prm src pt act pi readOnly with beside }
      { atomicHeader prm src pt act' pi readOnly with beside } where
  beside := rfl
  readOnly := rfl
  words := rfl
  test _ := by
    simp only [atomicHeader]
    split
    · refine rowTest_along (expr_along names _ fun h => ?_)
      cases h with
      | ref _ _ => exact .outside _
      | range _ _ _ => exact .outside _
      | owned v =>
        simp only [Held.renamed]
        split
        · exact .finish (.goto _)
        · exact .finish (.goto _)
        · exact .outside _
    · exact .result true

section Statements

variable {act act' : ActId} (names : ∀ n, f (.binding act n) = .binding act' n)
  {prm : RowParams} (rd : ReaderFollows prm) {src : Source} {scope : List (String × String)} {fuel : Nat}
  {mk : SourcePt → List Passed → P} {info : PosLookup}

include names in
theorem call_along (g : SourceFn) (as : List (String × Tree)) (resume : Option P) {dests dests' : List Place}
    (hd : dests' = dests.map (Place.renamed f)) :
    Follows f (callRow mk prm src act scope fuel g as dests resume)
      (callRow mk prm src act' scope fuel g as dests' resume) := by
  subst hd
  exact callRow_along names g as dests resume fun e args r => .call e args dests r

include names in
theorem target_along (t : CallTarget) (as : List Tree) (dest : Place) (resume : Option P) :
    Follows f (targetRow mk prm src act scope fuel t as dest resume)
      (targetRow mk prm src act' scope fuel t as (dest.renamed f) resume) :=
  atoms_along names as fun hs => enterTarget_along mk t hs dest resume

include names in
theorem startTarget_along (t : CallTarget) (as : List Tree) (resume : Option P) {dest dest' : Option Place}
    (hd : dest' = dest.map (Place.renamed f)) :
    Follows f (startTargetRow mk prm src act scope fuel t as dest resume)
      (startTargetRow mk prm src act' scope fuel t as dest' resume) := by
  subst hd
  unfold startTargetRow
  refine atoms_along names as fun hs => passed_along _ hs fun args => ?_
  rw [ownedAll_args, Option.isNone_map]
  split
  · exact .outside _
  · split
    · exact .finish (.start _ args dest _ _)
    · exact .outside _
    · exact .outside _

include names in
theorem takeUpdated_along (place : Tree) (moves : Bool) {k l : Place → Held → Row P}
    (hk : ∀ q h, Along f C (k q h) (l (q.renamed f) (h.renamed f))) :
    Along f C (takeUpdated prm src act scope fuel place moves k) (takeUpdated prm src act' scope fuel place moves l) := by
  unfold takeUpdated
  refine (operands_along names prm src scope fuel).2.1 _ _ _ fun q => ite_along ?_ ?_
  · exact .consume q.place true fun v _ => hk q.place v
  · exact .read q.place fun v _ => hk q.place v

include names in
theorem update_along (u : UpdateCall) (resume : Option P) :
    Follows f (updateRow mk prm src act scope fuel u resume) (updateRow mk prm src act' scope fuel u resume) := by
  unfold updateRow
  refine takeUpdated_along names _ _ fun q v => args_along names _ fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    dsimp only
    rw [show ((u.param, v.renamed f) :: args.map fun a => (a.1, a.2.renamed f)) =
      ((u.param, v) :: args).map fun a => (a.1, a.2.renamed f) from rfl, boundArgs_renamed]
    exact .finish (.call _ _ [q] r)

include names in
theorem targetUpdate_along (u : TargetUpdate) (resume : Option P) :
    Follows f (targetUpdateRow mk prm src act scope fuel u resume)
      (targetUpdateRow mk prm src act' scope fuel u resume) := by
  unfold targetUpdateRow
  exact takeUpdated_along names _ _ fun q v => atoms_along names _ fun hs =>
    enterTarget_along mk u.target (v :: hs) q resume

include names rd in
theorem tail_along (pt : SourcePt) (fn : SourceFn) (as : List Tree) :
    Follows f (tailRow mk prm src info pt act scope fuel fn as) (tailRow mk prm src info pt act' scope fuel fn as) := by
  unfold tailRow
  refine atoms_along names as fun hs => passed_along _ hs fun args => ?_
  rw [rd.release names]
  exact .finish (.tail _ args _)

include names rd in
theorem edge_along (fn : SourceFn) (from_ : SPos) (phase : Nat) (made : List String) (target : Option Arrival)
    (own : List String) {first first' : List (Place × (Owned → List ObjId))}
    (hr : first' = releasesRenamed f first) :
    Follows f (edge mk prm info fn act from_ phase made target first own)
      (edge mk prm info fn act' from_ phase made target first' own) := by
  subst hr
  unfold edge
  split
  · exact .outside _
  · dsimp only
    rw [rd.release names, releasesRenamed, releasesRenamed, ← List.map_append]
    generalize own ++ _ = ends
    generalize first ++ _ = rel
    cases ends <;> cases rel <;> first
      | exact .finish (.goto _)
      | exact .finish (.scopeExit _ _ _)

/-! The lists a statement's row writes, takes and releases, under their
places' other names. -/

private theorem zip_held {α : Type} (l : List α) (g : α → Place) (hs : List Held) :
    (l.map fun x => (g x).renamed f).zip (hs.map (Held.renamed f)) =
      ((l.map g).zip hs).map fun w => (w.1.renamed f, w.2.renamed f) := by
  induction l generalizing hs with
  | nil => rfl
  | cons x l ih =>
    cases hs with
    | nil => rfl
    | cons h hs => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem zip_one {α : Type} (l : List α) (g : α → Place) (h : Held) :
    (l.map fun x => (g x).renamed f).zip [h.renamed f] =
      ((l.map g).zip [h]).map fun w => (w.1.renamed f, w.2.renamed f) := zip_held l g [h]

private theorem zip_value {α : Type} (l : List α) (g : α → Place) (v : Owned) :
    (l.map fun x => (g x).renamed f).zip [Held.owned v] =
      ((l.map g).zip [Held.owned v]).map fun w => (w.1.renamed f, w.2.renamed f) := zip_held l g [.owned v]

private theorem zip_ref {α : Type} (l : List α) (g : α → Place) (q : Place) (ks : List Place) :
    (l.map fun x => (g x).renamed f).zip [Held.ref (q.renamed f) (ks.map (Place.renamed f))] =
      ((l.map g).zip [Held.ref q ks]).map fun w => (w.1.renamed f, w.2.renamed f) := zip_held l g [.ref q ks]

private theorem zip_range {α : Type} (l : List α) (g : α → Place) (b : RunBase) (es ks : List Place) :
    (l.map fun x => (g x).renamed f).zip
        [Held.range ⟨b.toPlace.renamed f, b.start⟩ (es.map (Place.renamed f)) (ks.map (Place.renamed f))] =
      ((l.map g).zip [Held.range b es ks]).map fun w => (w.1.renamed f, w.2.renamed f) :=
  zip_held l g [.range b es ks]

private theorem zip_values {α : Type} (l : List α) (g : α → Place) (vs : List Owned) :
    (l.map fun x => (g x).renamed f).zip (vs.map Held.owned) =
      ((l.map g).zip (vs.map Held.owned)).map fun w => (w.1.renamed f, w.2.renamed f) := by
  rw [← zip_held, List.map_map]
  rfl

private theorem zip_taken {α : Type} (l : List α) (g : α → Place) (is : List Nat) (copy : Nat → Option Bool) :
    (((l.map fun x => (g x).renamed f).zip is).map fun (p, i) => (p, copy i)) =
      (((l.map g).zip is).map fun (p, i) => (p, copy i)).map fun e => (e.1.renamed f, e.2) := by
  induction l generalizing is with
  | nil => rfl
  | cons x l ih =>
    cases is with
    | nil => rfl
    | cons i is => simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem zip_walks {α : Type} (l : List α) (g : α → Place) (walks : List (Owned → List ObjId)) :
    (l.map fun x => (g x).renamed f).zip walks = releasesRenamed f ((l.map g).zip walks) := by
  induction l generalizing walks with
  | nil => rfl
  | cons x l ih =>
    cases walks with
    | nil => rfl
    | cons w walks => simp only [List.map_cons, List.zip_cons_cons, ih, releasesRenamed]

private theorem ownedAll_pairs (args : List (String × Held)) :
    ownedAll ((args.map fun a => (a.1, a.2.renamed f)).map (·.2)) = ownedAll (args.map (·.2)) := ownedAll_args args

private theorem write_owned (p : Place) (v : Owned) {n n' : Row P} (h : Along f C n n') :
    Along f C (.write p (.owned v) n) (.write (p.renamed f) (.owned v) n') := .write p (.owned v) trivial h

private theorem write_ref (p q : Place) (ks : List Place) {n n' : Row P} (h : Along f C n n') :
    Along f C (.write p (.ref q ks) n) (.write (p.renamed f) (.ref (q.renamed f) (ks.map (Place.renamed f))) n') :=
  .write p (.ref q ks) trivial h

private theorem write_range (p : Place) (b : RunBase) (es ks : List Place) {n n' : Row P} (h : Along f C n n') :
    Along f C (.write p (.range b es ks) n)
      (.write (p.renamed f)
        (.range ⟨b.toPlace.renamed f, b.start⟩ (es.map (Place.renamed f)) (ks.map (Place.renamed f))) n') :=
  .write p (.range b es ks) trivial h

private theorem start_bound (e : P) (args : List (String × Held)) (dest : Place) (q : P)
    (walk : Option (Owned → List ObjId)) :
    Follows f (.finish (.start e args (some dest) q walk))
      (.finish (.start e (args.map fun a => (a.1, a.2.renamed f)) (some (dest.renamed f)) q walk)) :=
  .finish (.start e args (some dest) q walk)

private theorem start_whole (e : P) (args : List (String × Held)) (q : P) (walk : Option (Owned → List ObjId)) :
    Follows f (.finish (.start e args none q walk))
      (.finish (.start e (args.map fun a => (a.1, a.2.renamed f)) none q walk)) :=
  .finish (.start e args none q walk)

private theorem ownedAll_one (h : Held) : ownedAll [h.renamed f] = ownedAll [h] := ownedAll_renamed (f := f) [h]

private theorem releases_isEmpty (rel : List (Place × (Owned → List ObjId))) :
    (releasesRenamed f rel).isEmpty = rel.isEmpty := by
  cases rel <;> rfl

private theorem write_states (map : RootMap f) (ts : List ((String × Tree) × ObjId)) (pos : SPos)
    (a : ActId) {n n' : Row P} (h : Along f C n n') :
    Along f C
      (writeAll (ts.map fun t => (Place.binding a (binderName t.1.1 pos), .ref ⟨.state t.2, []⟩)) n)
      (writeAll (ts.map fun t => ((Place.binding a (binderName t.1.1 pos)).renamed f, .ref ⟨.state t.2, []⟩)) n') := by
  refine writeAll_along ?_ h
  simp only [List.map_map, Function.comp_def, Held.renamed, Place.renamed, map.state, List.map_nil]

/-- Close that a list of a statement's row is that of the other activation's
row under its places' other names. -/
local macro "listed" : tactic => `(tactic|
  first
    | with_reducible rfl
    | exact zip_held _ _ _
    | exact zip_one _ _ _
    | exact zip_value _ _ _
    | exact zip_ref _ _ _ _
    | exact zip_range _ _ _ _ _
    | exact zip_values _ _ _
    | exact zip_taken _ _ _ _
    | exact zip_walks _ _ _
    | rfl
    | (simp only [List.map_map]; rfl)
    | (repeat' split
       all_goals first
         | rfl
         | (rw [List.map_filterMap]
            refine congrArg (fun F => List.filterMap F _) (funext fun x => ?_)
            simp only [Option.map_bind, Option.map_map, Function.comp_def]
            rfl)))

set_option maxHeartbeats 16000000 in
include names rd in
theorem stmt_along (map : RootMap f) (pt : SourcePt) (fn : SourceFn) (pi : PosInfo) :
    Follows f (stmtRow mk prm src info pt act fn pi) (stmtRow mk prm src info pt act' fn pi) := by
  have own : Place.binding act' = fun n => (Place.binding act n).renamed f := by
    funext n
    simp only [Place.binding, Place.renamed, names]
  have slot : ∀ i, listSlot act' i = (listSlot act i).renamed f := by
    intro i
    simp only [listSlot, own]
  simp only [stmtRow, routeReturn, own, slot, rd.release names, rd.displaced src pt act act', rd.parts names,
    parts_copy, releases_isEmpty, List.length_map]
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact .finish (.goto _)
    | with_reducible exact .finish (.ret _)
    | with_reducible exact .finish (.join _)
    | with_reducible exact .finish (.joinOne _ _)
    | with_reducible exact .finish (.atomicEnd _)
    | with_reducible exact .finish (.scopeExit _ _ _)
    | with_reducible exact .finish (.atomicBegin _ _ (header_along names _ _ _ _ _ _))
    | exact .finish (.scopeExit _ [(_, _)] _)
    | (with_reducible refine edge_along names rd _ _ _ _ _ _ ?_
       listed)
    | (with_reducible refine call_along names _ _ _ ?_
       listed)
    | with_reducible exact target_along names _ _ _ _
    | (with_reducible refine startTarget_along names _ _ _ ?_
       rfl)
    | with_reducible exact update_along names _ _
    | with_reducible exact targetUpdate_along names _ _
    | with_reducible exact tail_along names rd _ _ _
    | with_reducible exact apply_along _ _ _ _
    | (with_reducible refine propagate_along _ ?_ ?_ _ <;> intro _)
    | with_reducible refine write_states map _ _ _ ?_
    | (with_reducible refine writeAll_along ?_ ?_
       · listed)
    | with_reducible refine .write _ _ trivial ?_
    | with_reducible refine write_owned _ _ ?_
    | with_reducible refine write_ref _ _ _ ?_
    | with_reducible refine write_range _ _ _ _ ?_
    | with_reducible exact start_bound _ _ _ _ _
    | with_reducible exact start_whole _ _ _ _
    | refine write_ref _ _ _ (.read _ fun h _ => ?_)
    | (with_reducible refine takeHeld_along ?_ fun hs => ?_
       · listed)
    | with_reducible refine takeOne_along _ _ fun h => ?_
    | with_reducible refine takeParts_along _ _ fun h => ?_
    | with_reducible refine withCovered_along _ _ _ fun ws rel => ?_
    | with_reducible refine take_along _ fun h => ?_
    | with_reducible refine .read _ fun h _ => ?_
    | with_reducible refine handles_along names _ fun os => ?_
    | with_reducible refine args_along names _ fun args => ?_
    | (with_reducible refine (operands_along names _ _ _ _).2.1 _ _ _ fun q => ?_
       try dsimp only [KeyedPlace.renamed])
    | with_reducible refine (operands_along names _ _ _ _).1 _ _ _ fun h => ?_
    | with_reducible refine expr_along names _ fun h => ?_
    | with_reducible refine exprs_along names _ fun hs => ?_
    | with_reducible refine ite_along ?_ ?_
    | with_reducible refine iteTo_along ?_ ?_
    | simp only [ownedAll_one, ownedAll_renamed, ownedAll_pairs, List.length_map, List.length_cons, List.length_nil,
        Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_true, ite_false]
    | (cases ‹Held› <;> simp only [Held.renamed])
    | split

include names rd in
private theorem holdRow_along (pt : SourcePt) (pi : PosInfo) (m : PartMove) (second : Nat) :
    Follows f (holdRow mk prm src pt act pi m second) (holdRow mk prm src pt act' pi m second) := by
  unfold holdRow
  rw [rd.remaining names]
  cases prm.remaining pt act m.ended with
  | none => exact .outside _
  | some rest =>
    simp only [Option.map_some]
    generalize m.held = held
    induction held with
    | nil => exact .finish (.scopeExit [] rest _)
    | cons entry held ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      refine (operands_along names _ _ _ _).1 _ _ _ fun v => ?_
      have at_ : ∀ n, Place.binding act' n = (Place.binding act n).renamed f := fun n => by
        simp only [Place.binding, Place.renamed, names]
      rw [at_]
      exact .write _ v trivial ih

set_option maxHeartbeats 1000000 in
include names rd in
private theorem listRow_along (pt : SourcePt) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    Follows f (listRow mk prm src pt act pi es i second) (listRow mk prm src pt act' pi es i second) := by
  have slot : ∀ i, listSlot act' i = (listSlot act i).renamed f := by
    intro i
    simp only [listSlot, Place.binding, Place.renamed, names]
  simp only [listRow, slot]
  repeat' first
    | with_reducible exact .outside _
    | (with_reducible refine call_along names _ _ _ ?_
       rfl)
    | with_reducible exact target_along names _ _ _ _
    | with_reducible exact holdRow_along names rd _ _ _ _
    | with_reducible exact apply_along _ _ _ _
    | with_reducible exact .write _ _ trivial (.finish (.goto _))
    | with_reducible refine (operands_along names _ _ _ _).1 _ _ _ fun h => ?_
    | with_reducible refine expr_along names _ fun h => ?_
    | with_reducible refine ite_along ?_ ?_
    | split

include names rd in
/-- The row at each point of a source, in two activations [GRAM-13]. -/
theorem sourceRow_along (map : RootMap f) (pt : SourcePt) :
    Follows f (sourceRowWith mk prm src info pt act) (sourceRowWith mk prm src info pt act') := by
  simp only [sourceRowWith]
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact listRow_along names rd _ _ _ _ _
    | with_reducible exact stmt_along names rd map _ _ _
    | with_reducible exact holdRow_along names rd _ _ _ _
    | with_reducible refine ite_along ?_ ?_
    | split

end Statements

end RowsAlong

/-! ## The rows of a member -/

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- The name in the activation that reached the site of each binding a row of
the member names: `own` runs the member. -/
def inBase : Root → Root
  | .binding a n =>
    if a = own ∨ a = w.home own n then .binding w.base n
    else if a = w.base then .binding (w.home own n) n else .binding a n
  | r => r

theorem inBase_own (n : String) : w.inBase own (.binding own n) = .binding w.base n := by
  simp only [inBase, true_or, ite_true]

/-- The place the member's row names is, in the exchanged store, the place
the source's row names. -/
theorem exchange_place (p : Place) : (w.place own p).renamed (w.exchange own) = p.renamed (w.inBase own) := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a n =>
    by_cases h : a = own
    · subst h
      by_cases e : w.home a n = w.base <;> simp [place, Place.renamed, exchange, swapOwner, inBase, e]
    · by_cases e : a = w.home own n
      · by_cases b : a = w.base
        · simp [place, Place.renamed, exchange, swapOwner, inBase, h, ← e, ← b]
        · simp [place, Place.renamed, exchange, swapOwner, inBase, h, ← e, b]
      · simp only [place, Place.renamed, exchange, swapOwner, inBase, h, e, ite_false, or_self]
  | _ => rfl

theorem inBase_place (p : Place) : (w.place own p).renamed (w.inBase own) = p.renamed (w.inBase own) := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a n =>
    by_cases h : a = own
    · subst h
      simp [place, Place.renamed, inBase]
    · simp only [place, h, ite_false]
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

/-- `g` names a store as the source's rows see it where the member runs, and
`f` takes the names the source's rows have in the member's activation to those
they have in the one that reached the site. The two agree at every place a row
of the member names. -/
structure Reads (g f : Root → Root) : Prop where
  place : ∀ p, (w.place own p).renamed g = p.renamed f
  again : ∀ p, (w.place own p).renamed f = p.renamed f

/-- The names the exchange gives, seen through a further change `h` of names,
as the exchanges of other members running are. -/
theorem reads (h : Root → Root) : w.Reads own (h ∘ w.exchange own) (h ∘ w.inBase own) where
  place p := congrArg (Place.renamed h) (w.exchange_place own p)
  again p := congrArg (Place.renamed h) (w.inBase_place own p)

/-- A value names no binding as the member's own that is declared outside it:
the two changes of names agree on it. The member's rows write such values
alone. -/
def Sound (g f : Root → Root) (h : Held) : Prop := h.renamed g = h.renamed f

/-- The control a row of the member ends with is made of one that the source's
row, in the activation that reached the site, ends with under `C`. -/
def Ends (C : Control SourcePt → Control SourcePt → Prop) (c c' : Control SourcePt) : Prop :=
  ∃ d, c = w.control own d ∧ C d c'

/-- Why the member has no step where the source's row makes a self-tail
transfer [FN-10]. -/
def Refused (C : Control SourcePt → Control SourcePt → Prop) (why : String) (c' : Control SourcePt) : Prop :=
  why = whyTail ∧ ∃ e args rel, C (.tail e args rel) c'

/-- A row of the member makes the accesses of the row it is made of, which
runs in the activation that reached the site [PAR-1]. -/
theorem row_along {g f : Root → Root} (names : w.Reads own g f) {C : Control SourcePt → Control SourcePt → Prop}
    {r r' : Row SourcePt} (along : RowsAlong.Along f C r r') :
    RowAlong g (Sound g f) (Refused C) (w.Ends own C) (w.row own r) r' := by
  have to := names.place
  have into := w.held_renamed own to
  have sound : ∀ h, Sound g f (w.held own h) := fun h => (into h).trans (w.held_renamed own names.again h).symm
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
  | refused h => exact h.elim
  | finish h =>
    rename_i c c'
    cases c <;> first
      | exact .refused ⟨rfl, _, _, _, h⟩
      | exact .finish ⟨_, rfl, h⟩

theorem inBase_rootMap : RootMap (w.inBase own) where
  binding a n := by
    simp only [inBase]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  state _ := rfl
  constant _ := rfl
  frozen _ := rfl
  word _ := rfl

/-- The step a member's own row makes at a point is, from the exchanged
store, the step the source's row makes there in the activation that reached
the site: the same accesses and records, the same store and the same control,
under that activation's names. This holds of every construct of the table. A
transfer out of the member's region and the end of a scope declared outside it
are left to the starter by `control` alone, and a self-tail transfer has no
step [PAR-1, PAR-2, FN-10]. `h` is what the other members running, of other
activations, change of names; it moves none of this activation's. -/
theorem sourceRow_run {h : Root → Root} (m : RootMap h) (inj : ∀ a b, h a = h b → a = b)
    (still : ∀ n, h (.binding w.base n) = .binding w.base n) {prm : RowParams} (rd : RowsAlong.ReaderFollows prm)
    (src : Source) (info : PosLookup) (pt : SourcePt) {R : StrandReach} (inOrder : R.redirect = []) {s t : Store}
    (acc : List RowEvent)
    (seen : NamedAs (h ∘ w.exchange own) (Sound (h ∘ w.exchange own) (h ∘ w.inBase own)) s t) :
    ResultAlong (h ∘ w.exchange own) (Sound (h ∘ w.exchange own) (h ∘ w.inBase own))
      (Refused (RowsAlong.ControlAlong (h ∘ w.inBase own))) (w.Ends own (RowsAlong.ControlAlong (h ∘ w.inBase own)))
      (execRow R (w.row own (sourceRowOf prm src info pt own)) s acc)
      (execRow R (sourceRowOf prm src info pt w.base) t (acc.map (RowEvent.renamed (h ∘ w.exchange own)))) := by
  have names : ∀ n, (h ∘ w.inBase own) (.binding own n) = .binding w.base n := fun n =>
    (congrArg h (w.inBase_own own n)).trans (still n)
  exact (w.row_along own (w.reads own h)
    (RowsAlong.sourceRow_along names rd (m.comp (w.inBase_rootMap own)) pt)).run
      (m.comp (swapOwner_rootMap _ _)) (fun _ _ e => swapOwner_injective _ _ (inj _ _ e)) (fun _ => rfl) inOrder acc
      seen

end MemberAt

/-- The step a callee's row makes, whose activation is neither the member's
nor one that holds a binding the member names, is the same row's step from the
exchanged store. -/
theorem RowsAlong.callee_run {g : Root → Root} (m : RootMap g) (inj : ∀ a b, g a = g b → a = b) {act : ActId}
    (apart : ∀ n, g (.binding act n) = .binding act n) {prm : RowParams} (rd : RowsAlong.ReaderFollows prm)
    (src : Source) (info : PosLookup) (pt : SourcePt) {R : StrandReach} (inOrder : R.redirect = []) {s t : Store}
    (acc : List RowEvent) (seen : NamedAs g (fun _ => True) s t) :
    ResultAlong g (fun _ => True) (fun _ _ => False) (RowsAlong.ControlAlong g)
      (execRow R (sourceRowOf prm src info pt act) s acc)
      (execRow R (sourceRowOf prm src info pt act) t (acc.map (RowEvent.renamed g))) :=
  (RowsAlong.sourceRow_along apart rd m pt).run m inj (fun _ => trivial) inOrder acc seen

end Kernel
