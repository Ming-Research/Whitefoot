module

public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.Overlap

/-!
# What the types of roots at a reference depend on

`RowEdit.reachTy` gives a frozen value the type a recorded handle of it names.
At every other root it is the typing it extends (`reachTy_of`). It reads the
frozen values of the store and, at each recorded place, the handle and its
type (`handleHead`), so it is unchanged by a step that keeps these
(`reachTy_kept`).
-/

@[expose] public section


namespace Kernel
namespace RowOperands

theorem get_congr {s u : Store} {p : Place} (h : s.root? p.root = u.root? p.root) :
    s.get? p = u.get? p := by
  unfold Store.get?
  rw [h]

theorem route_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {R : Root} (h : s.root? R = u.root? R) :
    ∀ (l : Path) (q : Place) (t : Ty), q.root = R → RowEdit.route tc s q t l = RowEdit.route tc u q t l
  | [], _, _, _ => rfl
  | i :: rest, q, t, hq => by
    have hg : s.get? q = u.get? q := get_congr (by rw [hq]; exact h)
    have r1 : ∀ a, RowEdit.route tc s (q.below [i]) a rest = RowEdit.route tc u (q.below [i]) a rest :=
      fun a => route_congr h rest (q.below [i]) a hq
    rw [RowEdit.route, RowEdit.route]
    cases rest with
    | nil => simp only [hg, r1]
    | cons j tail =>
      have r2 : ∀ e, RowEdit.route tc s (q.below [i, j]) e tail =
          RowEdit.route tc u (q.below [i, j]) e tail :=
        fun e => route_congr h tail (q.below [i, j]) e hq
      simp only [hg, r1, r2]
termination_by l => l.length

theorem addressTy_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.addressTy tc s rt q = RowEdit.addressTy tc u rt' q := by
  unfold RowEdit.addressTy
  rw [ht]
  congr 1
  funext t
  exact route_congr h q.path ⟨q.root, []⟩ t rfl

theorem storageAt_congr {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : s.root? q.root = u.root? q.root) (ht : rt q.root = rt' q.root) :
    RowEdit.storageAt tc s rt q = RowEdit.storageAt tc u rt' q := by
  unfold RowEdit.storageAt
  rw [addressTy_congr h ht]

end RowOperands

namespace RowEdit

section
variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {hs : List Place}

/-- A root that is no frozen value keeps its declared type. -/
theorem reachTy_of {r : Root} (nf : r.isFrozen = false) : reachTy tc s rt hs r = rt r := by
  cases r with
  | frozen o => cases nf
  | _ => rfl

/-- What a store with the same frozen values holds at each. -/
theorem frozen_root (same : u.frozenRoots = s.frozenRoots) (o : ObjId) :
    u.root? (.frozen o) = s.root? (.frozen o) := by
  have listed : ∀ l : List (Root × Held),
      l.find? (·.1 == .frozen o) = (l.filter (·.1.isFrozen)).find? (·.1 == .frozen o) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases e : x.1 == Root.frozen o with
      | true =>
        have f : x.1.isFrozen = true := by rw [eq_of_beq e]; rfl
        rw [List.filter_cons_of_pos (by simpa using f)]
        simp only [List.find?_cons, e]
      | false =>
        cases f : x.1.isFrozen with
        | true =>
          rw [List.filter_cons_of_pos (by simpa using f)]
          simp only [List.find?_cons, e]
          exact ih
        | false =>
          rw [List.filter_cons_of_neg (by simp [f])]
          simp only [List.find?_cons, e]
          exact ih
  unfold Store.root?
  rw [listed u.roots, listed s.roots]
  exact congrArg (fun l => (List.find? (·.1 == Root.frozen o) l).map (·.2)) same

theorem contentTy_kept (same : u.frozenRoots = s.frozenRoots) :
    ∀ (n : Nat) (xs : List (ObjId × Ty)) (o : ObjId), contentTy tc u n xs o = contentTy tc s n xs o
  | 0, _, _ => rfl
  | n + 1, xs, o => by
    unfold contentTy
    refine congrArg (List.findSome? · xs) (funext fun x => ?_)
    obtain ⟨y, t⟩ := x
    simp only [frozen_root same, contentTy_kept same n]

theorem filterMap_same {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x (List.mem_cons_self ..),
      filterMap_same fun y mem => same y (List.mem_cons_of_mem _ mem)]

/-- The typing at recorded handles is unchanged where the frozen values and the
handles are, at every root the typing it extends agrees at. -/
theorem reachTy_kept (same : u.frozenRoots = s.frozenRoots)
    (heads : ∀ q ∈ hs, handleHead tc u rt' q = handleHead tc s rt q) {r : Root}
    (agree : r.isFrozen = false → rt' r = rt r) : reachTy tc u rt' hs r = reachTy tc s rt hs r := by
  cases r with
  | frozen o =>
    unfold reachTy
    have listed : hs.filterMap (handleHead tc u rt') = hs.filterMap (handleHead tc s rt) :=
      filterMap_same heads
    simp only [listed, same, contentTy_kept same]
  | _ => simpa only [reachTy] using agree rfl

/-- What a recorded place gives is unchanged where its value and its type are. -/
theorem handleHead_kept {q : Place} (value : u.get? q = s.get? q)
    (type : addressTy tc u rt' q = addressTy tc s rt q) : handleHead tc u rt' q = handleHead tc s rt q := by
  unfold handleHead
  rw [value, type]

/-- What a recorded place gives reads the store at the place's root. -/
theorem handleHead_root {q : Place} (root : u.root? q.root = s.root? q.root) (type : rt' q.root = rt q.root) :
    handleHead tc u rt' q = handleHead tc s rt q :=
  handleHead_kept (RowOperands.get_congr root) (RowOperands.addressTy_congr root type)

/-- A write of a root that is no frozen value keeps every frozen value. -/
theorem frozen_setRoot {r : Root} (nf : r.isFrozen = false) (v : Option Held) :
    (s.setRoot r v).frozenRoots = s.frozenRoots := by
  have rest : (s.roots.filter (·.1 != r)).filter (·.1.isFrozen) = s.roots.filter (·.1.isFrozen) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    cases e : x.1.isFrozen with
    | false => rfl
    | true =>
      have ne : x.1 ≠ r := fun eq => by rw [eq, nf] at e; cases e
      simp [ne]
  cases v with
  | none => exact rest
  | some v =>
    show List.filter _ (_ :: _) = _
    rw [List.filter_cons_of_neg (by simp [nf])]
    exact rest

theorem frozen_put {q : Place} (nf : q.root.isFrozen = false) {w : Option Held} (put : s.put q w = some u) :
    u.frozenRoots = s.frozenRoots := by
  unfold Store.put at put
  split at put
  · cases put
    exact frozen_setRoot nf _
  · split at put
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact frozen_setRoot nf _
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
      exact frozen_setRoot nf _
    · cases put

theorem frozen_drop (act : ActId) : (s.dropActivation act).frozenRoots = s.frozenRoots := by
  show List.filter _ (List.filter _ _) = _
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  obtain ⟨r, h⟩ := x
  cases r <;> rfl

/-- No access of a row changes a frozen value. -/
theorem advance_frozen {P : Type} {r : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (step : RowAdvance r row s a added next u) : u.frozenRoots = s.frozenRoots := by
  by_cases kind : a.kind = .read
  · rw [step.read_store kind]
  have nf := step.unfrozen kind
  cases step with
  | read => rfl
  | consume _ _ _ put | write _ _ put => exact frozen_put nf put
  | @claim _ _ _ _ _ _ value _ _ _ _ _ put =>
    cases value with
    | none => cases put; rfl
    | some => exact frozen_put nf put

theorem prefix_frozen {P : Type} {r : StrandReach} {start row : Row P} {es : List RowEvent}
    (path : RowPrefix r start s row u es) : u.frozenRoots = s.frozenRoots := by
  induction path with
  | entry => rfl
  | step _ move ih => exact (advance_frozen move).trans ih

/-- The frozen values fit what their handles name in another store with the same
frozen values and the same declared types, where each root with a type holds
what it did. -/
theorem fits_moved (same : u.frozenRoots = s.frozenRoots)
    (roots : ∀ r, (rt r).isSome = true → u.root? r = s.root? r) (types : rt' = rt) (fits : FrozenFits tc rt s) :
    FrozenFits tc rt' u := by
  subst types
  intro o T top
  have heads : ∀ q, handleHead tc u rt' q = handleHead tc s rt' q := by
    intro q
    cases typed : rt' q.root with
    | some t => exact handleHead_root (roots _ (by rw [typed]; rfl)) rfl
    | none =>
      have none_ : ∀ w : Store, handleHead tc w rt' q = none := fun w => by
        unfold handleHead addressTy
        rw [typed]
        simp only [Option.bind_none]
        split <;> first | rfl | (rename_i h; cases h)
      rw [none_, none_]
  have prior : FrozenOccurrence tc s rt' o T := by
    induction top with
    | @head q _ _ h => exact .head (q := q) ((heads q).symm.trans h)
    | nested _ root get addr ty ih =>
      exact .nested ih ((frozen_root same _).symm.trans root) get addr ty
  obtain ⟨v, value, fit⟩ := fits o T prior
  exact ⟨v, (frozen_root same o).trans value, fit⟩

variable [DecidableEq Ty] {want : Ty} {q : Place}

theorem typedAt_root (h : rt' q.root = rt q.root) : typedAt tc s rt' want q = typedAt tc s rt want q := by
  unfold typedAt
  cases hr : q.root with
  | constant => rfl
  | _ =>
    rw [hr] at h
    simp only [h]

/-- A place in a frozen value is a typed position: its type is the handle's
that leads to it. -/
theorem typedAt_frozen (closed : ∀ o, rt (.frozen o) = none) (h : q.root.isFrozen = true) :
    typedAt tc s rt want q = true := by
  unfold typedAt
  cases hr : q.root with
  | constant => rfl
  | frozen => simp only [closed]
  | _ => rw [hr] at h; cases h

/-- A typed position under a root that has a declared type is a part of it. -/
theorem typedAt_type (nc : ∀ c, q.root ≠ .constant c) (some_ : (rt q.root).isSome = true)
    (typed : typedAt tc s rt want q = true) :
    ∃ T, rt q.root = some T ∧ typeUnder tc s T ⟨q.root, []⟩ q = some want := by
  obtain ⟨T, root⟩ := Option.isSome_iff_exists.mp some_
  refine ⟨T, root, ?_⟩
  unfold typedAt at typed
  cases hr : q.root with
  | constant c => exact absurd hr (nc c)
  | _ =>
    rw [hr] at root
    simpa only [hr, root, beq_iff_eq] using typed

/-- The root of a typed position has a declared type but where it is a
constant or a frozen value. -/
theorem typedAt_some (nc : ∀ c, q.root ≠ .constant c) (nf : q.root.isFrozen = false)
    (typed : typedAt tc s rt want q = true) : (rt q.root).isSome = true := by
  unfold typedAt at typed
  cases hr : q.root with
  | constant c => exact absurd hr (nc c)
  | frozen => rw [hr] at nf; cases nf
  | _ =>
    cases ht : rt q.root with
    | some => rw [← hr, ht]; rfl
    | none =>
      rw [hr] at ht
      simp only [hr, ht] at typed
      cases typed

omit [DecidableEq Ty] in
/-- The root of a place with an address has a declared type. -/
theorem address_some {z : Place} {t : Ty} (root : z.root = q.root) (addr : RowEdit.addressTy tc s rt q = some t) :
    (rt z.root).isSome = true := by
  obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp addr
  rw [root, eq]
  rfl

/-- So has the root of a descriptor word. -/
theorem word_some (word : wordTyped tc s rt want q = true) : (rt q.root).isSome = true := by
  unfold wordTyped at word
  cases ht : rt q.root with
  | some => rfl
  | none => simp [ht] at word

/-- It is of no activation. -/
theorem outside_frozen {act : ActId} {q : Place} (h : q.root.isFrozen = true) : outsideAct act q = true := by
  unfold outsideAct
  cases hr : q.root with
  | binding => rw [hr] at h; cases h
  | _ => rfl

theorem wordTyped_types (h : rt' q.root = rt q.root) : wordTyped tc s rt' want q = wordTyped tc s rt want q := by
  unfold wordTyped
  rw [h]

/-- Outside the frozen values, recorded handles say nothing of a place's type. -/
theorem typedAt_reach (nf : q.root.isFrozen = false) :
    typedAt tc s (reachTy tc s rt hs) want q = typedAt tc s rt want q :=
  typedAt_root (reachTy_of nf)

theorem wordTyped_reach (nf : q.root.isFrozen = false) :
    wordTyped tc s (reachTy tc s rt hs) want q = wordTyped tc s rt want q :=
  wordTyped_types (reachTy_of nf)

end

end RowEdit

section
variable {Ty : Type}

namespace RowOperands

/-- Where the resolution of a written place starts: the selection its
reference variable holds, an earlier binding of the node first, or its root's. -/
def startSel (c : Ctx Ty) (st : Store) (act : ActId) (refs : List (String × Option Sel))
    (p : RPlace Ty) : Option Sel :=
  match holderOf c p with
  | some r =>
    match refs.lookup r with
    | some sel => sel
    | none => (st.root? (.binding act r)).bind Held.sel?
  | none => rootSel st act p.root

/-- A resolution is its start followed by the steps written below it. -/
theorem resolve_split (step : Sel → StepR Ty → Option Sel) (c : Ctx Ty) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) :
    resolvePlaceWith step c.body st act refs p =
      (writtenSteps c p).2.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a)
        (startSel c st act refs p) := by
  rcases p with ⟨root, steps⟩
  cases root
  case binding r =>
    cases steps with
    | nil => rfl
    | cons a rest =>
      cases a
      case deref =>
        cases hr : c.body.isRef r <;>
          simp [resolvePlaceWith, writtenSteps, holderOf, startSel, hr] <;>
          first | rfl | (cases List.lookup r refs <;> rfl)
      all_goals rfl
  all_goals rfl

end RowOperands

/-- A location up to its handle starts where the location does. -/
theorem Loc.handle_root {Ty : Type} {l k : Loc Ty} (h : l.handlePart = some k) : k.known.root = l.known.root := by
  cases l with
  | path p =>
    obtain ⟨front, _, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some k from h)
    rfl
  | cover a t suf crossed =>
    simp only [Loc.handlePart] at h
    split at h
    · cases h
      rfl
    · split at h
      · cases h
        rfl
      · obtain ⟨front, _, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl

theorem beforeContent_none : ∀ {ss : List (StepR Ty)}, .content ∉ ss → beforeContent ss = none
  | [], _ => rfl
  | s :: ss, no => by
    have rest : beforeContent ss = none := beforeContent_none fun h => no (List.mem_cons_of_mem _ h)
    cases s <;> first | exact absurd List.mem_cons_self no | simp [beforeContent, rest]

theorem beforeContent_at : ∀ {ss rest : List (StepR Ty)}, .content ∉ ss →
    beforeContent (ss ++ .content :: rest) = some ss
  | [], _, _ => rfl
  | a :: ss, rest, no => by
    have more : beforeContent (ss ++ .content :: rest) = some ss :=
      beforeContent_at fun m => no (List.mem_cons_of_mem _ m)
    cases a <;> first | exact absurd List.mem_cons_self no | simp [beforeContent, more]

theorem beforeContent_append {ss : List (StepR Ty)} (no : .content ∉ ss) :
    ∀ steps : List (StepR Ty), beforeContent (steps ++ ss) = beforeContent steps
  | [] => beforeContent_none no
  | s :: steps => by
    have rest := beforeContent_append no steps
    cases s <;> simp [beforeContent, rest]

theorem pathSelectors_extend (st : Store) (act : ActId) (prior : String → Option (List Place)) (p : RPlace Ty)
    {ss : List (StepR Ty)} (nd : .deref ∉ ss) : pathSelectors st act prior (p.extend ss) = pathSelectors st act prior p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil =>
      cases ss with
      | nil => rfl
      | cons s ss => cases s <;> first | rfl | exact absurd List.mem_cons_self nd
    | cons s steps => cases s <;> rfl
  | _ => rfl

theorem RowEdit.inheritedFrozen_extend (st : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    {ss : List (StepR Ty)} (nd : .deref ∉ ss) : RowEdit.inheritedFrozen st act refs (p.extend ss) = RowEdit.inheritedFrozen st act refs p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil =>
      cases ss with
      | nil => rfl
      | cons s ss => cases s <;> first | rfl | exact absurd List.mem_cons_self nd
    | cons s steps => cases s <;> rfl
  | _ => rfl

/-- A written place extended by steps that leave no reference and enter no
frozen value is judged at the types it is. -/
theorem RowEdit.writtenTy_extend (c : Ctx Ty) (val : Valuation) (entry now : Store) (rt : Root → Option Ty) (act : ActId)
    (refs : List (String × Option Sel)) (prior : String → Option (List Place)) (p : RPlace Ty)
    {ss : List (StepR Ty)} (nd : .deref ∉ ss) (nc : .content ∉ ss) :
    RowEdit.writtenTy c val entry now rt act refs prior (p.extend ss) =
      RowEdit.writtenTy c val entry now rt act refs prior p := by
  have crossed : ∀ st, crossedHandle c.tc c.body val st now act refs (p.extend ss) =
      crossedHandle c.tc c.body val st now act refs p := by
    intro st
    unfold crossedHandle
    simp only [RPlace.extend, beforeContent_append nc]
  unfold RowEdit.writtenTy RowEdit.writtenHeads
  have root : (p.extend ss).root = p.root := rfl
  simp only [root, pathSelectors_extend _ _ _ _ nd, crossed,
    RowEdit.inheritedFrozen_extend _ _ _ _ nd]

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem RowRun.typesAfter_extend (d : RowRun C P Ty) (s : Store) (prior : List RowEvent) (p : RPlace Ty)
    {ss : List (StepR Ty)} (nd : .deref ∉ ss) (nc : .content ∉ ss) :
    d.typesAfter s prior (p.extend ss) = d.typesAfter s prior p :=
  RowEdit.writtenTy_extend _ _ _ _ _ _ _ _ _ nd nc

omit [DecidableEq Ty] in
/-- `RowRun.typesAfter_of` of the types themselves. -/
theorem RowEdit.writtenTy_of {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty} {act : ActId}
    {refs : List (String × Option Sel)} {prior : String → Option (List Place)} {p : RPlace Ty} {r : Root}
    (nf : r.isFrozen = false) : RowEdit.writtenTy c val entry now rt act refs prior p r = rt r :=
  RowEdit.reachTy_of nf

/-- Outside the frozen values, a written place is judged at the declared types. -/
theorem RowRun.typesAfter_of (d : RowRun C P Ty) {s : Store} {prior : List RowEvent} {p : RPlace Ty} {r : Root}
    (nf : r.isFrozen = false) : d.typesAfter s prior p r = d.R.rootTy d.st.frames s r :=
  RowEdit.reachTy_of nf

theorem RowRun.typesIn_of (d : RowRun C P Ty) {s : Store} {a : CaptureState Ty} {p : RPlace Ty} {r : Root}
    (nf : r.isFrozen = false) : d.typesIn s a p r = d.R.rootTy d.st.frames s r :=
  RowEdit.reachTy_of nf

/-- The types a written place is judged at are those of the bindings made before it. -/
theorem RowRun.typesAfter_same (d : RowRun C P Ty) {s : Store} {prior prior' : List RowEvent} (p : RPlace Ty)
    (refs : boundSoFar d.f.act prior = boundSoFar d.f.act prior')
    (supports : boundSelectors d.f.act prior = boundSelectors d.f.act prior') :
    d.typesAfter s prior p = d.typesAfter s prior' p := by
  unfold RowRun.typesAfter
  rw [refs, supports]

/-- So is a storage outside the frozen values. -/
theorem RowRun.storage_after (d : RowRun C P Ty) {s : Store} {prior : List RowEvent} {p : RPlace Ty} {q : Place}
    (nf : q.root.isFrozen = false) : RowEdit.storageAt d.R.tc s (d.typesAfter s prior p) q =
      RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) q := by
  unfold RowEdit.storageAt
  rw [RowOperands.addressTy_congr rfl (d.typesAfter_of nf)]

/-- The place of an edit is judged at the declared types: no edit is in a
frozen value [SHARE-1]. -/
theorem RowAccess.edit_address {d : RowRun C P Ty} (x : RowAccess d) (nr : x.access.kind ≠ .read) (p : RPlace Ty) :
    RowEdit.addressTy d.R.tc x.before (d.typesAfter x.before x.prior p) x.access.place =
      RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place :=
  RowOperands.addressTy_congr rfl (d.typesAfter_of (x.unfrozen nr))

/-- A type read under the place an access edits, at the types its written
place reaches, is the one read at the declared types. -/
theorem RowAccess.typed_under {d : RowRun C P Ty} (x : RowAccess d) (nr : x.access.kind ≠ .read) {p : RPlace Ty}
    {q : Place} {t : Ty} (root : q.root = x.access.place.root)
    (typed : RowEdit.addressTy d.R.tc x.before (d.typesAfter x.before x.prior p) q = some t) :
    RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = some t :=
  (RowOperands.addressTy_congr rfl (d.typesAfter_of (by rw [root]; exact x.unfrozen nr))).symm.trans typed

end

/-- A place a waiting call can install its result at is the last part of the
value above it. -/
theorem pending_last {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty}
    {d : Place} (h : pendingPosition tc s rt t d = true) : lastPart s d = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1

/-- It is in no frozen value. -/
theorem pending_unfrozen {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty}
    {d : Place} (h : pendingPosition tc s rt t d = true) : d.root.isFrozen = false := by
  simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2

end Kernel
