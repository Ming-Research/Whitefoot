module

public import Whitefoot.DescribeProof.HeldReferences.Known
public import Whitefoot.DescribeProof.ClauseReads.Selected
public import Whitefoot.DescribeProof.Forms.Names

/-!
# A place stays found over acts that only read (part L8, #2181)

A row finds a place, evaluates more operands and then uses the place. The acts of
those evaluations give no root a new version and name nothing again (`steady`), so
the state after them has each name, version and target the one before had, with the
same contents (`Later`). So a path that led to a place leads there still
(`placeUnder_later`, `throughPlace_later`), and a reference that was valid, or
resolved, still does (`valid_later`, `resolves_later`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs

variable {σ : StateSetting}

theorem spot_present {s : Store} {h : Held} {ty : σ.Ty} (there : ReferentThere σ s ty h) :
    ∀ x ∈ h.typedPlaces ty, (ownedAt s x.1).isSome = true := by
  obtain ⟨w, got, typed⟩ := there
  intro x mem
  cases h with
  | owned _ => cases mem
  | ref p ks =>
    obtain rfl := List.mem_singleton.mp mem
    change ownedAt s p = some w at got
    exact Option.isSome_iff_exists.mpr ⟨w, got⟩
  | range b es ks =>
    obtain ⟨_, _, el, elem, all⟩ := typed
    rw [Held.typedPlaces, elem] at mem
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨u, hu, _⟩ := all p hp
    exact Option.isSome_iff_exists.mpr ⟨u, hu⟩

/-! ## The state after acts that only read -/

/-- Whether an act gives no root a version and names what it makes itself. -/
def steady (act : Act σ) : Bool := act.quiet && naming act

/-- The state `T` under `w` has all that `S` has under `v`, at the same roots. -/
structure Later (S T : State σ) (v w : SValuation) : Prop where
  before : S.WellFormed = true
  after : T.WellFormed = true
  quiet : Quiet S T
  names : ∀ y, Known S y → T.canon y = S.canon y
  inputs : KeepsInputs S v w
  took : w.took = v.took
  place : w.place = v.place

/-- The state `T` under `w` has the values `S` has under `v` and their names, whatever
versions the roots have. -/
structure Carried (S T : State σ) (v w : SValuation) : Prop where
  before : S.WellFormed = true
  after : T.WellFormed = true
  adds : Adds S T
  known : T.known = S.known
  names : ∀ y, Known S y → T.canon y = S.canon y
  inputs : KeepsInputs S v w
  took : w.took = v.took
  place : w.place = v.place

theorem Later.carried {S T : State σ} {v w : SValuation} (h : Later S T v w) : Carried S T v w :=
  ⟨h.before, h.after, h.quiet.adds, h.quiet.known, h.names, h.inputs, h.took, h.place⟩

theorem Later.refl {S : State σ} (well : S.WellFormed = true) (v : SValuation) : Later S S v v :=
  ⟨well, well, .refl S, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- Steady acts leave a later state. -/
theorem later_of_acts (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (still : ∀ act ∈ acts, steady act = true) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      ∃ v, prior v ∧ CoversUnder σ st a v ∧ Later st (st.applyAll acts) v w := by
  induction acts generalizing st a prior with
  | nil =>
    cases taken
    exact fun w holds covers => ⟨w, holds, covers, .refl wf w⟩
  | cons act acts ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [act] taken
    change ActsTaken σ (st.perform act) acts a' b mid out at rest
    intro w holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have first := still act List.mem_cons_self
    unfold steady at first
    rw [Bool.and_eq_true] at first
    obtain ⟨quiet, next⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed.1 first.1
    have wf' := wellFormed_iff.2 next
    obtain ⟨u, admitted, covers', later⟩ := ih rest wf' formed.2 (fun act' mem => still act' (List.mem_cons_of_mem _ mem)) w holds
      covers
    obtain ⟨v, holds', before, keeps⟩ := fromAct_keeps (from_one head u admitted)
    obtain ⟨batch, _, one⟩ := prepare_one head v holds' before
    obtain ⟨_, took, place⟩ := act_keeps one
    have unplaced_ : ∀ r, placed act ≠ some r := by
      intro r
      have quiet := first.1
      revert quiet
      cases act <;> simp [Act.quiet, placed]
    refine ⟨v, holds', before, wf, later.after, quiet.trans later.quiet, fun y known => ?_, fun n mem => ?_, ?_, ?_⟩
    · have same := act_names laws wf formed.1 first.2 known
      have known' : Known (st.perform act) y := by
        rcases known with known | known
        · exact .inl (has_of_sub quiet.adds.nodes known)
        · exact .inr (by rw [same]; exact known)
      have canon : (st.perform act).canon y = st.canon y := by
        unfold State.canon
        rw [same]
      exact (later.names y known').trans canon
    · have mem' := quiet.adds.nodes n mem
      rw [keeps n mem, ← content_sub u wf wf' quiet.adds.nodes n mem, later.inputs n mem',
        content_sub w wf wf' quiet.adds.nodes n mem]
    · rw [later.took, covers'.1, took, before.1]
    · rw [later.place, covers'.2.1, before.2.1]
      exact funext fun r => place r (unplaced_ r)

namespace Carried

variable {S T : State σ} {v w : SValuation}

theorem content (h : Carried S T v w) {y : String} (known : S.has y = true) :
    contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := by
  obtain ⟨n, mem, rfl⟩ := node_of_has known
  rw [content_sub w h.before h.after h.adds.nodes n mem]
  exact (h.inputs n mem).symm

theorem value (h : Carried S T v w) {y : String} (known : S.has y = true) :
    contentValue (evalAll σ w T) y = contentValue (evalAll σ v S) y := by
  unfold contentValue
  rw [h.content known]

theorem index (h : Carried S T v w) {y : String} (known : S.has y = true) :
    contentIndex (evalAll σ w T) y = contentIndex (evalAll σ v S) y := by
  unfold contentIndex
  rw [h.value known]

theorem node (h : Carried S T v w) {y : String} (known : S.has y = true) : T.node? y = S.node? y :=
  node?_cases h.before h.after h.adds.nodes (.inl known)

theorem type (h : Carried S T v w) {y : String} (known : S.has y = true) : T.tyOf y = S.tyOf y :=
  tyOf_cases h.before h.after h.adds.nodes (.inl known)

theorem self (h : Carried S T v w) {y : String} (known : S.has y = true) : T.canon y = y :=
  canon_of_has h.after (has_of_sub h.adds.nodes known)

theorem version (h : Carried S T v w) {root ver : String} (at_ : S.rootVer root = some ver) : S.has ver = true :=
  has_of_isVer (wf_rootVer h.before _ (mem_of_lookup _ at_))

theorem capture (h : Carried S T v w) {root ref : String} (projection : S.projectionOf root = some ref) :
    S.has ref = true := by
  obtain ⟨d, formal, _, rfl⟩ := projection_formal projection
  exact has_of_isVal (wf_known h.before _ (known_of_formal formal)).2

end Carried

namespace Later

variable {S T : State σ} {v w : SValuation}

theorem content (h : Later S T v w) {y : String} (known : S.has y = true) :
    contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := h.carried.content known

theorem value (h : Later S T v w) {y : String} (known : S.has y = true) :
    contentValue (evalAll σ w T) y = contentValue (evalAll σ v S) y := h.carried.value known

theorem index (h : Later S T v w) {y : String} (known : S.has y = true) :
    contentIndex (evalAll σ w T) y = contentIndex (evalAll σ v S) y := h.carried.index known

theorem node (h : Later S T v w) {y : String} (known : S.has y = true) : T.node? y = S.node? y := h.carried.node known

theorem type (h : Later S T v w) {y : String} (known : S.has y = true) : T.tyOf y = S.tyOf y := h.carried.type known

theorem self (h : Later S T v w) {y : String} (known : S.has y = true) : T.canon y = y := h.carried.self known

theorem version (h : Later S T v w) {root ver : String} (at_ : S.rootVer root = some ver) : S.has ver = true :=
  h.carried.version at_

theorem capture (h : Later S T v w) {root ref : String} (projection : S.projectionOf root = some ref) :
    S.has ref = true := h.carried.capture projection

end Later

/-! ## The subscripts of a path that leads to a place -/

theorem canonical_alike {f g : String → String} : ∀ path : SPath, (∀ y ∈ path.subscripts, f y = g y) →
    path.canonical f = path.canonical g
  | [], _ => rfl
  | .field x :: rest, h => congrArg (SStep.field x :: ·) (canonical_alike rest h)
  | .payload u x :: rest, h => congrArg (SStep.payload u x :: ·) (canonical_alike rest h)
  | .index y :: rest, h => by
    show SStep.index (f y) :: SPath.canonical rest f = SStep.index (g y) :: SPath.canonical rest g
    rw [h y List.mem_cons_self, canonical_alike rest fun z inside => h z (List.mem_cons_of_mem _ inside)]

private theorem no_more {path : SPath} {b : Bool} (h : (path.isEmpty && b) = true) {y : String}
    (inside : y ∈ path.subscripts) : False := by
  rw [Bool.and_eq_true, List.isEmpty_iff] at h
  rw [h.1] at inside
  cases inside

/-- Each subscript of a path walked through a value has an index. -/
theorem walkPath_indexed {idx : String → Option Int} : ∀ (w : Owned) (ty : σ.Ty) (path : SPath) {r : Path × σ.Ty},
    walkPath σ idx w ty path = some r → ∀ y ∈ path.subscripts, (idx y).isSome = true
  | _, _, [], _, _, _, inside => by cases inside
  | w, ty, .field f :: rest, _, h, y, inside => by
    have inside : y ∈ SPath.subscripts rest := inside
    rw [walkPath] at h
    split at h
    · split at h
      · obtain ⟨_, walk, _⟩ := Option.map_eq_some_iff.1 h
        exact walkPath_indexed _ _ rest walk y inside
      · split at h
        · next bare => exact (no_more bare inside).elim
        · cases h
    · cases h
  | w, ty, .payload u f :: rest, _, h, y, inside => by
    have inside : y ∈ SPath.subscripts rest := inside
    rw [walkPath] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨_, walk, _⟩ := Option.map_eq_some_iff.1 h
          exact walkPath_indexed _ _ rest walk y inside
        · split at h
          · next bare => exact (no_more bare inside).elim
          · cases h
      · cases h
    · cases h
  | w, ty, .index x :: rest, _, h, y, inside => by
    have inside : y ∈ x :: SPath.subscripts rest := inside
    rw [walkPath] at h
    split at h
    · next index =>
      rcases List.mem_cons.1 inside with rfl | inside
      · rw [index]
        rfl
      · split at h
        · dsimp only at h
          split at h
          · obtain ⟨_, walk, _⟩ := Option.map_eq_some_iff.1 h
            exact walkPath_indexed _ _ rest walk y inside
          · split at h
            · next bare => exact (no_more bare inside).elim
            · cases h
        · cases h
    · cases h

private theorem empty_none {path : SPath} (h : path.isEmpty = true) {y : String} (inside : y ∈ path.subscripts) :
    False := no_more (b := true) (by rw [h]; rfl) inside

theorem selectedPlace_indexed {s : Store} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath} {q : Place}
    (place : selectedPlace σ s idx ty h path = some q) : ∀ y ∈ path.subscripts, (idx y).isSome = true := by
  intro y inside
  have under : ∀ {p : Place} {el : σ.Ty} {tail : SPath}, (if tail.isEmpty then some p else
      (ownedAt s p).bind fun w => (walkPath σ idx w el tail).bind fun r => some (⟨p.root, p.path ++ r.1⟩ : Place)) =
        some q → ∀ y ∈ tail.subscripts, (idx y).isSome = true := by
    intro p el tail h y inside
    split at h
    · next bare => exact (empty_none bare inside).elim
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, walk, _⟩ := Option.bind_eq_some_iff.1 h
      exact walkPath_indexed _ _ tail walk y inside
  cases h with
  | owned _ => simp [selectedPlace] at place
  | ref p ks =>
    have place : (if path.isEmpty then some p else (ownedAt s p).bind fun w => (walkPath σ idx w ty path).bind fun r =>
        some (⟨p.root, p.path ++ r.1⟩ : Place)) = some q := by
      unfold selectedPlace at place
      exact place
    exact under place y inside
  | range b es ks =>
    cases path with
    | nil => cases inside
    | cons step rest =>
      cases step with
      | field _ => simp [selectedPlace] at place
      | payload _ _ => simp [selectedPlace] at place
      | index x =>
        have inside : y ∈ x :: SPath.subscripts rest := inside
        unfold selectedPlace at place
        obtain ⟨z, index, place⟩ := Option.bind_eq_some_iff.1 place
        rcases List.mem_cons.1 inside with rfl | inside
        · rw [index]
          rfl
        · obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
          obtain ⟨el, _, place⟩ := Option.bind_eq_some_iff.1 place
          split at place
          · exact under place y inside
          · cases place

theorem address_indexed {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent cap : Option Held}
    {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {r : Place × Path}
    (address : src.address σ idx base parent cap ty version path = some r) :
    ∀ y ∈ path.subscripts, (idx y).isSome = true := by
  intro y inside
  unfold RangeSource.address at address
  split at address
  · unfold RangeSource.placeAddress at address
    obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
    split at address
    · next bare => exact (empty_none bare inside).elim
    · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨_, walk, _⟩ := Option.bind_eq_some_iff.1 address
      exact walkPath_indexed _ _ path walk y inside
  · unfold RangeSource.elementAddress at address
    split at address
    · next x rest =>
      have inside : y ∈ x :: SPath.subscripts rest := inside
      obtain ⟨z, index, address⟩ := Option.bind_eq_some_iff.1 address
      rcases List.mem_cons.1 inside with rfl | inside
      · rw [index]
        rfl
      · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
        obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
        split at address
        · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
          obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
          obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
          split at address
          · next bare => exact (empty_none bare inside).elim
          · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
            obtain ⟨_, walk, _⟩ := Option.bind_eq_some_iff.1 address
            exact walkPath_indexed _ _ rest walk y inside
        · cases address
    · cases address

private theorem known_index {st : State σ} {v : SValuation} {y : String}
    (index : (contentIndex (evalAll σ v st) (st.canon y)).isSome = true) : Known st y ∧ st.has (st.canon y) = true := by
  unfold contentIndex contentValue at index
  cases content : contentIn (evalAll σ v st) (st.canon y) with
  | none => rw [content] at index; cases index
  | some h =>
    obtain ⟨n, mem, name⟩ := node_of_content content
    exact ⟨known_of_content content, by rw [← name]; exact has_of_mem mem⟩

/-- The subscripts of a path a state resolves are names of the state. -/
theorem known_subscripts {st : State σ} {v : SValuation} {path : SPath}
    (indexed : ∀ y ∈ SPath.subscripts (path.canonical st.canon), (contentIndex (evalAll σ v st) y).isSome = true) :
    (∀ y ∈ path.subscripts, Known st y) ∧ ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true := by
  rw [subscripts_canonical] at indexed ⊢
  refine ⟨fun y inside => (known_index (indexed _ (List.mem_map_of_mem inside))).1, fun y inside => ?_⟩
  obtain ⟨z, written, rfl⟩ := List.mem_map.1 inside
  exact (known_index (indexed _ (List.mem_map_of_mem written))).2

theorem intIn_index (memo : List (String × Option Held)) (y : String) : intIn memo y = contentIndex memo y := by
  unfold intIn contentIndex contentValue
  cases contentIn memo y with
  | none => rfl
  | some h =>
    cases h with
    | owned u => cases u <;> rfl
    | _ => rfl

theorem placeUnder_indexed {st : State σ} {v : SValuation} {root : String} {path : SPath} {q : Place}
    (place : placeUnder σ st v root path = some q) :
    ∀ y ∈ SPath.subscripts (path.canonical st.canon), (contentIndex (evalAll σ v st) y).isSome = true := by
  intro y inside
  rw [placeUnder_eq] at place
  split at place
  · split at place
    · obtain ⟨⟨_, _⟩, address, _⟩ := Option.map_eq_some_iff.1 place
      exact address_indexed (rangeAddress_spec address).1 y inside
    · split at place
      · next bare => exact (empty_none bare inside).elim
      · split at place
        · obtain ⟨_, walk, _⟩ := Option.bind_eq_some_iff.1 place
          rw [← intIn_index]
          exact walkPath_indexed _ _ _ walk y inside
        · cases place
  · cases place

/-! ## The place in the later state -/

section Later

variable {S T : State σ} {v w : SValuation}

/-- The root of a conserved projection. -/
theorem Carried.projectionOf (h : Carried S T v w) (r : String) : T.projectionOf r = S.projectionOf r := by
  unfold State.projectionOf
  rw [Iterations.formal?_known h.after, Iterations.formal?_known h.before, h.known]

/-- The entry check uses the index of the selected slot. Its suffix is
checked against the entry held by the same root version. -/
theorem entryPart_congr {idx idx' : String → Option Int} (src : RangeSource)
    (base : Option Place) (parent capture : Option Held) (ty : Option σ.Ty) (path : SPath)
    (same : ∀ y ∈ path.subscripts, idx y = idx' y) :
    src.entryPart σ idx base parent capture ty path = src.entryPart σ idx' base parent capture ty path := by
  funext value q
  cases path with
  | nil =>
    cases capture with
    | none => rfl
    | some g => cases g <;> rfl
  | cons step rest =>
    cases capture with
    | none => rfl
    | some g =>
      cases g with
      | owned | ref => rfl
      | range =>
        cases step with
        | index x =>
          have eq := same x (show x ∈ x :: SPath.subscripts rest from List.mem_cons_self)
          unfold RangeSource.entryPart
          cases ty.bind σ.referent with
          | none => rfl
          | some view => dsimp only; rw [eq]
        | _ => rfl

private theorem Carried.version_value (h : Carried S T v w) {root : String}
    (versionEq : T.rootVer root = S.rootVer root) :
    (T.rootVer root).bind (contentValue (evalAll σ w T)) =
      (S.rootVer root).bind (contentValue (evalAll σ v S)) := by
  rw [versionEq]
  cases at_ : S.rootVer root with
  | none => rfl
  | some ver => exact h.value (h.version at_)

theorem rangeAddress_carried (h : Carried S T v w) {src : RangeSource} {path : SPath}
    (versionEq : T.rootVer src.root = S.rootVer src.root)
    (projection : src.projection = S.projectionOf src.root) (ref : S.has src.ref = true)
    (path_ : ∀ y ∈ path.subscripts, S.has y = true) : rangeAddress σ T w src path = rangeAddress σ S v src path := by
  have version := h.version_value versionEq
  have parent : src.projection.bind (contentIn (evalAll σ w T)) = src.projection.bind (contentIn (evalAll σ v S)) := by
    rw [projection]
    cases here : S.projectionOf src.root with
    | none => rfl
    | some c => exact h.content (h.capture here)
  unfold rangeAddress
  dsimp only
  rw [version, parent, h.content ref, h.type ref, h.place,
    address_congr src _ _ _ _ _ path fun y inside => h.index (path_ y inside)]
  have eq := entryPart_congr (σ := σ) (idx := contentIndex (evalAll σ w T))
    (idx' := contentIndex (evalAll σ v S)) src (v.place src.root)
    (src.projection.bind (contentIn (evalAll σ v S))) (contentIn (evalAll σ v S) src.ref)
    (S.tyOf src.ref) path fun y inside => h.index (path_ y inside)
  simp only [eq]

theorem rangeAddress_later (h : Later S T v w) {src : RangeSource} {path : SPath}
    (projection : src.projection = S.projectionOf src.root) (ref : S.has src.ref = true)
    (path_ : ∀ y ∈ path.subscripts, S.has y = true) : rangeAddress σ T w src path = rangeAddress σ S v src path :=
  rangeAddress_carried h.carried (h.quiet.rootVer src.root) projection ref path_

theorem placeAtPath_carried (h : Carried S T v w) {root : String} {path : SPath}
    (versionEq : T.rootVer root = S.rootVer root)
    (path_ : ∀ y ∈ path.subscripts, S.has y = true) : placeAtPath σ T w root path = placeAtPath σ S v root path := by
  unfold placeAtPath
  rw [h.place, versionEq]
  split
  · next p ver _ at_ =>
    have has_ := h.version at_
    rw [h.projectionOf]
    split
    · next ref projection =>
      have same : T.rangeSource root ref = S.rangeSource root ref := by
        unfold State.rangeSource
        rw [h.projectionOf, h.self (h.capture projection), canon_of_has h.before (h.capture projection)]
      rw [same, rangeAddress_carried h (src := S.rangeSource root ref) versionEq rfl (by
        show S.has (S.canon ref) = true
        rw [canon_of_has h.before (h.capture projection)]
        exact h.capture projection) path_]
    · split
      · rfl
      · dsimp only
        rw [h.content has_, h.type has_]
        split
        · have walks : ∀ u t, walkPath σ (intIn (evalAll σ w T)) u t path =
              walkPath σ (intIn (evalAll σ v S)) u t path := fun u t => walkPath_congr u t path fun y inside => by
            rw [intIn_index, intIn_index]
            exact h.index (path_ y inside)
          rw [walks]
        · rfl
  · rfl

theorem placeAtPath_later (h : Later S T v w) {root : String} {path : SPath}
    (path_ : ∀ y ∈ path.subscripts, S.has y = true) : placeAtPath σ T w root path = placeAtPath σ S v root path :=
  placeAtPath_carried h.carried (h.quiet.rootVer root) path_

theorem canonical_later (h : Later S T v w) {path : SPath} (known : ∀ y ∈ path.subscripts, Known S y) :
    path.canonical T.canon = path.canonical S.canon :=
  canonical_alike path fun y inside => h.names y (known y inside)

/-- A place a root's path leads to is where it leads later. -/
theorem placeUnder_later (h : Later S T v w) {root : String} {path : SPath} {q : Place}
    (place : placeUnder σ S v root path = some q) : placeUnder σ T w root path = some q := by
  obtain ⟨known, has_⟩ := known_subscripts (placeUnder_indexed place)
  unfold placeUnder at place ⊢
  rw [canonical_later h known, placeAtPath_later h has_]
  exact place

private theorem nodes_length_le (well : S.WellFormed = true) (adds : Adds S T) : S.nodes.length ≤ T.nodes.length := by
  have long := ClauseReads.length_le_of_nodup (l := S.nodes.map (·.name)) (m := T.nodes.map (·.name))
    (noRepeat_iff.1 (wellFormed_iff.1 well).nodup) fun y listed => by
      obtain ⟨n, mem, name⟩ := List.mem_map.1 listed
      exact List.mem_map.2 ⟨n, adds.nodes n mem, name⟩
  simpa only [List.length_map] using long

/-- The target list depends on the old nodes and the canonical name.
No valuation, placement or trace equality is required. -/
theorem targets_of_adds (before : S.WellFormed = true) (after : T.WellFormed = true)
    (adds : Adds S T) {ref : String} (has_ : S.has (S.canon ref) = true)
    (same : T.canon ref = S.canon ref) :
    T.targetsOf T.nodes.length ref = S.targetsOf S.nodes.length ref :=
  targets_grow before (fun _ hy => node?_cases before after adds.nodes (.inl hy))
    (fun _ hy => canon_of_has after (has_of_sub adds.nodes hy))
    (nodes_length_le before adds) has_ same

/-- A reference has the same paths later. -/
theorem targets_carried (h : Carried S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true) :
    T.targetsOf T.nodes.length ref = S.targetsOf S.nodes.length ref := by
  exact targets_of_adds h.before h.after h.adds has_ (h.names ref known)

theorem targets_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true) :
    T.targetsOf T.nodes.length ref = S.targetsOf S.nodes.length ref := targets_carried h.carried known has_

/-- A parent capture is read by the reference's node or a node it follows.
Restrict the search to that suffix to see that the parent is strictly older. -/
private theorem parent_older (well : S.WellFormed = true) {pre older : List (SNode σ)} {node : SNode σ}
    (nodes : S.nodes = pre ++ node :: older) {t : RefTarget} (mem : t ∈ S.targetsOf S.nodes.length node.name)
    {p : String} (parent : t.capture.parent? = some p) : ∃ m ∈ older, m.name = p := by
  let U := { S with nodes := node :: older }
  have sub : ∀ n ∈ U.nodes, n ∈ S.nodes := fun n hn => by
    rw [nodes]
    exact List.mem_append_right _ hn
  have unique := noRepeat_iff.1 (wf_parts well).1
  rw [nodes, List.map_append, List.nodup_append] at unique
  have dis : noRepeat (U.nodes.map (·.name)) = true := noRepeat_iff.2 unique.2.1
  have reads := (wf_parts well).2.1
  rw [nodes] at reads
  have order : readsOlder U.nodes = true := readsOlder_suffix pre reads
  have same : ∀ y, U.has y = true → S.node? y = U.node? y := by
    intro y has_
    obtain ⟨m, hm, rfl⟩ := node_of_has has_
    rw [node?_of_mem dis hm, node?_of_mem (wf_parts well).1 (sub m hm)]
  have self : ∀ y, U.has y = true → U.canon y = y ∧ S.canon y = y := by
    intro y has_
    obtain ⟨m, hm, rfl⟩ := node_of_has has_
    exact ⟨wf_canon well m (sub m hm), wf_canon well m (sub m hm)⟩
  have fuel : older.length < S.nodes.length := by rw [nodes]; simp; omega
  have eq := targets_same (holds := fun _ => true) same self dis order (older.length + 1)
    [] node older rfl (Nat.lt_succ_self _) S.nodes.length S.nodes.length fuel fuel
  unfold State.targetsOf at mem
  rw [← eq] at mem
  obtain ⟨k, hk, inputs⟩ := targets_node _ _ _ mem
  have operand : p ∈ t.capture.operands :=
    List.mem_append_right _ (Option.mem_toList.2 parent)
  have read := inputs p (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ operand)))
  rcases List.mem_cons.1 (show k ∈ node :: older from hk) with rfl | old
  · exact (readsOlder_cons order).1 p read
  · exact readsOlder_mem older (readsOlder_cons order).2 k old p read

private theorem fold_targets {α : Type} {f g : α → RefTarget → α} {ts : List RefTarget} (x : α)
    (same : ∀ a t, t ∈ ts → f a t = g a t) : ts.foldl f x = ts.foldl g x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, same x t List.mem_cons_self]
    exact ih _ fun a u hu => same a u (List.mem_cons_of_mem _ hu)

/-- Both searches have enough fuel for every older parent. They agree on
the memo table as well as on the locations returned for this reference. -/
private theorem locations_carried (h : Carried S T v w) (keep : RefTarget → Bool) (saved : RefTarget → HeaderLoc → Option HeaderLoc)
    (n m : Nat) (pre : List (SNode σ)) (node : SNode σ) (older : List (SNode σ))
    (nodes : S.nodes = pre ++ node :: older) (hn : older.length < n) (hm : older.length < m)
    (seen : List (String × List HeaderLoc)) :
    T.locationsIn keep saved n node.name seen = S.locationsIn keep saved m node.name seen := by
  induction n generalizing m pre node older seen with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have has_ : S.has node.name = true := has_of_mem (by rw [nodes]; exact List.mem_append_right _ List.mem_cons_self)
      unfold State.locationsIn
      rw [targets_carried h (ref := node.name) (.inl has_) (by rw [canon_of_has h.before has_]; exact has_)]
      cases cached : seen.lookup node.name with
      | some => rfl
      | none =>
        refine congrArg (fun z : List HeaderLoc × List (String × List HeaderLoc) =>
          let (ls, cache) := z
          let ls := ls.eraseDups
          (ls, (node.name, ls) :: cache)) (fold_targets _ ?_)
        rintro ⟨ls, cache⟩ t mem
        have recurse : ∀ p, t.capture.parent? = some p →
            T.locationsIn keep saved n p cache = S.locationsIn keep saved m p cache := by
          intro p parent
          obtain ⟨k, hk, rfl⟩ := parent_older h.before nodes (List.mem_filter.1 mem).1 parent
          obtain ⟨before, after, split_⟩ := List.append_of_mem hk
          have short : after.length < older.length := by rw [split_, List.length_append, List.length_cons]; omega
          exact ih m (pre ++ node :: before) k after (by simp [nodes, split_]) (by omega) (by omega) cache
        dsimp only
        rw [h.type has_]
        cases cap : t.capture with
        | element p path =>
          have eq := recurse p (by rw [cap]; rfl)
          simp only [eq]
        | interval mode lo hi par =>
          cases par with
          | none => rfl
          | some p =>
            have eq := recurse p (by rw [cap]; rfl)
            simp only [Capture.parent?, eq]
        | entries p set =>
          have eq := recurse p (by rw [cap]; rfl)
          simp only [Capture.parent?, eq]
        | _ => rfl

/-- A reference is within its locations still where its target's root has its version. -/
theorem heldWithin_carried (h : Carried S T v w) {x : String} (has_ : S.has x = true) (t : RefTarget)
    (root : T.rootVer t.root = S.rootVer t.root) :
    heldWithin σ T w t x = heldWithin σ S v t x := by
  have locs : T.locationsOf t x = S.locationsOf t x := by
    obtain ⟨node, mem, rfl⟩ := node_of_has has_
    obtain ⟨pre, older, nodes⟩ := List.append_of_mem mem
    have long := nodes_length_le h.before h.adds
    have short : older.length < S.nodes.length := by rw [nodes]; simp; omega
    unfold State.locationsOf
    exact congrArg Prod.fst (locations_carried h (State.onTargetPath t) (fun _ l => some l) (T.nodes.length + 1)
      (S.nodes.length + 1) pre node older nodes (by omega) (by omega) [])
  have parent : (S.projectionOf t.root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf t.root).bind (contentIn (evalAll σ v S)) := by
    cases here : S.projectionOf t.root with
    | none => rfl
    | some c => exact h.content (h.capture here)
  unfold heldWithin State.writeSource State.rangeSource
  dsimp only
  rw [h.self has_, canon_of_has h.before has_, locs, h.projectionOf, root]
  cases ver : S.rootVer t.root with
  | none => rfl
  | some k =>
    simp only [Option.any_some, h.place, parent, h.content has_, h.type has_,
      h.type (h.version ver), h.value (h.version ver)]

theorem heldWithin_later (h : Later S T v w) {x : String} (has_ : S.has x = true) (t : RefTarget) :
    heldWithin σ T w t x = heldWithin σ S v t x := heldWithin_carried h.carried has_ t (h.quiet.rootVer _)

theorem selected_carried (h : Carried S T v w) {t : RefTarget} (ok : TargetOk S t) :
    t.selected w (evalAll σ w T) = t.selected v (evalAll σ v S) := by
  have conditions : w.holds t.cond = v.holds t.cond := holds_of_took t.cond fun c _ => by rw [h.took]
  have choice : choiceHolds (evalAll σ w T) t.choice = choiceHolds (evalAll σ v S) t.choice := by
    cases chosen : t.choice with
    | none => rfl
    | some c =>
      have has_ : S.has c = true := ok.operands c (List.mem_append_right _ (by
        rw [chosen]
        exact List.mem_singleton.2 rfl))
      show (contentIn (evalAll σ w T) c).isSome = (contentIn (evalAll σ v S) c).isSome
      rw [h.content has_]
  unfold RefTarget.selected
  rw [conditions, choice]

/-- The paths a reference selects are the same later. -/
theorem filter_carried (h : Carried S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) =
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
  rw [targets_carried h known has_]
  exact List.filter_congr fun t inside =>
    selected_carried h (targetsOf_ok (wellFormed_iff.1 h.before) S.nodes.length ref t inside)

theorem selected_later (h : Later S T v w) {t : RefTarget} (ok : TargetOk S t) :
    t.selected w (evalAll σ w T) = t.selected v (evalAll σ v S) := selected_carried h.carried ok

theorem filter_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) =
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := filter_carried h.carried known has_

/-- A path below a reference leads later to the place it led to. -/
theorem throughPlace_carried (h : Carried S T v w) {s : Store} {ref : String} {t : RefTarget} {path : SPath} {q : Place}
    (versionEq : T.rootVer t.root = S.rootVer t.root)
    (ok : TargetOk S t) (place : throughPlace σ S v s ref t path = some q) :
    throughPlace σ T w s ref t path = some q := by
  unfold throughPlace at place ⊢
  dsimp only at place ⊢
  obtain ⟨_, chosen, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨held, content, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨ty, type, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨p, leads, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨knownPath, hasPath⟩ := known_subscripts (selectedPlace_indexed leads)
  have known := known_of_content content
  have has_ : S.has (S.canon ref) = true := by
    obtain ⟨n, mem, name⟩ := node_of_content content
    rw [← name]
    exact has_of_mem mem
  have targetPath : ∀ below : SPath, (∀ y ∈ below.subscripts, S.has y = true) →
      ∀ y ∈ SPath.subscripts (below ++ path.canonical S.canon), S.has y = true := by
    intro below each y inside
    rw [subscripts_append] at inside
    rcases List.mem_append.1 inside with inside | inside
    · exact each y inside
    · exact hasPath y inside
  refine Option.bind_eq_some_iff.2 ⟨(), ?_, ?_⟩
  · rw [selected_carried h ok]
    exact chosen
  rw [h.names ref known]
  refine Option.bind_eq_some_iff.2 ⟨held, by rw [h.content has_]; exact content, ?_⟩
  refine Option.bind_eq_some_iff.2 ⟨ty, by rw [h.type has_]; exact type, ?_⟩
  rw [canonical_alike path fun y hy => h.names y (knownPath y hy)]
  refine Option.bind_eq_some_iff.2 ⟨p, ?_, ?_⟩
  · rw [selectedPlace_congr fun y inside => h.index (hasPath y inside)]
    exact leads
  · rw [placeAtPath_carried h versionEq (targetPath t.path ok.path)]
    have source : S.has (t.capture.source (S.canon ref)) = true := by
      cases capture : t.capture with
      | element parent below =>
        exact ok.operands parent (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_right _ List.mem_cons_self)))
      | _ => exact has_
    have below : ∀ y ∈ t.capture.below.subscripts, S.has y = true := by
      intro y inside
      cases capture : t.capture with
      | element parent below =>
        rw [capture] at inside
        exact ok.operands y (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_left _ inside)))
      | _ => rw [capture] at inside; cases inside
    have same : T.rangeSource t.root (t.capture.source (S.canon ref)) =
        S.rangeSource t.root (t.capture.source (S.canon ref)) := by
      unfold State.rangeSource
      rw [h.projectionOf, h.self source, canon_of_has h.before source]
    rw [same, rangeAddress_carried h (src := S.rangeSource t.root (t.capture.source (S.canon ref))) versionEq rfl (by
      show S.has (S.canon (t.capture.source (S.canon ref))) = true
      rw [canon_of_has h.before source]
      exact source) (targetPath _ below), heldWithin_carried h source t versionEq, h.version_value versionEq]
    exact place

theorem throughPlace_later (h : Later S T v w) {s : Store} {ref : String} {t : RefTarget} {path : SPath} {q : Place}
    (ok : TargetOk S t) (place : throughPlace σ S v s ref t path = some q) :
    throughPlace σ T w s ref t path = some q :=
  throughPlace_carried h.carried (h.quiet.rootVer t.root) ok place

/-! ## A reference in the later state -/

theorem targets_canon {st : State σ} (n : Nat) {x : String} (h : st.canon (st.canon x) = st.canon x) :
    st.targetsOf n (st.canon x) = st.targetsOf n x := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold State.targetsOf State.targetsVia
    rw [h]

/-- The same roots hold the reference. -/
theorem holders_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true) :
    T.holdersOf ref = S.holdersOf ref := by
  unfold State.holdersOf
  dsimp only
  rw [h.quiet.roots, h.names ref known, h.node has_]
  refine List.filter_congr fun r inside => ?_
  obtain ⟨root, ver⟩ := r
  dsimp only
  rw [h.node (has_of_isVer (wf_rootVer h.before _ inside))]

/-- A binding that holds the reference still does. -/
theorem held_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    (a : ArrivalAt σ) : heldReferenceValid T a w ref = heldReferenceValid S a v ref := by
  unfold heldReferenceValid validReferenceSource
  dsimp only
  rw [h.names ref known, h.content has_, holders_later h known has_]

/-- No binding holds a temporary later: the acts give no root a version, and a
snapshot they add holds a value that is no reference. -/
theorem temporary_later (h : Later S T v w) {x : String} (has_ : S.has x = true)
    (temporary : S.temporaryReference x = true) : T.temporaryReference x = true := by
  unfold State.temporaryReference at temporary ⊢
  rw [Bool.and_eq_true] at temporary ⊢
  refine ⟨by rw [h.node has_]; exact temporary.1, List.all_eq_true.2 fun n inside => ?_⟩
  cases kind : n.kind with
  | val _ => rfl
  | ver k =>
    rcases h.quiet.versions n inside k kind with old | ⟨y, same, m, mem, named, plain⟩
    · have one := List.all_eq_true.1 temporary.2 n old
      rw [kind] at one
      exact one
    · subst same
      have ne : y ≠ x := by
        intro eq
        have at_ := node?_of_mem (wf_parts h.after).1 mem
        rw [named, eq, h.node has_] at at_
        have shape := temporary.1
        rw [at_] at shape
        obtain ⟨name, form, ty⟩ := m
        cases form with
        | ver _ => exact Bool.false_ne_true shape
        | val sv =>
          cases sv <;> first
            | exact plain _ rfl
            | exact Bool.false_ne_true shape
      show (y != x) = true
      exact bne_iff_ne.2 ne

/-- A valid reference is valid later. -/
theorem valid_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    {a : ArrivalAt σ} (valid : referenceValid S a v ref = true) : referenceValid T a w ref = true := by
  unfold referenceValid at valid ⊢
  rw [held_later h known has_, h.names ref known, h.content has_]
  rcases Bool.or_eq_true_iff.1 valid with one | one
  · rw [one]
    rfl
  · rw [Bool.and_eq_true] at one
    rw [temporary_later h has_ one.1, one.2]
    exact Bool.or_true _

/-- A reference resolves later in the store it resolves in. -/
theorem source_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    {s : Store} {held : Held} {ty : σ.Ty} (selected : SelectedSource σ S v s ref held ty) :
    SelectedSource σ T w s ref held ty := by
  have before : ∀ n, S.targetsOf n (S.canon ref) = S.targetsOf n ref := fun n =>
    targets_canon n (canon_of_has h.before has_)
  have after : ∀ n, T.targetsOf n (S.canon ref) = T.targetsOf n ref := fun n => by
    rw [← h.names ref known]
    exact targets_canon n (by rw [h.names ref known]; exact h.self has_)
  have moved : SelectedSource σ T w s (S.canon ref) held ty := by
    refine ClauseReads.selected_move h.before h.before h.after (fun _ inside => inside) h.quiet.adds.nodes rfl
      h.quiet.known h.inputs h.took h.place has_ (fun t _ k ty' at_ type => ⟨k, ?_, ?_⟩) (u := v) ?_
    · rw [h.quiet.rootVer]
      exact at_
    · rw [h.type (h.version at_)]
      exact type
    · unfold SelectedSource at selected ⊢
      rw [before]
      exact selected
  unfold SelectedSource at moved ⊢
  rw [after] at moved
  exact moved

theorem inputs_later (h : Later S T v w) {c : Cond} (kept : InputsKept S c) : InputsKept T c := by
  unfold InputsKept at kept ⊢
  rw [h.quiet.adds.joins]
  exact kept

/-- A read through the reference finds its target later. -/
theorem kept_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    (kept : TargetKept σ S v ref) : TargetKept σ T w ref := by
  intro t one
  rw [filter_later h known has_] at one
  exact inputs_later h (kept t one)

/-- A read adds no binding or version from which a temporary can be taken. -/
theorem rootSpots_later (h : Later S T v w) (a : ArrivalAt σ) (target : RefTarget) :
    rootSpots σ T w a target = rootSpots σ S v a target := by
  have type : (T.rootVer target.root).bind T.tyOf = (S.rootVer target.root).bind S.tyOf := by
    rw [h.quiet.rootVer]
    cases at_ : S.rootVer target.root with
    | none => rfl
    | some ver => exact h.type (h.version at_)
  unfold rootSpots versionSpots
  dsimp only
  rw [h.quiet.formal?, type, h.quiet.roots]
  apply congrArg (List.append _)
  refine flatMap_same _ ?_
  rintro ⟨r, ver⟩ mem
  have has_ : S.has ver = true := has_of_isVer (wf_rootVer h.before (r, ver) mem)
  have canon : S.has (S.canon ver) = true := by rw [canon_of_has h.before has_]; exact has_
  dsimp only
  rw [h.content has_, h.type has_, filter_later h (.inl has_) canon,
    DescribeProof.HeldReferences.known_in h.before h.after h.quiet.adds.nodes has_]

/-- What a reference no binding holds asks of the store (`TemporaryResolves`) it asks
later. -/
theorem resolves_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    {a : ArrivalAt σ} (resolves : TemporaryResolves σ S v a ref) : TemporaryResolves σ T w a ref := by
  intro unheld held t ty content type refers
  rw [holders_later h known has_] at unheld
  rw [h.names ref known, h.content has_] at content
  rw [h.names ref known, h.type has_] at type
  obtain ⟨tg, one, at_, inputs, paths⟩ := resolves unheld held t ty content type refers
  obtain ⟨tg', one', at'⟩ := source_later h known has_ (s := a.store) (held := held) (ty := ty) ⟨tg, one, at_⟩
  rw [filter_later h known has_, one] at one'
  cases one'
  refine ⟨tg, by rw [filter_later h known has_, one], at', inputs_later h inputs, ?_⟩
  rw [rootSpots_later h]
  exact paths

/-- So does what a reference to a length asks (`TemporarySelects`). -/
theorem selects_later (h : Later S T v w) {ref : String} (known : Known S ref) (has_ : S.has (S.canon ref) = true)
    {s : Store} (resolves : TemporarySelects σ S v s ref) : TemporarySelects σ T w s ref := by
  intro unheld held t ty content type refers
  rw [holders_later h known has_] at unheld
  rw [h.names ref known, h.content has_] at content
  rw [h.names ref known, h.type has_] at type
  obtain ⟨selected, kept⟩ := resolves unheld held t ty content type refers
  exact ⟨source_later h known has_ selected, kept_later h known has_ kept⟩

/-- A place its acts name in a state is what they name later. -/
theorem is_later (h : Later S T v w) {q : PlaceAt} {a : ArrivalAt σ} {p : Place} (is_ : q.Is S a v p) :
    q.Is T a w p := by
  refine ⟨fun root at_ => ⟨placeUnder_later h (is_.1 root at_).1, (is_.1 root at_).2⟩, fun ref through => ?_⟩
  obtain ⟨⟨t, one, place⟩, valid, resolves⟩ := is_.2 ref through
  have inside : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) := by
    rw [one]
    exact List.mem_singleton_self t
  have ok := targetsOf_ok (wellFormed_iff.1 h.before) _ _ t (List.mem_filter.1 inside).1
  have held : ∃ x, contentIn (evalAll σ v S) (S.canon ref) = some x := by
    unfold throughPlace at place
    obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
    obtain ⟨x, content, _⟩ := Option.bind_eq_some_iff.1 place
    exact ⟨x, content⟩
  obtain ⟨x, content⟩ := held
  have has_ : S.has (S.canon ref) = true := by
    obtain ⟨n, mem, name⟩ := node_of_content content
    rw [← name]
    exact has_of_mem mem
  have known := known_of_content content
  exact ⟨⟨t, by rw [filter_later h known has_]; exact one, throughPlace_later h ok place⟩,
    valid_later h known has_ valid, resolves_later h known has_ resolves⟩

end Later

end FormsProof

end Kernel
