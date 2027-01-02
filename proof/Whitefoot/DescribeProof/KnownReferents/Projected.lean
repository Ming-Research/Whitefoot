module

public import Whitefoot.DescribeProof.KnownReferents.Declared
public import Whitefoot.DescribeProof.KnownReferents.RunActs

/-!
# The bindings that refer to a fixed place (part L8, #2272)

The source search finds one place for some bindings, below no unknown subscript. `SpotOf`
gives the root and the path of such a place strictly below the root, where the way to it
forms no run, by a range or a descriptor; `PartOf` says that there is one, and `RunOf` that
the way forms a run. `SourceOf` has what the statement
that introduces such a binding then borrows (`selected_source`): a place whose steps are
known, through a binding the source finds a place for in the same way. A binding of a part
borrows a place that ends in no range, no selection of map entries and no descriptor
(`SourceOf.plain`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm source_of no_run no_entries empty_below)
open StateProof

variable {cells : Tree → Option SelectorCells} {f : SourceFn} {q pos : SPos} {r : String} {p s : Tree}

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}

/-! ## The place the source finds -/

/-- The path the source gives a binding once the owners of the descriptors on the way
correct it. -/
def ownedPath (cells : Tree → Option SelectorCells) (f : SourceFn) (n : Nat) (r : String) (path : SPath) : SPath :=
  ((bindingOwner cells f n r path).map fun o => o.1.val).getD path

/-- The descriptor a binding is of, where it is of no payload. -/
def formedDescriptor (cells : Tree → Option SelectorCells) (p : Tree) (payload : SPath) : Option DescriptorBorrow :=
  if payload.isEmpty = true then descriptorBorrow? cells p else none

/-- The binding `r` refers to the place `path`, which is not empty, below the root `R`, and
to no run. -/
def SpotOf (cells : Tree → Option SelectorCells) (f : SourceFn) (r R : String) (path : SPath) : Prop :=
  ∃ q rp, selectedReferent cells f q r = some rp ∧ rp.run = false ∧ rp.path ≠ [] ∧
    rp.path.contains (.index "*") = false ∧ rp.root = R ∧ rp.path = path

/-- The binding `r` refers to a fixed place strictly below a root, and to no run. -/
def PartOf (cells : Tree → Option SelectorCells) (f : SourceFn) (r : String) : Prop :=
  ∃ R path, SpotOf cells f r R path

/-- The binding `r` refers to a fixed place that a run is formed on the way to. -/
def RunOf (cells : Tree → Option SelectorCells) (f : SourceFn) (r : String) : Prop :=
  ∃ q rp, selectedReferent cells f q r = some rp ∧ rp.run = true ∧ rp.path.contains (.index "*") = false

theorem selected_parts {rp : ReferentPlace} (h : selectedReferent cells f pos r = some rp) :
    ∃ old, referentPlaceAt f pos r = some old ∧
      rp.path = ownedPath cells f ((fnPositions f).length + 1) r old.path ∧
      rp.run = (old.run || (bindingOwner cells f ((fnPositions f).length + 1) r old.path).isSome) ∧
      rp.root = old.root ∧ (rp.run = false → rp = old) := by
  obtain ⟨old, hit, eq⟩ := Option.map_eq_some_iff.1 h
  refine ⟨old, hit, ?_⟩
  unfold ownedPath
  cases owner : bindingOwner cells f ((fnPositions f).length + 1) r old.path with
  | none =>
    rw [owner] at eq
    cases eq
    exact ⟨rfl, (Bool.or_false _).symm, rfl, fun _ => rfl⟩
  | some o =>
    rw [owner] at eq
    cases eq
    exact ⟨rfl, (Bool.or_true _).symm, rfl, fun bad => by cases bad⟩

theorem selected_make {old : ReferentPlace} (hit : referentPlaceAt f pos r = some old) :
    ∃ rp, selectedReferent cells f pos r = some rp ∧
      rp.path = ownedPath cells f ((fnPositions f).length + 1) r old.path ∧
      rp.run = (old.run || (bindingOwner cells f ((fnPositions f).length + 1) r old.path).isSome) ∧
      rp.root = old.root := by
  cases made : selectedReferent cells f pos r with
  | none =>
    unfold selectedReferent at made
    rw [hit] at made
    cases made
  | some rp =>
    obtain ⟨old', hit', path, run, root, _⟩ := selected_parts made
    cases hit.symm.trans hit'
    exact ⟨rp, rfl, path, run, root⟩

/-- A binding of the whole of a root is corrected by no owner, and where the source finds no
run and no path it finds the whole of one. -/
theorem selected_whole {rp : ReferentPlace} (h : selectedReferent cells f pos r = some rp) (off : rp.run = false)
    (whole : rp.path = []) : referentAt f pos r = some rp.root := by
  obtain ⟨old, hit, _, _, _, same⟩ := selected_parts h
  obtain rfl := same off
  simp [referentAt, hit, whole, off]

theorem part_place (h : PartOf cells f r) : ∃ q p, referentPlaceAt f q r = some p ∧ p.path ≠ [] := by
  obtain ⟨_, _, q, rp, sel, off, below, _⟩ := h
  obtain ⟨old, hit, _, _, _, same⟩ := selected_parts sel
  obtain rfl := same off
  exact ⟨q, _, hit, below⟩

/-- What the acts read of a binding, where it is no run, no subscript is unknown and the
acts know no root of it. -/
theorem selected_spot {rp : ReferentPlace} (h : selectedReferent cells f pos r = some rp) (off : rp.run = false)
    (known : rp.path.contains (.index "*") = false) (nowhere : referentAt f pos r = none) :
    SpotOf cells f r rp.root rp.path := by
  refine ⟨pos, rp, h, off, fun whole => ?_, known, rfl, rfl⟩
  cases nowhere.symm.trans (selected_whole h off whole)

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r →
    ∀ a ∈ l, ∃ b ∈ r, g a = some b
  | [], _, _, _, mem => by cases mem
  | x :: l, r, h, a, mem => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hl, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, hb, eq⟩ := mapM_mem hl a mem
      exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩

theorem wild_selected {below : List Tree} {path : SPath}
    (h : wildPath (below.partition fun s => hasNode s.kids "range_tail").2 = some path) :
    wildPath below = some path := by
  rw [List.partition_eq_filter_filter] at h
  unfold wildPath at h ⊢
  dsimp only at h
  rw [List.filter_filter] at h
  simpa using h

theorem wild_known {below : List Tree} {path : SPath} (sel : wildPath below = some path)
    (named : SStep.index "*" ∉ path) : KnownSteps below := by
  intro s mem off _
  unfold wildPath at sel
  obtain ⟨step, inside, eq⟩ := mapM_mem sel s (List.mem_filter.2 ⟨mem, by rw [off]; rfl⟩)
  exact ⟨step, eq, fun bad => named (bad ▸ inside)⟩

theorem ranges_some {below : List Tree}
    (h : (!(below.partition fun s => hasNode s.kids "range_tail").1.isEmpty) = true) :
    ∃ s ∈ below, hasNode s.kids "range_tail" = true := by
  rw [List.partition_eq_filter_filter] at h
  cases eq : below.filter fun s => hasNode s.kids "range_tail" with
  | nil =>
    dsimp only at h
    rw [eq] at h
    cases h
  | cons a l =>
    obtain ⟨mem, yes⟩ := List.mem_filter.1 (show a ∈ below.filter fun s => hasNode s.kids "range_tail" by
      rw [eq]; exact List.mem_cons_self)
    exact ⟨a, mem, yes⟩

theorem ranges_none {below : List Tree}
    (h : (!(below.partition fun s => hasNode s.kids "range_tail").1.isEmpty) = false) :
    ∀ s ∈ below, hasNode s.kids "range_tail" = false := by
  intro s mem
  cases yes : hasNode s.kids "range_tail" with
  | false => rfl
  | true =>
    rw [List.partition_eq_filter_filter] at h
    dsimp only at h
    have bad : s ∈ below.filter fun s => hasNode s.kids "range_tail" := List.mem_filter.2 ⟨mem, yes⟩
    cases eq : below.filter fun s => hasNode s.kids "range_tail" with
    | nil =>
      rw [eq] at bad
      cases bad
    | cons _ _ =>
      rw [eq] at h
      cases h

/-! ## The owners on the way -/

/-- The corrected path at one binding, by whether an earlier binding or its own descriptor
corrects it: nothing above the binding's own steps is lost, and without a descriptor
nothing at all. -/
theorem owner_combine {path : SPath} {k : Nat} {prior : Option ({p : SPath // p ⊆ path.take k} × Bool)}
    {d : Option DescriptorBorrow} {elements : Bool} {tail : {t : SPath // t ⊆ path.drop k}}
    {o : Option ({p : SPath // p ⊆ path} × Bool)}
    {sub : ((prior.map Prod.fst).getD ⟨path.take k, fun _ h => h⟩).val ++ tail.val ⊆ path}
    (is : ((guard ((prior.isSome || d.isSome) = true) : Option Unit) >>= fun _ =>
      some ((⟨((prior.map Prod.fst).getD ⟨path.take k, fun _ h => h⟩).val ++ tail.val, sub⟩ :
        {p : SPath // p ⊆ path}), elements)) = o)
    (last : d = none → tail.val = path.drop k) :
    o.isSome = (prior.isSome || d.isSome) ∧
      (∀ x ∈ (prior.map fun o => o.1.val).getD (path.take k), x ∈ (o.map fun o => o.1.val).getD path) ∧
      (d = none → (o.map fun o => o.1.val).getD path = (prior.map fun o => o.1.val).getD (path.take k) ++ path.drop k) := by
  subst is
  cases prior with
  | none =>
    cases d with
    | none => exact ⟨rfl, fun x mem => List.mem_of_mem_take mem, fun _ => (List.take_append_drop k path).symm⟩
    | some e => exact ⟨rfl, fun x mem => List.mem_append_left _ mem, fun h => by cases h⟩
  | some v =>
    obtain ⟨v, e⟩ := v
    exact ⟨rfl, fun x mem => List.mem_append_left _ mem, fun h => congrArg (v.val ++ ·) (last h)⟩

/-- What an earlier binding corrects, in the path `front` above the steps of this one. -/
def priorOwner (cells : Tree → Option SelectorCells) (f : SourceFn) (n : Nat) (steps : List Tree) (b : String)
    (front : SPath) : Option ({p : SPath // p ⊆ front} × Bool) :=
  if (steps.head?.any isReferentStep) = true then bindingOwner cells f n b front else none

theorem owner_parts {n : Nat} {front sfx payload : SPath} {y : Tok} {b : String} {steps : List Tree}
    (source : referenceSource f (fnPositions f) r = some (pos, p, payload))
    (kids : p.kids = .node "pbase" [.leaf y] :: steps) (hb : (scopeAt f pos).lookup y.text = some b)
    (suffix : wildPath (if steps.head?.any isReferentStep then steps.drop 1 else steps) = some sfx) :
    (bindingOwner cells f (n + 1) r (front ++ sfx ++ payload)).isSome =
        ((priorOwner cells f n steps b front).isSome || (formedDescriptor cells p payload).isSome) ∧
      (∀ x ∈ ((priorOwner cells f n steps b front).map fun o => o.1.val).getD front,
        x ∈ ownedPath cells f (n + 1) r (front ++ sfx ++ payload)) ∧
      (formedDescriptor cells p payload = none → ownedPath cells f (n + 1) r (front ++ sfx ++ payload) =
        ((priorOwner cells f n steps b front).map fun o => o.1.val).getD front ++ sfx ++ payload) := by
  have len : (front ++ sfx ++ payload).length - (sfx.length + payload.length) = front.length := by
    simp only [List.length_append]
    omega
  have tk : (front ++ sfx ++ payload).take ((front ++ sfx ++ payload).length - (sfx.length + payload.length)) = front := by
    rw [len, List.append_assoc]
    simp
  have dk : (front ++ sfx ++ payload).drop ((front ++ sfx ++ payload).length - (sfx.length + payload.length)) =
      sfx ++ payload := by
    rw [len, List.append_assoc]
    simp
  generalize front ++ sfx ++ payload = path at tk dk
  unfold ownedPath formedDescriptor priorOwner
  generalize owner : bindingOwner cells f (n + 1) r path = o
  rw [bindingOwner, source] at owner
  simp only [Option.bind_eq_bind, Option.bind_some] at owner
  split at owner
  · next y' steps' hk =>
    cases kids.symm.trans hk
    rw [suffix] at owner
    simp only [Option.bind_some, hb] at owner
    obtain ⟨c1, c2, c3⟩ := owner_combine owner (by
      intro none_
      first
        | (rw [none_]; done)
        | (rw [none_]; rfl)
        | simp [none_])
    by_cases thr : (steps.head?.any isReferentStep) = true
    · simp only [thr, ite_true] at c1 c2 c3 ⊢
      rw [tk] at c1 c2
      rw [tk, dk] at c3
      exact ⟨c1, c2, fun h => (c3 h).trans (List.append_assoc _ _ _).symm⟩
    · simp only [thr, Bool.false_eq_true, ite_false] at c1 c2 c3 ⊢
      rw [tk] at c2
      rw [tk, dk] at c3
      exact ⟨c1, c2, fun h => (c3 h).trans (List.append_assoc _ _ _).symm⟩
  · next no => exact absurd kids (no _ _)

/-- A place that ends in its binding or in what that refers to is no descriptor. -/
theorem leaf_no_descriptor {l : Tree} {t : Tok} (last : p.kids.getLast? = some l) (one : l.kids = [.leaf t]) :
    descriptorBorrow? cells p = none := by
  simp [descriptorBorrow?, last, one]

section Found

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

/-- A longer search corrects no further a path the source has found. -/
theorem owner_more : ∀ (n : Nat) (q : SPos) (r : String) (rp : ReferentPlace) (path : SPath),
    referentWithin f (fnPositions f) n q r = some rp →
      bindingOwner cells f (n + 1) r path = bindingOwner cells f n r path
  | 0, _, _, _, _, h => by
    unfold referentWithin at h
    cases h
  | n + 1, q, r, rp, path, h => by
    rw [referentWithin] at h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    split at h
    · next root static =>
      have none_ := static_no_source reads hf (mem_of_lookup _ static)
      rw [bindingOwner, bindingOwner, none_]
      rfl
    · obtain ⟨⟨at_, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next y steps hk =>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        have key : ∀ z : SPath, (if (steps.head?.any isReferentStep) = true then
              ((scopeAt f at_).lookup y.text).bind fun base => bindingOwner cells f (n + 1) base z else none) =
            if (steps.head?.any isReferentStep) = true then
              ((scopeAt f at_).lookup y.text).bind fun base => bindingOwner cells f n base z else none := by
          intro z
          by_cases thr : (steps.head?.any isReferentStep) = true
          · rw [ite_eq_left thr, ite_eq_left thr, hb, Option.bind_some, Option.bind_some]
            cases steps with
            | nil => cases thr
            | cons a rest =>
              dsimp only at h
              rw [ite_eq_left (show isReferentStep a = true from thr)] at h
              obtain ⟨_, start, _⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨above, earlier, _⟩ := Option.map_eq_some_iff.1 start
              exact owner_more n _ _ _ z earlier
          · rw [ite_eq_right thr, ite_eq_right thr]
        rw [bindingOwner, bindingOwner, source]
        simp only [Option.bind_eq_bind, Option.bind_some, hk, key]
      · cases h

/-- No owner corrects the path of a binding of the whole of a root. -/
theorem points_owner : ∀ (n : Nat) (q : SPos) (r : String) (rp : ReferentPlace),
    referentWithin f (fnPositions f) n q r = some rp → rp.path = [] → rp.run = false →
      bindingOwner cells f n r [] = none
  | 0, _, _, _, h, _, _ => by
    unfold referentWithin at h
    cases h
  | n + 1, q, r, rp, h, path, run => by
    rw [referentWithin] at h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    split at h
    · next root static =>
      rw [bindingOwner, static_no_source reads hf (mem_of_lookup _ static)]
      rfl
    · obtain ⟨⟨at_, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next y steps hk =>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        -- No binding before this one corrects the empty path, and the place is no descriptor.
        have close : ∀ {steps : List Tree} {l : Tree} {t : Tok}, p.kids = .node "pbase" [.leaf y] :: steps → payload = [] →
            p.kids.getLast? = some l → l.kids = [.leaf t] →
            wildPath (if steps.head?.any isReferentStep then steps.drop 1 else steps) = some [] →
            priorOwner cells f n steps b [] = none → bindingOwner cells f (n + 1) r [] = none := by
          intro steps l t kids none_ last one sel prior
          subst none_
          have off := (owner_parts (cells := cells) (n := n) (front := []) (sfx := []) source kids hb sel).1
          have desc : formedDescriptor cells p [] = none := leaf_no_descriptor last one
          rw [prior, desc] at off
          cases owner : bindingOwner cells f (n + 1) r [] with
          | none => rfl
          | some _ =>
            have off : (bindingOwner cells f (n + 1) r []).isSome = false := off
            rw [owner] at off
            cases off
        cases steps with
        | nil =>
          obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          have no := (empty_below (above := { root := b }) (below := []) wild path run).2.1
          exact close hk no (l := .node "pbase" [.leaf y]) (t := y) (by rw [hk]; rfl) rfl rfl rfl
        | cons a rest =>
          dsimp only at h
          split at h
          · next ref =>
            obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, earlier, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            obtain ⟨last, no, bare, whole⟩ := empty_below (above := above) (below := rest) wild path run
            subst last
            obtain ⟨t, one⟩ : ∃ t, a.kids = [.leaf t] := by
              have ref := ref
              unfold isReferentStep at ref
              split at ref
              · next t one => exact ⟨t, one⟩
              · cases ref
            have thr : ([a].head?.any isReferentStep) = true := ref
            refine close hk no (l := a) (by rw [hk]; rfl) one (by rw [ite_eq_left thr]; rfl) ?_
            unfold priorOwner
            rw [ite_eq_left thr]
            exact points_owner n _ _ above earlier bare whole
          · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            cases start
            obtain ⟨_, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            cases (empty_below (above := { root := b }) (below := a :: rest) wild path run).1
      · cases h

theorem selected_unique {q : SPos} {a b : ReferentPlace} (h : selectedReferent cells f pos r = some a)
    (h' : selectedReferent cells f q r = some b) : a = b := by
  obtain ⟨old, hit, eq⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨old', hit', eq'⟩ := Option.map_eq_some_iff.1 h'
  cases fixed_unique reads hf hit hit'
  exact eq.symm.trans eq'

/-- No binding refers both to the whole of a root and to a part of one. -/
theorem part_apart (h : PartOf cells f r) (R : String) : ¬ Points f r R := by
  rintro ⟨q, point⟩
  obtain ⟨_, p, found, below⟩ := part_place h
  unfold referentAt at point
  obtain ⟨p', other, point⟩ := Option.bind_eq_some_iff.1 point
  cases fixed_unique reads hf found other
  split at point
  · next whole => exact below (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 whole).1)
  · cases point

/-- Nor is a binding of a run one of a part, or of the whole of a root. -/
theorem RunOf.no_part (h : RunOf cells f r) : ¬ PartOf cells f r := by
  rintro ⟨_, _, _, _, sel', off, _⟩
  obtain ⟨_, _, sel, on, _⟩ := h
  cases selected_unique reads hf sel sel'
  rw [off] at on
  cases on

theorem RunOf.no_points (h : RunOf cells f r) (R : String) : ¬ Points f r R := by
  rintro ⟨q, point⟩
  obtain ⟨_, _, sel, on, _⟩ := h
  obtain ⟨old, hit, _, run, _⟩ := selected_parts sel
  unfold referentAt at point
  obtain ⟨p', other, point⟩ := Option.bind_eq_some_iff.1 point
  cases fixed_unique reads hf hit other
  split at point
  · next whole =>
    obtain ⟨whole, off⟩ := Bool.and_eq_true_iff.1 whole
    have off : old.run = false := by simpa using off
    have path := List.isEmpty_iff.1 whole
    have none_ : bindingOwner cells f ((fnPositions f).length + 1) r old.path = none := by
      rw [path]
      exact points_owner reads hf _ _ _ _ hit path off
    rw [off, none_] at run
    rw [run] at on
    cases on
  · cases point

end Found

/-! ## The statement that introduces a binding -/

/-- What introduces a binding `r` the source finds the place `rp` for: the statement `s` at
`q` borrows the place `p`, or a payload of it, whose steps below the binding `b` are
known. Where the first of them is the referent of `b`, the source finds a place for that
too. Where no run is formed on the way, the place is the one the steps lead to from `b`, or
from the place of its referent. A run is formed on the way exactly where the statement borrows a descriptor, one of
the steps is a range, or one is formed on the way to the referent of `b`. -/
structure SourceOf (cells : Tree → Option SelectorCells) (f : SourceFn) (r : String) (rp : ReferentPlace) (q : SPos)
    (s p : Tree) (payload : SPath) (y : Tok) (b : String) (steps : List Tree) : Prop where
  stmt : stmtAt f.body q = some s
  from_ : FromLet s.stmt q r p ∧ payload = [] ∨ FromArm s.stmt q r p payload
  kids : p.kids = .node "pbase" [.leaf y] :: steps
  scope : (scopeAt f q).lookup y.text = some b
  known : formedDescriptor cells p payload = none → KnownSteps steps
  base : ∀ a rest, steps = a :: rest → isReferentStep a = true → ∃ rb, selectedReferent cells f q b = some rb ∧
    rb.path.contains (.index "*") = false ∧ (rp.run = false → rb.run = false)
  on : rp.run = true → (formedDescriptor cells p payload).isSome = true ∨
    (∃ s ∈ steps, hasNode s.kids "range_tail" = true) ∨ ∃ a rest rb, steps = a :: rest ∧ isReferentStep a = true ∧
      selectedReferent cells f q b = some rb ∧ rb.run = true
  off : rp.run = false → formedDescriptor cells p payload = none ∧ ∀ s ∈ steps, hasNode s.kids "range_tail" = false
  spot : rp.run = false → ∃ sfx, wildPath (if steps.head?.any isReferentStep then steps.drop 1 else steps) = some sfx ∧
    ((steps.head?.any isReferentStep) = false → rp.root = b ∧ rp.path = sfx ++ payload) ∧
    ∀ rb, (steps.head?.any isReferentStep) = true → selectedReferent cells f q b = some rb →
      rp.root = rb.root ∧ rp.path = rb.path ++ (sfx ++ payload)

theorem selected_source (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {q0 : SPos} {rp : ReferentPlace}
    (h : selectedReferent cells f q0 r = some rp) (known : rp.path.contains (.index "*") = false)
    (part : rp.path ≠ [] ∨ rp.run = true) : ∃ q s p payload y b steps, SourceOf cells f r rp q s p payload y b steps := by
  obtain ⟨old, hit, path_, run_, root_, _⟩ := selected_parts h
  have named : SStep.index "*" ∉ rp.path := by simpa using known
  unfold referentPlaceAt at hit
  rw [referentWithin] at hit
  obtain ⟨_, hit⟩ := RootTypes.guarded hit
  split at hit
  · next root static =>
    cases hit
    have none_ : bindingOwner cells f ((fnPositions f).length + 1) r [] = none := by
      rw [bindingOwner, static_no_source reads hf (mem_of_lookup _ static)]
      rfl
    have path_ : rp.path = ownedPath cells f ((fnPositions f).length + 1) r [] := path_
    have run_ : rp.run = (false || (bindingOwner cells f ((fnPositions f).length + 1) r []).isSome) := run_
    unfold ownedPath at path_
    rw [none_] at path_ run_
    rcases part with below | run
    · exact absurd path_ below
    · rw [run_] at run
      cases run
  obtain ⟨⟨q, p, payload⟩, source, hit⟩ := Option.bind_eq_some_iff.1 hit
  obtain ⟨_, s, hs, from_⟩ := source_of source
  dsimp only at hit
  split at hit
  rotate_left
  · cases hit
  next y steps hk =>
  obtain ⟨b, hb, hit⟩ := Option.bind_eq_some_iff.1 hit
  -- What the search finds above the steps of this statement, and the path of those steps.
  have built : ∃ (front : ReferentPlace) (below : List Tree) (sfx : SPath),
      below = (if steps.head?.any isReferentStep then steps.drop 1 else steps) ∧ wildPath below = some sfx ∧
      old.path = front.path ++ sfx ++ payload ∧
      old.run = (front.run || !(below.partition fun s => hasNode s.kids "range_tail").1.isEmpty) ∧
      old.root = front.root ∧
      ((steps.head?.any isReferentStep) = true →
        referentWithin f (fnPositions f) (fnPositions f).length q b = some front) ∧
      ((steps.head?.any isReferentStep) = false → front = { root := b }) := by
    cases steps with
    | nil =>
      obtain ⟨_, start, hit⟩ := Option.bind_eq_some_iff.1 hit
      cases start
      obtain ⟨path, sel, hit⟩ := Option.bind_eq_some_iff.1 hit
      cases hit
      exact ⟨{ root := b }, [], path, rfl, wild_selected sel, rfl, rfl, rfl, fun bad => (by cases bad), fun _ => rfl⟩
    | cons a rest =>
      dsimp only at hit
      split at hit
      · next ref =>
        obtain ⟨_, start, hit⟩ := Option.bind_eq_some_iff.1 hit
        obtain ⟨above, earlier, e⟩ := Option.map_eq_some_iff.1 start
        cases e
        obtain ⟨path, sel, hit⟩ := Option.bind_eq_some_iff.1 hit
        cases hit
        have thr : ((a :: rest).head?.any isReferentStep) = true := ref
        exact ⟨above, rest, path, by rw [ite_eq_left thr]; rfl, wild_selected sel, rfl, rfl, rfl, fun _ => earlier,
          fun bad => by rw [thr] at bad; cases bad⟩
      · next no =>
        obtain ⟨_, start, hit⟩ := Option.bind_eq_some_iff.1 hit
        cases start
        obtain ⟨path, sel, hit⟩ := Option.bind_eq_some_iff.1 hit
        cases hit
        have thr : ¬ ((a :: rest).head?.any isReferentStep) = true := no
        exact ⟨{ root := b }, a :: rest, path, by rw [ite_eq_right thr], wild_selected sel, rfl, rfl, rfl,
          fun yes => absurd yes thr, fun _ => rfl⟩
  obtain ⟨front, below, sfx, isBelow, sel, oldPath, oldRun, oldRoot, earlier, plain⟩ := built
  have parts := owner_parts (cells := cells) (n := (fnPositions f).length) (front := front.path) source hk hb
    (isBelow ▸ sel)
  rw [← oldPath, ← path_] at parts
  obtain ⟨some_, inside, ends⟩ := parts
  rw [oldRun, some_] at run_
  have belongs : ∀ x ∈ below, x ∈ steps := by
    intro x mem
    rw [isBelow] at mem
    split at mem
    · exact List.mem_of_mem_drop mem
    · exact mem
  -- What the source finds of the binding the steps start through.
  have through : ∀ a rest, steps = a :: rest → isReferentStep a = true →
      ∃ rb, selectedReferent cells f q b = some rb ∧
        rb.path = ((priorOwner cells f (fnPositions f).length steps b front.path).map fun o => o.1.val).getD front.path ∧
        rb.run = (front.run || (priorOwner cells f (fnPositions f).length steps b front.path).isSome) ∧
        rb.root = front.root := by
    intro a rest eq ref
    have thr : (steps.head?.any isReferentStep) = true := by
      rw [eq]
      exact ref
    have found := earlier thr
    obtain ⟨rb, chosen, path, run, root⟩ := selected_make (cells := cells) (within_full (Nat.le_succ _) found)
    have more := owner_more (cells := cells) reads hf _ _ _ _ front.path found
    unfold ownedPath at path
    rw [more] at path run
    unfold priorOwner
    rw [ite_eq_left thr]
    exact ⟨rb, chosen, path, run, root⟩
  have bare : rp.run = false → formedDescriptor cells p payload = none := by
    intro off
    rw [run_] at off
    have desc := (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 off).2).2
    cases d : formedDescriptor cells p payload with
    | none => rfl
    | some _ =>
      rw [d] at desc
      cases desc
  refine ⟨q, s, p, payload, y, b, steps, hs, from_, hk, hb, fun none_ => ?_, fun a rest eq ref => ?_, fun on => ?_,
    fun off => ?_, fun off => ?_⟩
  · have rest := wild_known sel fun mem => named (by rw [ends none_]; simp [mem])
    intro x mem range referent
    refine rest x ?_ range referent
    rw [isBelow]
    split
    · next thr =>
      cases steps with
      | nil => cases mem
      | cons a tail =>
        rcases List.mem_cons.1 mem with rfl | mem
        · rw [show isReferentStep x = true from thr] at referent
          cases referent
        · exact mem
    · exact mem
  · obtain ⟨rb, chosen, path, run, _⟩ := through a rest eq ref
    refine ⟨rb, chosen, ?_, fun off => ?_⟩
    · have out : SStep.index "*" ∉ rb.path := fun mem => named (inside _ (path ▸ mem))
      simpa using out
    · rw [run_] at off
      simp only [Bool.or_eq_false_iff] at off
      rw [run, off.1.1, off.2.1]
      rfl
  · rw [run_] at on
    have viaBase : front.run = true ∨ (priorOwner cells f (fnPositions f).length steps b front.path).isSome = true →
        ∃ a rest rb, steps = a :: rest ∧ isReferentStep a = true ∧ selectedReferent cells f q b = some rb ∧
          rb.run = true := by
      intro some_
      cases thr : (steps.head?.any isReferentStep) with
      | false =>
        exfalso
        rcases some_ with run | prior
        · rw [plain thr] at run
          cases run
        · unfold priorOwner at prior
          rw [ite_eq_right (by rw [thr]; exact Bool.false_ne_true)] at prior
          cases prior
      | true =>
        cases eq : steps with
        | nil =>
          rw [eq] at thr
          cases thr
        | cons a rest =>
          rw [eq] at thr
          obtain ⟨rb, chosen, _, run, _⟩ := through a rest eq thr
          refine ⟨a, rest, rb, rfl, thr, chosen, ?_⟩
          rw [run]
          exact Bool.or_eq_true_iff.2 some_
    rcases Bool.or_eq_true_iff.1 on with on | on <;> rcases Bool.or_eq_true_iff.1 on with on | on
    · exact .inr (.inr (viaBase (.inl on)))
    · obtain ⟨x, mem, yes⟩ := ranges_some on
      exact .inr (.inl ⟨x, belongs x mem, yes⟩)
    · exact .inr (.inr (viaBase (.inr on)))
    · exact .inl on
  · refine ⟨bare off, fun x mem => ?_⟩
    rw [run_] at off
    have range := ranges_none (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 off).1).2
    cases referent : isReferentStep x with
      | true =>
        unfold isReferentStep at referent
        split at referent
        · next t one =>
          rw [one]
          rfl
        · cases referent
      | false =>
        refine range x ?_
        rw [isBelow]
        split
        · next thr =>
          cases steps with
          | nil => cases mem
          | cons a tail =>
            rcases List.mem_cons.1 mem with rfl | mem
            · rw [show isReferentStep x = true from thr] at referent
              cases referent
            · exact mem
        · exact mem
  · refine ⟨sfx, isBelow ▸ sel, fun direct => ?_, fun rb thr chosen => ?_⟩
    · have start := plain direct
      have prior : priorOwner cells f (fnPositions f).length steps b front.path = none := by
        unfold priorOwner
        exact ite_eq_right (by rw [direct]; exact Bool.false_ne_true)
      have empty : front.path = [] := congrArg ReferentPlace.path start
      have done := congrArg (fun above : SPath => above ++ sfx ++ payload) empty
      refine ⟨(root_.trans oldRoot).trans (congrArg ReferentPlace.root start), ?_⟩
      rw [ends (bare off), prior]
      exact done
    · cases eq : steps with
      | nil =>
        rw [eq] at thr
        cases thr
      | cons a rest =>
        rw [eq] at thr
        obtain ⟨_, chosen', path, _, root⟩ := through a rest eq thr
        cases chosen.symm.trans chosen'
        exact ⟨(root_.trans oldRoot).trans root.symm, by rw [ends (bare off), ← path, List.append_assoc]⟩

/-- The place `p` ends in no range, no selection by a key set and no descriptor. -/
structure PlainPlace (cells : Tree → Option SelectorCells) (p : Tree) : Prop where
  run : runBorrow? p = none
  entries : ∀ key, entriesBorrow? key p = none
  descriptor : descriptorBorrow? cells p = none

section Source

variable {rp : ReferentPlace} {q : SPos} {payload : SPath} {y : Tok} {b : String} {steps : List Tree}

/-- The place a binding of a part borrows, outside a payload, is a plain one. -/
theorem SourceOf.plain (S : SourceOf cells f r rp q s p payload y b steps) (run : rp.run = false)
    (whole : payload = []) : PlainPlace cells p := by
  obtain ⟨none_, range⟩ := S.off run
  have known := S.known none_
  have final : ∀ l, p.kids.getLast? = some l → l = .node "pbase" [.leaf y] ∨ l ∈ steps := by
    intro l last
    have mem := List.mem_of_getLast? last
    rw [S.kids] at mem
    exact List.mem_cons.1 mem
  refine ⟨?_, fun key => ?_, ?_⟩
  · cases h : runBorrow? p with
    | none => rfl
    | some _ =>
      obtain ⟨last, step, _⟩ := run_borrow_parts h
      rcases final _ last with eq | mem
      · obtain ⟨_, _, _, kids, _⟩ := step
        rw [eq] at kids
        cases kids
      · cases step.ranged.symm.trans (range _ mem)
  · cases h : entriesBorrow? key p with
    | none => rfl
    | some _ =>
      obtain ⟨⟨_, _, _⟩, placed, _⟩ := Option.bind_eq_some_iff.1 h
      unfold placedLast? at placed
      split at placed
      · next l last =>
        split at placed
        · next o ks c hk =>
          rcases final l last with rfl | mem
          · cases hk
          · obtain ⟨step, wild, no⟩ := known l mem (range l mem) (by unfold isReferentStep; rw [hk])
            simp only [wildStep, hk] at wild
            split at wild
            · cases wild
              exact absurd rfl no
            · cases wild
        · cases placed
      · cases placed
  · subst whole
    exact none_

end Source

end Kernel.DescribeProof.KnownReferents
