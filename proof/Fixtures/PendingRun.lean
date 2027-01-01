import Fixtures.FiniteRun
import Fixtures.PendingTerm
import Whitefoot.CallProof.SourceNaming
import Whitefoot.PremiseFormsProof
import Whitefoot.PremiseWalk

/-! # The execution of the pending case

The loop's iteration for index 0 launches `put` beside the assignment. The call
enters, and the assignment then runs to its member's end while `put` has made no
access through its parameter. The facts here are of the machine: the premises of
the call proofs are read from them. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites

attribute [local instance] CallProof.SourceNaming.naming

def env : Env := taking.unordered

/-- The strand that takes each step. Step 12 enters `put`, and steps 13 to 15
are the assignment's. -/
def who (k : Nat) : StrandId :=
  ([[], [0], [0], [1], [1], [], [], [], [], [], [2], [2], [2, 0], [2, 1], [2, 1], [2, 1]] : List StrandId).getD k []

def ms : Nat → Machine SourcePt := FiniteRun.run termCode env who

/-! ## What each activation is passed -/

def acts (m : Machine SourcePt) : List ActId := m.strands.flatMap fun y => y.frames.map (·.act)
def head (m : Machine SourcePt) (s : StrandId) : Option (Frame SourcePt) := (m.strand? s).bind (·.frames.head?)

/-- The steps that begin an activation, each with the activation whose row
begins it. -/
def news : List (Nat × ActId × ActId) :=
  [(0, ([], 0), ([0], 0)), (0, ([], 0), ([1], 0)), (6, ([], 0), ([], 1)), (9, ([], 1), ([2], 0)), (9, ([], 1), ([3], 0)),
    (11, ([2], 0), ([2, 0], 0)), (11, ([2], 0), ([2, 1], 0)), (12, ([2, 0], 0), ([2, 0], 1))]

/-- The activation that keeps what a frame's function was passed. -/
def savedOf (a : ActId) : ActId :=
  ([(([0], 0), ([], 0)), (([1], 0), ([], 0)), (([2], 0), ([], 1)), (([3], 0), ([], 1)), (([2, 0], 0), ([], 1)),
    (([2, 1], 0), ([], 1))] : List (ActId × ActId)).lookup a |>.getD a

def arrayAt (x : String) : Place := Place.binding ([], 0) x
/-- The element of `a` that `put` is passed. -/
def slotAt : Place := ⟨.binding ([], 0) "a@[0]", [3, 0]⟩

/-- What the parameters of each function in use were passed. -/
def keptOf (a : ActId) : List (Root × Held) :=
  if a = ([], 1) then [(.binding a "$inb", .ref (arrayAt "b@[1]")), (.binding a "$ina", .ref (arrayAt "a@[0]"))]
  else if a = ([2, 0], 1) then [(.binding a "$ins", .ref slotAt)] else []

/-- What a member's rows read each outer name from, by its activation. -/
def seenOf (a : ActId) : List (String × ActId) :=
  let root : ActId := ([], 0)
  let work : ActId := ([], 1)
  let outer := [("#upper@[0]", work), ("#lower@[0]", work), ("b", work), ("a", work), ("$ina", work), ("$inb", work)]
  let inner := [("i@[0, 0]", ([2], 0)), ("#upper@[0]", work), ("#lower@[0]", work), ("b", ([2], 0)), ("a", ([2], 0)),
    ("i@[0, 0]", ([2], 0)), ("$ina", work), ("$inb", work)]
  if a = ([0], 0) then [("a@[0]", root), ("b@[1]", root)]
  else if a = ([1], 0) then [("b@[1]", root), ("a@[0]", root), ("a@[0]", root)]
  else if a = ([2], 0) || a = ([3], 0) then outer else if a = ([2, 0], 0) || a = ([2, 1], 0) then inner else []

/-- Whether the store holds for the parameters of `a` what `keptOf` says. -/
def keptIn (s : Store) (a : ActId) : Bool :=
  (s.roots.all fun e => match e.1 with
    | .binding b x => b != a || !isEntryName x || (keptOf a).contains e
    | _ => true) && (keptOf a).all fun e => s.root? e.1 == some e.2

/-- What holds of a frame of machine `t` of the execution. -/
def frameOk (t : Nat) (m : Machine SourcePt) (h : Frame SourcePt) : Bool :=
  h.point.callAct?.isNone && h.savedAct == savedOf h.act && heldWellFormed (h.view m.store) h.act &&
    keptIn m.store h.savedAct && keptIn m.store h.act &&
    match h.point.inside with
    | none => true
    | some w => w.base == savedOf h.act && w.seen == seenOf h.act &&
      news.any fun e => decide (e.1 < t) && e.2.2 == h.act && decide (e.1 = 0 ∨ e.1 = 9 ∨ e.1 = 11)

def goodAt (t : Nat) (m : Machine SourcePt) : Bool :=
  (m.strands.all fun y => y.frames.all (frameOk t m)) && !m.store.holdsReference (.binding ([], 0) "a@[0]") &&
    !m.store.holdsReference (.binding ([], 0) "b@[1]")

/-- Whether step `k` begins what `news` says, and no other strand's step
begins it. -/
def beginsOk (k : Nat) (m m' : Machine SourcePt) : Bool :=
  let new := (acts m').filter fun a => !(acts m).contains a
  (new.all fun a => (head m (who k)).any fun g => news.contains (k, g.act, a)) &&
    m.strands.all fun y => y.id == who k || new.isEmpty ||
      match stepBy termCode env m y.id with
      | none => true
      | some x => !new.all (acts x).contains

theorem start_good : goodAt 0 (Machine.start termCode) = true := by decide +kernel

theorem taken : FiniteRun.along termCode env who (fun k m m' => goodAt (k + 1) m' && beginsOk k m m') 16 0
    (Machine.start termCode) = true := by
  decide +kernel

theorem run_to : RunTo termCode env ms 16 := FiniteRun.run_to taken

theorem good : ∀ {t : Nat}, t ≤ 16 → goodAt t (ms t) = true
  | 0, _ => start_good
  | t + 1, le =>
    (Bool.and_eq_true_iff.mp (FiniteRun.along_spec (k := 0) taken t (Nat.zero_le _) (by omega)).2).1

theorem reached {t : Nat} (le : t ≤ 16) : Reaches termCode env (Machine.start termCode) (ms t) :=
  FiniteRun.reached run_to le

/-- What the table says of a frame. -/
structure FrameFacts (t : Nat) (h : Frame SourcePt) : Prop where
  uncalled : h.point.callAct? = none
  saved : h.savedAct = savedOf h.act
  formed : heldWellFormed (h.view (ms t).store) h.act = true
  kept : keptIn (ms t).store h.savedAct = true
  own : keptIn (ms t).store h.act = true
  inside : ∀ w, h.point.inside = some w → w.base = savedOf h.act ∧ w.seen = seenOf h.act ∧
    ∃ j g, (j, g, h.act) ∈ news ∧ j < t ∧ (j = 0 ∨ j = 9 ∨ j = 11)

theorem frame {t : Nat} (le : t ≤ 16) {y : Strand SourcePt} (hy : y ∈ (ms t).strands) {h : Frame SourcePt}
    (hh : h ∈ y.frames) : FrameFacts t h := by
  have all := good le
  unfold goodAt at all
  rw [Bool.and_eq_true, Bool.and_eq_true] at all
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all.1.1 y hy) h hh
  unfold frameOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨uncalled, saved⟩, formed⟩, kept⟩, own⟩, inside⟩ := ok
  refine ⟨Option.isNone_iff_eq_none.mp uncalled, eq_of_beq saved, formed, kept, own, fun w at_ => ?_⟩
  rw [at_] at inside
  simp only [Bool.and_eq_true] at inside
  obtain ⟨⟨base, seen⟩, launched⟩ := inside
  obtain ⟨⟨j, g, a⟩, mem, one⟩ := List.any_eq_true.mp launched
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  obtain ⟨⟨before, eq⟩, which⟩ := one
  obtain rfl := eq_of_beq eq
  exact ⟨eq_of_beq base, eq_of_beq seen, j, g, mem, before, which⟩

theorem bare {t : Nat} (le : t ≤ 16) {x : String} (at_ : x = "a@[0]" ∨ x = "b@[1]") :
    (ms t).store.holdsReference (.binding ([], 0) x) = false := by
  have all := good le
  unfold goodAt at all
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at all
  rcases at_ with rfl | rfl
  · exact all.1.2
  · exact all.2

/-! ## What an activation's parameters hold -/

/-- What the root of a parameter holds is what the table says. -/
theorem kept_root {s : Store} {a : ActId} (h : keptIn s a = true) (x : String) :
    s.root? (.binding a (entryName x)) = ((keptOf a).find? (·.1 == .binding a (entryName x))).map (·.2) := by
  obtain ⟨only, there⟩ := Bool.and_eq_true_iff.mp h
  cases look : s.root? (.binding a (entryName x)) with
  | some v =>
    have one := List.all_eq_true.mp only _ (StrandLocal.mem_of_root? look)
    have one : (a != a || !isEntryName (entryName x) || (keptOf a).contains (.binding a (entryName x), v)) = true := one
    rw [ov_isEntryName, bne_self_eq_false, Bool.false_or, Bool.not_true, Bool.false_or] at one
    have mem := List.contains_iff_mem.mp one
    cases found : (keptOf a).find? (·.1 == .binding a (entryName x)) with
    | none =>
      have no := List.find?_eq_none.mp found _ mem
      simp at no
    | some e =>
      have same := eq_of_beq (List.all_eq_true.mp there e (List.mem_of_find?_eq_some found))
      have name : e.1 = .binding a (entryName x) := eq_of_beq (List.find?_some (p := fun z : Root × Held => z.1 == .binding a (entryName x)) found)
      rw [name, look] at same
      exact same
  | none =>
    cases found : (keptOf a).find? (·.1 == .binding a (entryName x)) with
    | none => rfl
    | some e =>
      have same := eq_of_beq (List.all_eq_true.mp there e (List.mem_of_find?_eq_some found))
      have name : e.1 = .binding a (entryName x) := eq_of_beq (List.find?_some (p := fun z : Root × Held => z.1 == .binding a (entryName x)) found)
      rw [name, look] at same
      cases same

/-- A parameter that refers to something refers to one of three places. -/
theorem refers {s : Store} {a : ActId} (h : keptIn s a = true) {x : String} {u : Sel}
    (hu : rootSel s a (.refParam x) = some u) :
    (a = ([], 1) ∧ entryName x = "$ina" ∧ u = .one (arrayAt "a@[0]")) ∨
      (a = ([], 1) ∧ entryName x = "$inb" ∧ u = .one (arrayAt "b@[1]")) ∨
      (a = ([2, 0], 1) ∧ entryName x = "$ins" ∧ u = .one slotAt) := by
  have all : ∀ {v : Held}, s.root? (.binding a (entryName x)) = some v → (Root.binding a (entryName x), v) ∈ keptOf a := by
    intro v look
    rw [kept_root h x] at look
    obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp look
    have name : e.1 = .binding a (entryName x) := eq_of_beq (List.find?_some (p := fun z : Root × Held => z.1 == .binding a (entryName x)) found)
    rw [← name]
    exact List.mem_of_find?_eq_some found
  have which : ∀ {v : Held}, (Root.binding a (entryName x), v) ∈ keptOf a →
      (a = ([], 1) ∧ entryName x = "$ina" ∧ v = .ref (arrayAt "a@[0]")) ∨
        (a = ([], 1) ∧ entryName x = "$inb" ∧ v = .ref (arrayAt "b@[1]")) ∨
        (a = ([2, 0], 1) ∧ entryName x = "$ins" ∧ v = .ref slotAt) := by
    intro v mem
    unfold keptOf at mem
    split at mem
    · rename_i here
      rcases List.mem_cons.mp mem with e | mem
      · obtain ⟨root, held⟩ := Prod.mk.inj e
        exact .inr (.inl ⟨here, (Root.binding.inj root).2, held⟩)
      · obtain ⟨root, held⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact .inl ⟨here, (Root.binding.inj root).2, held⟩
    · split at mem
      · rename_i here
        obtain ⟨root, held⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact .inr (.inr ⟨here, (Root.binding.inj root).2, held⟩)
      · cases mem
  simp only [rootSel] at hu
  split at hu
  · rename_i p ks look
    obtain rfl := Option.some.inj hu
    rcases which (all look) with ⟨one, two, held⟩ | ⟨one, two, held⟩ | ⟨one, two, held⟩
    · exact .inl ⟨one, two, congrArg Sel.one (Held.ref.inj held).1⟩
    · exact .inr (.inl ⟨one, two, congrArg Sel.one (Held.ref.inj held).1⟩)
    · exact .inr (.inr ⟨one, two, congrArg Sel.one (Held.ref.inj held).1⟩)
  · rename_i b es ks look
    rcases which (all look) with ⟨_, _, held⟩ | ⟨_, _, held⟩ | ⟨_, _, held⟩ <;> cases held
  · cases hu

/-! ## The steps that begin an activation -/

theorem has_act {m : Machine SourcePt} {a : ActId} : m.hasFrame a ↔ a ∈ acts m := by
  constructor
  · rintro ⟨y, hy, f, hf, e⟩
    exact List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨f, hf, e⟩⟩
  · intro h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, e⟩ := List.mem_map.mp h
    exact ⟨y, hy, f, hf, e⟩

theorem head_of {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt}
    (h : RunningFrame termCode env m s st g) : head m s = some g := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := h
  unfold head
  rw [look]
  show st.frames.head? = some g
  rw [frames]
  rfl

theorem begins_at {j : Nat} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {act : ActId}
    (h : BeginsAt termCode env (ms j) s st g (ms (j + 1)) act) (lt : j < 16) :
    s = who j ∧ (j, g.act, act) ∈ news ∧ head (ms j) (who j) = some g := by
  have ok : beginsOk j (ms j) (ms (j + 1)) = true :=
    (Bool.and_eq_true_iff.mp (FiniteRun.along_spec (k := 0) taken j (Nat.zero_le _) (by omega)).2).2
  obtain ⟨which, alone⟩ := Bool.and_eq_true_iff.mp ok
  have here : act ∈ acts (ms (j + 1)) := has_act.mp h.begun
  have new : act ∈ (acts (ms (j + 1))).filter fun a => !(acts (ms j)).contains a := by
    refine List.mem_filter.mpr ⟨here, ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    intro old
    obtain ⟨y, hy, f, hf, e⟩ := has_act.mpr old
    exact h.fresh y hy f hf e
  have mine : s = who j := by
    obtain ⟨_, _, look, _⟩ := h.running
    have id : st.id = s := eq_of_beq (List.find?_some (p := fun x : Strand SourcePt => x.id == s) look)
    have one := List.all_eq_true.mp alone st (List.mem_of_find?_eq_some look)
    rw [Bool.or_eq_true, Bool.or_eq_true] at one
    rcases one with (one | one) | one
    · exact id.symm.trans (eq_of_beq one)
    · rw [List.isEmpty_iff.mp one] at new
      cases new
    · rw [id, h.step] at one
      have one : (!((acts (ms (j + 1))).filter fun a => !(acts (ms j)).contains a).all (acts (ms (j + 1))).contains) = true := one
      rw [Bool.not_eq_true', ← Bool.not_eq_true] at one
      exact (one (List.all_eq_true.mpr fun a mem => List.contains_iff_mem.mpr (List.mem_filter.mp mem).1)).elim
  have at_ : head (ms j) (who j) = some g := mine ▸ head_of h.running
  have one := List.all_eq_true.mp which act new
  rw [at_] at one
  exact ⟨mine, List.contains_iff_mem.mp one, at_⟩

/-- Each entry of `news` names a step that begins the activation. -/
def startsAt (e : Nat × ActId × ActId) : Bool :=
  let m := ms e.1
  m.ended.isNone && !(acts m).contains e.2.2 && (acts (ms (e.1 + 1))).contains e.2.2 &&
    match m.strand? (who e.1) with
    | none => false
    | some st => st.pending.isEmpty && (match st.mode with
        | .run => true
        | _ => false) && (st.frames.head?.any fun g => g.act == e.2.1)

theorem starts : ∀ e ∈ news, startsAt e = true := by decide +kernel

theorem begun_at {j : Nat} {a act : ActId} (mem : (j, a, act) ∈ news) :
    ∃ st g, BeginsAt termCode env (ms j) (who j) st g (ms (j + 1)) act ∧ g.act = a := by
  have lt : j < 16 := (show ∀ e ∈ news, e.1 < 16 by decide) _ mem
  have ok := starts _ mem
  unfold startsAt at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨ended, fresh⟩, begun⟩, running⟩ := ok
  cases look : (ms j).strand? (who j) with
  | none =>
    rw [look] at running
    cases running
  | some st =>
    rw [look] at running
    simp only [Bool.and_eq_true] at running
    obtain ⟨⟨pending, mode⟩, frames⟩ := running
    cases shape : st.frames with
    | nil =>
      rw [shape] at frames
      cases frames
    | cons g rest =>
      rw [shape] at frames
      refine ⟨st, g, ⟨⟨reached (Nat.le_of_lt lt), Option.isNone_iff_eq_none.mp ended, look, List.isEmpty_iff.mp pending, ?_,
        rest, shape⟩, (FiniteRun.along_spec (k := 0) taken j (Nat.zero_le _) (by omega)).1, ?_,
        has_act.mpr (List.contains_iff_mem.mp begun)⟩, eq_of_beq frames⟩
      · cases kind : st.mode <;> rw [kind] at mode <;> first
          | rfl
          | cases mode
      · intro y hy f hf e
        have old := has_act.mp ⟨y, hy, f, hf, e⟩
        rw [List.contains_iff_mem.mpr old] at fresh
        cases fresh

/-! ## The machines on the way -/

def calm (m : Machine SourcePt) : Bool := m.strands.all fun st =>
  match st.mode with
  | .atomic .. => false
  | _ => true

/-- What holds of a machine on the way to the last. -/
def node (m : Machine SourcePt) : Bool :=
  rowsStayLocalAt termCode env m && readsNoInput termCode m && calm m && copyNamesAt termCode m

theorem led : FiniteRun.leads termCode env (ms 16).trace.toList node 40 (Machine.start termCode) = true := by
  decide +kernel

structure NodeFacts (m : Machine SourcePt) : Prop where
  stay : rowsStayLocalAt termCode env m = true
  inputs : readsNoInput termCode m = true
  calm : calm m = true
  copies : copyNamesAt termCode m = true

theorem facts {m : Machine SourcePt} (start : Reaches termCode env (Machine.start termCode) m)
    (rest : Reaches termCode env m (ms 16)) : NodeFacts m := by
  have h := FiniteRun.node_at led start rest
  unfold node at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem stay_local : RowsStayLocalIn termCode env (ms 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl took hst hmode hp hf hrow
    obtain ⟨reach, m₁, step, rest⟩ := took
    have here := facts reach (.step _ _ _ (.strand st.id) step rest)
    exact rowSources_of_rowSourcesB (rowsStayLocalAt_row here.stay hst hmode hp hf hrow (by simp [step]))
      (PremisesWalked.readsInputs_ctl here.inputs hst hf hrow)
  · intro m₀ m₁ st k dest writes next reach step rest hst hmode
    have h1 := List.all_eq_true.mp (facts reach (.step _ _ _ _ step rest)).inputs st (List.mem_of_find?_eq_some hst)
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p took hst hmode _ _ _
    obtain ⟨reach, m₁, step, rest⟩ := took
    have h1 := List.all_eq_true.mp (facts reach (.step _ _ _ (.strand st.id) step rest)).calm st hst
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next b reads pass hst hmode _ _ _
    have h1 := List.all_eq_true.mp (facts pass.1 pass.2).calm st hst
    simp [hmode] at h1

theorem copies : CopiesUnnamedIn termCode env (ms 16) := by
  rintro n y ⟨reach, m₁, step, rest⟩
  exact copyNamesApart_of_copyNamesAt (facts reach (.step _ _ _ (.strand y) step rest)).copies y

end MemberProbe.CopyCases.Pending
