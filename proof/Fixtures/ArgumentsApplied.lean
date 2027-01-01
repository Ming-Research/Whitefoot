import Whitefoot.CallProof.Arguments
import Whitefoot.CallProof.Kept
import Whitefoot.PremiseWalk
import Fixtures.ArgumentPaths
import Fixtures.CallPlaces

/-!
# `ArgumentsStillSelect` applied to a program

`main` makes a window `a` of four elements and calls `f(v: &a[i], w: &a)` with
`i` 3. `f`'s first node appends to `w`, once or twice (`twice`), its second
reads `v`, and its third returns to `main`. Every premise of
`ArgumentsStillSelect` is proved of this program at each machine up to the
return, and the proved statement (`argumentsStillSelect`) is applied there: after
the appends, `v` is still what `a[i]` selects.

The code runs in one strand and reads no input, so every machine an execution
reaches is one of its run (`reaches_nthRoot`), and the kernel decides each
premise that speaks of one machine or of two over that run.
-/

namespace ArgumentPathCases.Applied

open Kernel Probe Probe.Calls Probe.Dedup Probe.CallPlaces

/-! ## The program and its code -/

/-- An append to the window at `p`, then `next`. -/
def appending (p : Place) (next : Row Pt) : Row Pt := .read (p.below [Layout.len]) fun
  | .owned (.int _ _ n) => .write (p.below [Layout.slots, n.toNat]) (num 9)
      (.write (p.below [Layout.len]) (num (n + 1)) next)
  | _ => .outside "not a length"

/-- What `main` passes: each reference at its parameter and at the entry target. -/
def args (a : ActId) : List (String × Held) :=
  [("v", .ref (element (v a "a"))), ("w", .ref (v a "a")),
    (entryName "v", .ref (element (v a "a"))), (entryName "w", .ref (v a "a"))]

def code (twice : Bool) : Rows := Rows.ofFns [
  [ fun a => .write (v a "a") (windowOf 4) (.finish (.goto (0, 1))),
    fun a => .finish (.call (1, 0) (args a) [] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "w") fun w => withRef w fun p =>
      appending p (if twice then appending p (.finish (.goto (1, 1))) else .finish (.goto (1, 1))),
    fun a => .read (v a "v") fun e => withRef e fun p => .read p fun _ => .finish (.goto (1, 2)),
    fun _ => .finish (.ret []) ]]

def fBody : BodyView FTy := inOrder [.other, .other, .ret []] fun i =>
  if i == 0 then [⟨true, par "w" [.measure "len"]⟩, ⟨true, par "w" [.part .next]⟩]
  else if i == 1 then [⟨false, par "v"⟩] else []

def fFn : Fn FTy Clause := { twiceFn with body := some fBody }

def mainBody : BodyView FTy := inOrder [.other, .call callsDirect 0, .ret [(.owned, .record)]]

def mainFn : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]), body := some mainBody }

def prog : Prog FTy Clause := [mainFn, fFn]

def layout : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2),
    ((1, 0), "f", 0), ((1, 1), "f", 1), ((1, 2), "f", 2)]

def entries : List (String × Pt) := [("main", (0, 0)), ("f", (1, 0))]

/-- The fixture's cells, whose types own nothing: each is primitive, as a
descriptor word's has to be (`LawfulCells`). -/
def cells : TypeCells FTy := { callCells with primitive := fun _ => true }

/-- The reading: `i` is 3, and `main` has proved it below the length of `a` at
its call. -/
def real : Realization FTy Pt where
  site := siteIn layout
  entry := entryIn entries
  states fn i :=
    { tc := cells
      pr := fun q => fn == "main" && i == 1 && q == .ltLen (symIx "i") ⟨.binding "a", []⟩
      resolve := exact
      opened := [] }
  val _ _ _ := 3
  variantOf _ _ := none
  okTag := 0
  errTag := 1

theorem main_fn : prog.fn? "main" = some mainFn := by
  first | rfl | decide +kernel
theorem f_fn : prog.fn? "f" = some fFn := by
  first | rfl | decide +kernel

/-! ## How each row ends -/

/-- The control the row at a point ends with. -/
def ending (pt : Pt) (a : ActId) : Control Pt :=
  if pt = (0, 0) then .goto (0, 1) else
  if pt = (0, 1) then .call (1, 0) (args a) [] (0, 2) else
  if pt = (0, 2) then .ret [statusOwned 0] else
  if pt = (1, 0) then .goto (1, 1) else
  if pt = (1, 1) then .goto (1, 2) else .ret []

section
variable {ctl : Control Pt → Prop} {out : String → Prop} {twice : Bool}

theorem withRef_ends (no : out "not a reference") {h : Held} {k : Place → Row Pt}
    (all : ∀ p, RowEnds ctl out (k p)) : RowEnds ctl out (withRef h k) := by
  cases h with
  | ref p _ => exact all p
  | owned _ => exact RowEnds.outside _ no
  | range _ _ _ => exact RowEnds.outside _ no

theorem appending_ends (no : out "not a length") {p : Place} {next : Row Pt} (h : RowEnds ctl out next) :
    RowEnds ctl out (appending p next) := by
  refine RowEnds.read _ _ fun x => ?_
  cases x with
  | ref _ _ => exact RowEnds.outside _ no
  | range _ _ _ => exact RowEnds.outside _ no
  | owned o =>
    cases o with
    | int _ _ n => exact RowEnds.write _ _ _ (RowEnds.write _ _ _ h)
    | _ => exact RowEnds.outside _ no

/-- Every row at a point of the layout ends with its control, or is not
defined where a value has the wrong kind. -/
theorem row_ends (length : out "not a length") (reference : out "not a reference") {x : Pt × String × Nat}
    (mem : x ∈ layout) (a : ActId) (h : ctl (ending x.1 a)) :
    RowEnds ctl out (Code.rowAt (code twice) x.1 a) := by
  unfold layout at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact RowEnds.write _ _ _ (RowEnds.finish _ h)
  · exact RowEnds.finish _ h
  · exact RowEnds.finish _ h
  · refine RowEnds.read _ _ fun _ => withRef_ends reference fun _ => appending_ends length ?_
    cases twice with
    | false => exact RowEnds.finish _ h
    | true => exact appending_ends length (RowEnds.finish _ h)
  · exact RowEnds.read _ _ fun _ => withRef_ends reference fun _ => RowEnds.read _ _ fun _ => RowEnds.finish _ h
  · exact RowEnds.finish _ h

end

theorem not_length : ¬ L6Stuck "not a length" := by unfold L6Stuck; decide
theorem not_reference : ¬ L6Stuck "not a reference" := by unfold L6Stuck; decide

/-! ## The run -/

/-- The machine after `k` steps. The call begins `f` at step 2, and the appends
are step 3. `f` returns in step 5. -/
abbrev ms (twice : Bool) : Nat → Machine Pt := nthRoot (code twice) {}

/-- The frame at the head of the one strand. -/
def head (m : Machine Pt) : Frame Pt :=
  ((m.strand? []).bind (·.frames.head?)).getD { point := (0, 0), act := ([], 0), origin := [] }

def acts (m : Machine Pt) : List ActId := m.strands.flatMap fun y => y.frames.map (·.act)

#guard descriptor (ms false 2).store (v ([], 0) "a") == some (4, 0, 6)
#guard descriptor (ms false 3).store (v ([], 0) "a") == some (5, 0, 6)
#guard descriptor (ms true 3).store (v ([], 0) "a") == some (6, 0, 6)
#guard [false, true].all fun twice => (head (ms twice 3)).point == (1, 1) && (head (ms twice 3)).act == ([], 1)

theorem rooted (twice : Bool) : rootRun (code twice) {} 8 = true := by
  cases twice <;> decide +kernel

theorem running_at {twice : Bool} {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt}
    (h : RunningFrame (code twice) {} m s st fr) :
    ∃ k, k < 9 ∧ m = ms twice k ∧ s = [] ∧ fr = head (ms twice k) ∧ (ms twice k).ended.isNone = true := by
  obtain ⟨reach, ended, look, _, _, rest, frames⟩ := h
  obtain ⟨k, le, rfl⟩ := reaches_nthRoot (rooted twice) reach 0 (Nat.zero_le _) rfl
  have only := rootRun_root (rooted twice) le
  unfold rootOnly at only
  rw [Bool.and_eq_true, Bool.and_eq_true] at only
  have one : s = [] := by
    apply Classical.byContradiction
    intro ne
    rw [strand?_absent only.1.1 ne] at look
    cases look
  subst one
  refine ⟨k, Nat.lt_succ_of_le le, rfl, rfl, ?_, Option.isNone_iff_eq_none.mpr ended⟩
  unfold head
  rw [look]
  show fr = st.frames.head?.getD _
  rw [frames]
  rfl

theorem call_only (twice : Bool) :
    ∀ k < 9, (ms twice k).ended.isNone = true → (head (ms twice k)).point = (0, 1) → k = 1 := by
  cases twice <;> decide +kernel

/-- `main` is at its call at one machine. -/
theorem call_turn {twice : Bool} {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt}
    (h : RunningFrame (code twice) {} m s st fr) (pt : fr.point = (0, 1)) :
    m = ms twice 1 ∧ fr = head (ms twice 1) := by
  obtain ⟨k, lt, rfl, _, rfl, ended⟩ := running_at h
  obtain rfl := call_only twice k lt ended pt
  exact ⟨rfl, rfl⟩

theorem head_call (twice : Bool) : (head (ms twice 1)).point = (0, 1) := by
  cases twice <;> decide +kernel
theorem head_act (twice : Bool) : (head (ms twice 1)).act = ([], 0) := by
  cases twice <;> decide +kernel

theorem new_only (twice : Bool) : ∀ k < 9, ∀ y ∈ (ms twice (k + 1)).strands, ∀ f ∈ y.frames,
    f.act ∈ acts (ms twice k) ∨ k = 1 ∧ f.act = ([], 1) := by
  have all : ((List.range 9).all fun k => (ms twice (k + 1)).strands.all fun y => y.frames.all fun f =>
      (acts (ms twice k)).contains f.act || (k == 1 && f.act == ([], 1))) = true := by
    cases twice <;> decide +kernel
  intro k lt y hy f hf
  have one := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all k (List.mem_range.mpr lt)) y hy) f hf
  rcases Bool.or_eq_true_iff.mp one with old | new
  · exact .inl (List.contains_iff_mem.mp old)
  · obtain ⟨second, begun⟩ := Bool.and_eq_true_iff.mp new
    exact .inr ⟨eq_of_beq second, eq_of_beq begun⟩

/-- The call begins the one activation that begins. -/
theorem begins_at {twice : Bool} {m₀ m₁ : Machine Pt} {s : StrandId} {st : Strand Pt} {g : Frame Pt} {act : ActId}
    (h : BeginsAt (code twice) {} m₀ s st g m₁ act) :
    m₀ = ms twice 1 ∧ m₁ = ms twice 2 ∧ act = ([], 1) ∧ g = head (ms twice 1) := by
  obtain ⟨running, step, fresh, y, hy, f, hf, rfl⟩ := h
  obtain ⟨k, lt, rfl, rfl, rfl, _⟩ := running_at running
  have next : ms twice (k + 1) = m₁ := nextRoot_some step
  subst next
  rcases new_only twice k lt y hy f hf with old | ⟨rfl, e⟩
  · obtain ⟨z, hz, old⟩ := List.mem_flatMap.mp old
    obtain ⟨f', hf', e⟩ := List.mem_map.mp old
    exact absurd e (fresh z hz f' hf')
  · exact ⟨rfl, rfl, e, rfl⟩

theorem later_more (twice : Bool) : ∀ k < 9, (ms twice 5).taken < (ms twice k).taken ∨ k ≤ 5 := by
  cases twice <;> decide +kernel

/-- An execution that reaches a machine up to the return passes only those. -/
theorem turn_of {twice : Bool} {n : Machine Pt} {N : Nat} (upto : N ≤ 5)
    (start : Reaches (code twice) {} (Machine.start (code twice)) n)
    (on : Reaches (code twice) {} n (ms twice N)) : ∃ k, k < 6 ∧ n = ms twice k := by
  obtain ⟨k, le, rfl⟩ := reaches_nthRoot (rooted twice) start 0 (Nat.zero_le _) rfl
  rcases later_more twice k (Nat.lt_succ_of_le le) with more | le
  · exact absurd (StrandSteps.taken_le start (reaches_append on (nthRoot_le (code twice) {} upto)))
      (Nat.not_le_of_lt more)
  · exact ⟨k, Nat.lt_succ_of_le le, rfl⟩

theorem steps_on (twice : Bool) : ∀ k < 5, (stepBy (code twice) {} (ms twice k) []).isSome = true := by
  cases twice <;> decide +kernel

theorem steps (twice : Bool) (k : Nat) (lt : k < 5) :
    stepBy (code twice) {} (ms twice k) [] = some (ms twice (k + 1)) := by
  obtain ⟨m, step⟩ := Option.isSome_iff_exists.mp (steps_on twice k lt)
  have next : ms twice (k + 1) = m := nextRoot_some step
  rw [next]
  exact step

theorem run_to (twice : Bool) : RunTo (code twice) {} (ms twice) 5 :=
  ⟨rfl, fun k lt => ⟨.strand [], steps twice k lt⟩⟩

theorem acts_of {m : Machine Pt} {act : ActId} (h : m.hasFrame act) : act ∈ acts m := by
  obtain ⟨y, hy, f, hf, e⟩ := h
  exact List.mem_flatMap.mpr ⟨y, hy, List.mem_map.mpr ⟨f, hf, e⟩⟩

/-! ## The nodes -/

theorem node_at {pt : Pt} {fn : String} {i : Nat} {f : Fn FTy Clause} {b : BodyView FTy}
    (h : AtNode prog real pt fn i f b) :
    (pt, fn, i) ∈ layout ∧
      ((fn = "main" ∧ f = mainFn ∧ b = mainBody) ∨ (fn = "f" ∧ f = fFn ∧ b = fBody)) := by
  have mem := siteIn_mem layout pt (fn, i) h.site
  have names : ∀ x ∈ layout, x.2.1 = "main" ∨ x.2.1 = "f" := by decide +kernel
  refine ⟨mem, ?_⟩
  obtain ⟨_, hf, hb⟩ := h
  rcases names _ mem with e | e
  · have e : fn = "main" := e
    subst e
    cases main_fn.symm.trans hf
    cases (show some mainBody = some b from hb)
    exact .inl ⟨rfl, rfl, rfl⟩
  · have e : fn = "f" := e
    subst e
    cases f_fn.symm.trans hf
    cases (show some fBody = some b from hb)
    exact .inr ⟨rfl, rfl, rfl⟩

/-- The one call node is `main`'s node 1. -/
theorem call_at {pt : Pt} {fn : String} {i : Nat} {f : Fn FTy Clause} {b : BodyView FTy} {site : CallSite}
    (h : AtNode prog real pt fn i f b) (node : (b.node i).callSite? = some site) :
    site = callsDirect ∧ fn = "main" ∧ i = 1 := by
  have one : ∀ x ∈ layout, x.2.1 = "main" → ((mainBody.node x.2.2).callSite?).isSome = true → x.2.2 = 1 := by
    decide +kernel
  have none_ : ∀ x ∈ layout, x.2.1 = "f" → ((fBody.node x.2.2).callSite?).isSome = false := by decide +kernel
  obtain ⟨mem, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := node_at h
  · have e : i = 1 := one _ mem rfl (show ((mainBody.node i).callSite?).isSome = true by rw [node]; rfl)
    subst e
    cases (show some callsDirect = some site from node)
    exact ⟨rfl, rfl, rfl⟩
  · have no : ((fBody.node i).callSite?).isSome = false := none_ _ mem rfl
    rw [node] at no
    cases no

/-- A node at the call's point is the call. -/
theorem calls {pt : Pt} {fn : String} {i : Nat} {f : Fn FTy Clause} {b : BodyView FTy}
    (h : AtNode prog real pt fn i f b) (at_ : pt = (0, 1)) : (b.node i).callSite? = some callsDirect := by
  have one : ∀ x ∈ layout, x.1 = (0, 1) → x.2 = ("main", 1) := by decide +kernel
  obtain ⟨mem, eqs⟩ := node_at h
  cases (show (fn, i) = ("main", 1) from one _ mem at_)
  rcases eqs with ⟨_, rfl, rfl⟩ | ⟨e, _, _⟩
  · rfl
  · exact absurd e (by decide +kernel)

/-! ## The premises of the program -/

theorem accepted : Accepted prog real.states := by
  have all : (prog.all fun f => (fnCheck prog (real.states f.name) f).isNone) = true := by decide +kernel
  exact fun f mem => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all f mem)

theorem places_v (twice : Bool) :
    real.placesAt (ms twice 1) (head (ms twice 1)) "main" 1 (chosen "v") = [element (v ([], 0) "a")] := by
  cases twice <;> decide +kernel
theorem places_w (twice : Bool) :
    real.placesAt (ms twice 1) (head (ms twice 1)) "main" 1 (chosen "w") = [v ([], 0) "a"] := by
  cases twice <;> decide +kernel

/-- The references the call passes are the places of its arguments' paths. -/
theorem passes (twice : Bool) :
    RefArgsRealized prog (real.placesAt (ms twice 1) (head (ms twice 1)) "main" 1) callsDirect (args ([], 0)) := by
  refine ⟨by decide +kernel, fun k paths h arg given => ?_⟩
  match k with
  | 0 =>
    cases (show some (CallArg.ref [chosen "v"]) = some (.ref paths) from arg)
    cases (show some (Held.ref (element (v ([], 0) "a"))) = some h from given)
    refine ⟨⟨_, List.mem_singleton.mpr rfl, by rw [places_v]; rfl⟩, fun g p hg hp => ?_⟩
    cases f_fn.symm.trans hg
    cases (show some (refP "v") = some p from hp)
    exact .tail _ (.tail _ (.head _))
  | 1 =>
    cases (show some (CallArg.ref [chosen "w"]) = some (.ref paths) from arg)
    cases (show some (Held.ref (v ([], 0) "a")) = some h from given)
    refine ⟨⟨_, List.mem_singleton.mpr rfl, by rw [places_w]; rfl⟩, fun g p hg hp => ?_⟩
    cases f_fn.symm.trans hg
    cases (show some (refP "w") = some p from hp)
    exact .tail _ (.tail _ (.tail _ (.head _)))
  | k + 2 => cases (show (none : Option CallArg) = some (.ref paths) from arg)

theorem destinations (twice : Bool) : DestinationsRealized (code twice) {} prog real := by
  refine destinations_by_site (code twice) {} prog real layout (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact dest_site main_fn rfl (dest_rows fun act places =>
      row_ends trivial trivial (x := ((0, 0), "main", 0)) (by decide +kernel) act (by exact trivial))
  · intro m s st fr f b store evs ctl run pt hf hb hx
    obtain ⟨rfl, rfl⟩ := call_turn run pt
    cases main_fn.symm.trans hf
    cases (show some mainBody = some b from hb)
    obtain rfl := exec_finish hx
    show ResultsTo _ _ [] [] ∧ RefArgsRealized _ _ callsDirect (args (head (ms twice 1)).act)
    rw [head_act]
    exact ⟨resultsTo_nil (fun _ h => by cases h), passes twice⟩
  · exact dest_site main_fn rfl (dest_rows fun act places =>
      row_ends trivial trivial (x := ((0, 2), "main", 2)) (by decide +kernel) act (by exact trivial))
  · exact dest_site f_fn rfl (dest_rows fun act places =>
      row_ends trivial trivial (x := ((1, 0), "f", 0)) (by decide +kernel) act (by exact trivial))
  · exact dest_site f_fn rfl (dest_rows fun act places =>
      row_ends trivial trivial (x := ((1, 1), "f", 1)) (by decide +kernel) act (by exact trivial))
  · exact dest_site f_fn rfl (dest_rows fun act places =>
      row_ends trivial trivial (x := ((1, 2), "f", 2)) (by decide +kernel) act (by exact trivial))

theorem realizes (twice : Bool) : RealizesCalls (code twice) {} prog real := by
  refine realizesCalls_of (code twice) {} prog real layout (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations twice)
  · exact site_at main_fn rfl fun act => node_other (by decide) (by decide) rfl
      (row_ends not_length not_reference (x := ((0, 0), "main", 0)) (by decide +kernel) act (by exact trivial))
  · exact site_at main_fn rfl fun act => node_source (by decide) (by decide) rfl f_fn rfl
      (RowEnds.finish _ (sourceCallEnds_call real fFn callsDirect (1, 0) (args act) [] (0, 2) rfl rfl rfl))
  · exact site_at main_fn rfl fun _ => node_retValue (by decide) (by decide) rfl (statusOwned 0) rfl rfl
  · exact site_at f_fn rfl fun act => node_other (by decide) (by decide) rfl
      (row_ends not_length not_reference (x := ((1, 0), "f", 0)) (by decide +kernel) act (by exact trivial))
  · exact site_at f_fn rfl fun act => node_other (by decide) (by decide) rfl
      (row_ends not_length not_reference (x := ((1, 1), "f", 1)) (by decide +kernel) act (by exact trivial))
  · exact site_at f_fn rfl fun _ => node_ret (by decide) (by decide) rfl (fun k => k []) retAll rfl
      (fun _ => ReachesWith.here [] rfl) (fun rs _ => .inl (returnsHeld_retAll rs))

theorem structural (twice : Bool) : ControlCellsStructural (code twice) prog real := by
  refine structural_of (code twice) prog real layout (fun _ => rfl)
    ⟨"main", mainFn, mainBody, main_fn, rfl, rfl, rfl⟩
    (entries_of (prog := prog) (l := layout) (es := entries) (by decide +kernel))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide +kernel)
  · exact structural_at main_fn rfl fun act => row_ends trivial trivial (x := ((0, 0), "main", 0))
      (by decide +kernel) act (structural_next (0, 1) 1 rfl rfl rfl (by decide +kernel))
  · exact structural_at main_fn rfl fun act => row_ends trivial trivial (x := ((0, 1), "main", 1))
      (by decide +kernel) act (structural_next (0, 2) 2 rfl rfl rfl (by decide +kernel))
  · exact structural_at main_fn rfl fun act => row_ends trivial trivial (x := ((0, 2), "main", 2))
      (by decide +kernel) act (structural_end rfl rfl)
  · exact structural_at f_fn rfl fun act => row_ends trivial trivial (x := ((1, 0), "f", 0))
      (by decide +kernel) act (structural_next (1, 1) 1 rfl rfl rfl (by decide +kernel))
  · exact structural_at f_fn rfl fun act => row_ends trivial trivial (x := ((1, 1), "f", 1))
      (by decide +kernel) act (structural_next (1, 2) 2 rfl rfl rfl (by decide +kernel))
  · exact structural_at f_fn rfl fun act => row_ends trivial trivial (x := ((1, 2), "f", 2))
      (by decide +kernel) act (structural_end rfl rfl)

/-- No row starts a member or a context. -/
theorem ending_plain (pt : Pt) (a : ActId) : (ending pt a).memberEntries = [] ∧
    ∀ e xs d n w, ending pt a ≠ .start e xs d n w := by
  unfold ending
  repeat' split
  all_goals exact ⟨rfl, fun _ _ _ _ _ h => by cases h⟩

theorem members (twice : Bool) : MembersRealized (code twice) prog real := by
  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro pt act fn i f b site _ _
  refine row_ends trivial trivial (x := (pt, fn, i)) (siteIn_mem layout pt (fn, i) site) act ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [(ending_plain pt act).1] at hn
    cases hn
  · intro h
    cases h
  · exact fun _ _ _ => ⟨rfl, rfl⟩

theorem supplied (twice : Bool) : SuppliedCodeConfined (code twice) prog real :=
  ⟨fun _ h => (h rfl).elim, (noSupplied (code twice) prog layout (entryIn entries) (by decide +kernel)).2⟩

theorem resolved : PathsResolveByStep prog real := by
  have h := resolves (prog := prog) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => 3)
  exact ⟨fun _ _ _ _ => rfl, h.rooted, h.resolved, h.appended, h.cut, h.covers, h.own, h.call, h.called, h.passed,
    h.opened, h.selfTail, trivialProjection (by decide +kernel) _⟩

theorem lawful : LawfulCells cells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

theorem consts : ConstArgsUnwritten prog :=
  show constArgsUnwritten prog = true by decide +kernel

theorem no_summary : ∀ f ∈ prog, f.boundary.NamesNoSummary := by
  intro f mem
  unfold prog at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem values (twice : Bool) : StartArgsAreValues (P := Pt) (code twice) := by
  intro pt act r s s' accs entry xs dest next walk h
  have none_ : ∀ {x : Pt × String × Nat}, x ∈ layout → x.1 = pt → False := by
    rintro x mem rfl
    have ends : RowEnds (fun ctl => ctl = ending x.1 act) (fun _ => True) (Code.rowAt (code twice) x.1 act) :=
      row_ends trivial trivial mem act rfl
    exact (ending_plain x.1 act).2 _ _ _ _ _ (RowEnds.exec ends h).symm
  obtain ⟨i, j⟩ := pt
  match i, j with
  | 0, 0 => exact (none_ (x := ((0, 0), "main", 0)) (by decide +kernel) rfl).elim
  | 0, 1 => exact (none_ (x := ((0, 1), "main", 1)) (by decide +kernel) rfl).elim
  | 0, 2 => exact (none_ (x := ((0, 2), "main", 2)) (by decide +kernel) rfl).elim
  | 1, 0 => exact (none_ (x := ((1, 0), "f", 0)) (by decide +kernel) rfl).elim
  | 1, 1 => exact (none_ (x := ((1, 1), "f", 1)) (by decide +kernel) rfl).elim
  | 1, 2 => exact (none_ (x := ((1, 2), "f", 2)) (by decide +kernel) rfl).elim
  | 0, _ + 3 => exact (exec_outside (why := "no row at this point") h).elim
  | 1, _ + 3 => exact (exec_outside (why := "no row at this point") h).elim
  | _ + 2, _ => exact (exec_outside (why := "no function at this point") h).elim

/-- `main` takes no argument, so the call that starts it passes none. -/
def entryCall : EntryCall FTy where
  site := { callee := "main", args := [] }
  state := { real.states "main" 0 with pr := fun _ => false }
  val := fun _ => 3
  act := ([], 0)
  passed := fun _ => loc "a"

theorem made (twice : Bool) : EntryCallMade (code twice) prog real entryCall := by
  intro fn f b j at_
  have first : ∀ x ∈ layout, x.1 = (0, 0) → x.2.1 = "main" := by decide +kernel
  obtain ⟨mem, ⟨_, rfl, rfl⟩ | ⟨e, _, _⟩⟩ := node_at at_
  · have none_ : ∀ {w : Bool} {cv : CodePath}, (w, cv) ∈ comparedCovers mainFn.boundary → False :=
      fun {w cv} mem => by cases (show (w, cv) ∈ ([] : List (Bool × CodePath)) from mem)
    exact {
      judged := Option.isNone_iff_eq_none.mp (by decide +kernel)
      answers := fun q yes => by cases (show false = true from yes)
      chosen := fun y paths given => by cases (show (none : Option CallArg) = some (.ref paths) from given)
      selects := ⟨by cases twice <;> decide +kernel, fun _ _ _ _ mem => (none_ mem).elim⟩
      owned := fun _ => .inl ⟨"a", rfl⟩
      unopened := rfl
      plain := fun y l h => by
        rw [(exact_some (p := loc "a") h).2]
        exact fun t mem => by cases (show t ∈ ([] : List (StepR FTy)) from mem)
      cells := rfl
      rooted := fun a l h => by
        rw [(exact_some (p := a) h).2]
        rfl
      steps := fun _ _ _ _ _ _ _ mem => (none_ mem).elim }
  · exact absurd (e.symm.trans (first _ mem rfl)) (by decide +kernel)

namespace FrozenEntry

/-! A local counterexample to inferring TYPE-2 from the entry path's root
and PlainSteps. No source program or run is assumed here. -/

def writer := bnd [refP "p"] [ent .writes "p" []]
def actual := loc "h" [.field "inner"]
def operand : Loc FTy := .path ⟨.binding "h", [.content]⟩
def view : OverlapAt FTy where
  tc := cells
  opened := []
  pr := fun _ => false
  resolve p := some (.path ⟨p.root, p.steps.map fun
    | .field "inner" => .content
    | s => placed s⟩)

def caller : EntryCall FTy where
  site := { callee := "write", args := [.ref [actual]] }
  state := view
  val := fun _ => 0
  act := ([], 0)
  passed := fun _ => actual

def activation : ActId := ([], 1)
def target : Place := ⟨.frozen ([], 0), []⟩
def start : Store :=
  { acts := [caller.act, activation]
    roots := [(.binding caller.act "h", .owned (.handle ([], 0))),
      (.binding activation (entryName "p"), .ref target [.binding caller.act "h"]),
      (.binding activation "p", .ref target [.binding caller.act "h"]),
      (target.root, num 7)] }

#guard operand.throughContent
example : rootSel start activation (.refParam "p") = some (.one target) := rfl

theorem made_crossing : caller.Made writer view caller.val start activation := by
  constructor
  · exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro q yes
    cases (show false = true from yes)
  · intro y paths arg
    by_cases hy : y = "p"
    · subst y
      cases arg
      exact List.mem_cons_self
    · have none_ : writer.argument caller.site.args y = none := by
        simp [Boundary.argument, writer, bnd, refP, List.findIdx?_cons, Ne.symm hy]
      cases none_.symm.trans arg
  · refine ⟨by decide +kernel, ?_⟩
    intro w cv x u mem root sel
    have covers : comparedCovers writer = [(true, ArgumentPathCases.par "p")] := by decide +kernel
    rw [covers] at mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    obtain rfl : "p" = x := SRoot.refParam.inj root
    have picked : rootSel start activation (.refParam "p") = some (.one target) := rfl
    obtain rfl := Option.some.inj (sel.symm.trans picked)
    refine ⟨⟨[actual], rfl⟩, ⟨?_, fun b hb => by cases hb⟩, fun _ => ?_⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨rfl, rfl⟩
    · exact ⟨operand, .one target, rfl, by decide +kernel, rfl, rfl, .refl _⟩
  · exact fun _ => .inl ⟨"h", rfl⟩
  · rfl
  · intro y l res
    obtain rfl : l = operand := Option.some.inj res.symm
    intro s hs
    rw [show s = .content from List.mem_singleton.mp hs]
    rfl
  · rfl
  · intro a l res
    cases res
    rfl
  · intro w cv q x ts l' compared _ root res found
    cases compared with
    | read rd _ mem =>
      have none_ : writer.contractReads = [] := List.isEmpty_iff.mp (by decide +kernel)
      rw [none_] at mem
      cases mem
    | row e he =>
      obtain rfl : e = ent .writes "p" [] := List.mem_singleton.mp he
      obtain rfl : "p" = x := SRoot.refParam.inj root
      obtain rfl : ts = [] := congrArg RPlace.steps (Loc.path.inj (Option.some.inj res.symm))
      obtain rfl : l' = operand := Option.some.inj found.symm
      exact ⟨List.not_mem_nil, operand, [], rfl, rfl, trivial, rfl⟩

open Kernel.CallProof

/-- The crossing at the caller and the bare parameter at the receiver
both fail the writing projection, for different reasons. -/
example : ¬ WriteStarts start caller.act (fun _ => none) operand := by
  intro h
  exact h.2.2 List.mem_cons_self

example : ¬ WriteStarts start activation (fun _ => none)
    (.path ⟨.refParam "p", []⟩ : Loc FTy) := by
  intro h
  have nf := (h.1 (.one target) rfl).storage
  cases nf

example : WriteStarts start caller.act (fun _ => none)
    (.path ⟨.binding "h", []⟩ : Loc FTy) := by
  refine ⟨?_, List.not_mem_nil, List.not_mem_nil⟩
  intro x eq
  cases eq
  exact ⟨fun p hp => by cases List.mem_singleton.mp hp; rfl, fun _ hb => by cases hb⟩

example : ¬ OrdinaryRoots (.elems target.run []) := by
  intro h
  cases h.storage

example : ¬ WriteStarts start caller.act (fun _ => some (.elems target.run []))
    (.cover ⟨.binding "h", []⟩ (0, "cursor") [] {} : Loc FTy) := by
  intro h
  have nf := (h.2.1 (.elems target.run []) rfl).storage
  cases nf

def routeProgram (site : CallSite) : Prog FTy Clause :=
  [{ mainFn with body := some (inOrder [.call site 0]) },
   { name := "write", boundary := writer, body := none }]

#guard !writtenRoutesAgree (routeProgram caller.site) (fun _ _ => view)
#guard !writtenRoutesAgree
  (routeProgram { caller.site with args := [.ref [loc "h" [], actual]] }) (fun _ _ => view)
#guard writtenRoutesAgree
  (routeProgram { caller.site with args := [.ref [loc "h" []]] }) (fun _ _ => view)
#guard writtenRoutesAgree prog (fun _ _ => view)

def valueProgram (move : Bool) : Prog FTy Clause :=
  let site := { caller.site with args := [.byValue move (some actual) [] "i"] }
  [{ mainFn with body := some (inOrder [.call site 0]) },
   { name := "write", boundary := bnd [valP "i"] [], body := none }]

#guard writtenRoutesAgree (valueProgram false) (fun _ _ => view)
#guard !writtenRoutesAgree (valueProgram true) (fun _ _ => view)

def ownProgram (write : Bool) : Prog FTy Clause :=
  [{ mainFn with body := some (inOrder [.other] fun _ => [⟨write, actual⟩]) }]

#guard writtenRoutesAgree (ownProgram false) (fun _ _ => view)
#guard !writtenRoutesAgree (ownProgram true) (fun _ _ => view)

#guard !callRoutes view (fun _ => none) caller.site writer
#guard callRoutes view (fun _ => none)
  { caller.site with args := [.ref [loc "h" []]] } writer
#guard !mappedOrdinary (fun _ => some (.elems target.run []))
  (.cover ⟨.binding "h", []⟩ (0, "cursor") [] {} : Loc FTy)
#guard !writeRoute (.cover ⟨.binding "h", []⟩ (0, "cursor") [] { content := true } : Loc FTy)

#print axioms made_crossing

end FrozenEntry

/-! ## The premises of the run -/

/-- No strand waits at an atomic statement. -/
def calm (m : Machine Pt) : Bool := m.strands.all fun st =>
  match st.mode with
  | .atomic .. => false
  | _ => true

theorem local_rows (twice : Bool) : ∀ k < 6, rowsStayLocalAt (code twice) {} (ms twice k) = true ∧
    readsNoInput (code twice) (ms twice k) = true ∧ calm (ms twice k) = true := by
  cases twice <;> decide +kernel

theorem stay_local (twice : Bool) {N : Nat} (upto : N ≤ 5) : RowsStayLocalIn (code twice) {} (ms twice N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl took hst hmode hp hf hrow
    obtain ⟨reach, m₁, step, rest⟩ := took
    obtain ⟨k, lt, rfl⟩ := turn_of upto reach (.step _ _ _ (.strand st.id) step rest)
    obtain ⟨loc_, reads, _⟩ := local_rows twice k lt
    have hsrc := rowsStayLocalAt_row loc_ hst hmode hp hf hrow (by simp [step])
    exact rowSources_of_rowSourcesB hsrc (PremisesWalked.readsInputs_ctl reads hst hf hrow)
  · intro m₀ m₁ st k dest writes next reach hstep rest hst hmode
    obtain ⟨k, lt, rfl⟩ := turn_of upto reach (.step _ _ _ (.host st.id) hstep rest)
    have h1 := List.all_eq_true.mp (local_rows twice k lt).2.1 st (List.mem_of_find?_eq_some hst)
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p took hst hmode _ _ _
    obtain ⟨reach, m₁, step, rest⟩ := took
    obtain ⟨k, lt, rfl⟩ := turn_of upto reach (.step _ _ _ (.strand st.id) step rest)
    have h1 := List.all_eq_true.mp (local_rows twice k lt).2.2 st hst
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next b reads pass hst hmode _ _ _
    obtain ⟨k, lt, rfl⟩ := turn_of upto pass.1 pass.2
    have h1 := List.all_eq_true.mp (local_rows twice k lt).2.2 st hst
    simp [hmode] at h1

/-! ### What the parameters refer to -/

/-- The entry targets of the activations with a frame at both machines are the
same. -/
def stays (m m' : Machine Pt) : Bool :=
  ((m.store.roots ++ m'.store.roots).map (·.1)).all fun R => match R with
    | .binding a x => !(acts m).contains a || !(acts m').contains a || !isEntryName x ||
        decide (m'.store.root? (.binding a x) = m.store.root? (.binding a x))
    | _ => true

theorem all_stay (twice : Bool) : ∀ q < 6, ∀ q' < 6, q ≤ q' → stays (ms twice q) (ms twice q') = true := by
  cases twice <;> decide +kernel

theorem root_none {s : Store} {R : Root} (h : ∀ e ∈ s.roots, e.1 ≠ R) : s.root? R = none := by
  cases e : s.root? R with
  | none => rfl
  | some v => exact absurd rfl (h _ (StrandLocal.mem_of_root? e))

theorem entry_kept {m m' : Machine Pt} (h : stays m m' = true) {a : ActId} (ha : a ∈ acts m) (ha' : a ∈ acts m')
    (x : String) :
    m'.store.root? (.binding a (entryName x)) = m.store.root? (.binding a (entryName x)) := by
  by_cases key : Root.binding a (entryName x) ∈ (m.store.roots ++ m'.store.roots).map (·.1)
  · have one : (!(acts m).contains a || !(acts m').contains a || !isEntryName (entryName x) ||
        decide (m'.store.root? (.binding a (entryName x)) = m.store.root? (.binding a (entryName x)))) = true :=
      List.all_eq_true.mp h _ key
    rw [List.contains_iff_mem.mpr ha, List.contains_iff_mem.mpr ha', ov_isEntryName] at one
    exact of_decide_eq_true one
  · rw [root_none fun e he eq => key (List.mem_map.mpr ⟨e, List.mem_append_right _ he, eq⟩),
      root_none fun e he eq => key (List.mem_map.mpr ⟨e, List.mem_append_left _ he, eq⟩)]

/-- What each entry target selects lies in a binding that holds no reference
in the store `now`. -/
def bare (m : Machine Pt) (now : Store) : Bool := m.store.roots.all fun e => match e.1 with
  | .binding _ x => !isEntryName x || e.2.places.all fun p => match p.root with
      | .binding d y => !now.holdsReference (.binding d y)
      | _ => false
  | _ => true

theorem all_bare (twice : Bool) : ∀ q < 6, ∀ q' < 6, bare (ms twice q) (ms twice q').store = true := by
  cases twice <;> decide +kernel

theorem referent_bare {m : Machine Pt} {now : Store} (h : bare m now = true) {act : ActId} {x : String} {u : Sel}
    (hu : rootSel m.store act (.refParam x) = some u) :
    u.RootsIn fun R => now.holdsReference R = false ∧ ∃ d y, R = .binding d y := by
  obtain ⟨held, root, roots⟩ := CallProof.referent_held hu
  refine roots _ fun p hp => ?_
  have one : (!isEntryName (entryName x) || held.places.all fun p => match p.root with
      | .binding d y => !now.holdsReference (.binding d y)
      | _ => false) = true := List.all_eq_true.mp h _ (StrandLocal.mem_of_root? root)
  rw [ov_isEntryName] at one
  simp only [Bool.not_true, Bool.false_or] at one
  have two := List.all_eq_true.mp one p hp
  cases e : p.root with
  | binding d y =>
    simp only [e] at two
    exact ⟨by simpa using two, d, y, rfl⟩
  | _ => simp [e] at two

theorem references (twice : Bool) {N : Nat} (le : N ≤ 5) : ReferencesKept (code twice) {} prog real (ms twice) N where
  entries q q' act x ordered upto has has' :=
    entry_kept (all_stay twice q (by omega) q' (by omega) ordered) (acts_of has) (acts_of has') x
  referents q q' act x u hq hq' _ hu :=
    CallProof.roots_imp (referent_bare (all_bare twice q (by omega) q' (by omega)) hu) fun _ h => h.1
  members j s st g act gn k gf gb a x u begins _ at₀ node _ _ := by
    obtain ⟨_, _, _, rfl⟩ := begins_at begins
    cases (calls at₀ (head_call twice)).symm.trans node

theorem no_members (twice : Bool) : ∀ q < 6, (ms twice q).members.isEmpty = true := by
  cases twice <;> decide +kernel

theorem in_order (twice : Bool) {k : Nat} (le : k ≤ 5) : NoneTaken (ms twice k) := by
  intro y hy
  rw [List.isEmpty_iff.mp (no_members twice k (Nat.lt_succ_of_le le))] at hy
  cases hy

/-- A judge and a reading of the program's sites. It has none. -/
def judge : Judges Unit where
  separate := fun _ _ => .unproved
  obligations := fun _ => .unproved
  separateWith := fun _ _ _ => .unproved
  steps := fun _ => { form := fun _ => .ok [], derive := fun _ => .ok [] }
  basis := fun _ _ => false
  identity := fun _ _ => false
  body := fun _ _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => false
  nodes := []
  holdsHandle := fun _ => false

def reading : RunReading Pt Unit FTy where
  views := fun _ => .run []
  states := fun _ => real.states "main" 0
  loc := fun _ _ => none
  val := real.val
  targets := fun _ _ _ => none

theorem no_launch {twice : Bool} {j N : Nat} (upto : N ≤ 5) {s : StrandId} {st : Strand Pt} {g : Frame Pt} {y : StrandId}
    {key : MemberKey} (h : MemberBegins (code twice) {} (ms twice) N j s st g y key) : False := by
  have mem := h.listed
  have lt := h.lt
  rw [List.isEmpty_iff.mp (no_members twice (j + 1) (by omega))] at mem
  cases mem

/-- The execution takes no permission, so it says nothing of a run. -/
theorem runs_read (twice : Bool) {N : Nat} (le : N ≤ 5) :
    RunsRead (code twice) {} prog real judge reading (ms twice) N where
  viewed _ _ _ _ _ _ _ _ _ _ _ _ _ _ taken := by cases taken
  separates _ _ _ _ _ _ _ _ _ _ taken := by cases taken
  judged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ taken := by cases taken
  listed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins := (no_launch le begins).elim
  calls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins := (no_launch le begins).elim
  waits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins := (no_launch le begins).elim
  opens _ _ _ _ _ _ _ _ yes := by cases (show false = true from yes)
  passes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins := (no_launch le begins).elim

theorem states_held (twice : Bool) : ∀ q, q ≤ 5 → PassedStatesHeldAt (code twice) {} real (ms twice) q := by
  intro p hp q act x u le _ hu y _ h _ _
  refine ⟨fun _ => CallProof.roots_imp (referent_bare (all_bare twice q (by omega) q (by omega)) hu)
    fun R h o e => ?_, fun s fn i a v _ _ opened _ => ?_⟩
  · obtain ⟨_, d, y, e'⟩ := h
    rw [e'] at e
    cases e
  · cases (show false = true from opened)

/-! ### The paths passed stand -/

theorem argument_at {x : String} {paths : List CodePath}
    (h : fFn.boundary.argument callsDirect.args x = some (.ref paths)) :
    (x = "v" ∨ x = "w") ∧ paths = [chosen x] := by
  by_cases hv : x = "v"
  · subst hv
    cases h
    exact ⟨.inl rfl, by decide +kernel⟩
  · by_cases hw : x = "w"
    · subst hw
      cases h
      exact ⟨.inr rfl, by decide +kernel⟩
    · have none_ : fFn.boundary.argument callsDirect.args x = none := by
        simp [Boundary.argument, fFn, twiceFn, bnd, refP, List.findIdx?_cons, Ne.symm hv, Ne.symm hw]
      cases none_.symm.trans h

/-- Each path selects at the call what its parameter then refers to, and still
does in the store after the call. -/
theorem formed (twice : Bool) {x : String} (hx : x = "v" ∨ x = "w") :
    ∃ u, real.selectedAt (ms twice 1) (head (ms twice 1)) "main" 1 (chosen x) = some u ∧
      rootSel (ms twice 2).store ([], 1) (.refParam x) = some u ∧
      real.StillSelects (ms twice 1) (head (ms twice 1)) "main" 1 (ms twice 2).store (chosen x) u := by
  rcases hx with rfl | rfl
  · refine ⟨.one (slot 3), Entry.one_of ?_, Entry.one_of ?_, _, .one (slot 3), exact_of (p := chosen "v") ?_, ?_,
      ?_, Entry.one_of ?_, Sel.IsPrefix.refl _⟩ <;> cases twice <;> decide +kernel
  · refine ⟨.one (v ([], 0) "a"), Entry.one_of ?_, Entry.one_of ?_, _, .one (v ([], 0) "a"),
      exact_of (p := chosen "w") ?_, ?_, ?_, Entry.one_of ?_, Sel.IsPrefix.refl _⟩ <;>
        cases twice <;> decide +kernel

theorem entry_injective {x y : String} (h : entryName x = entryName y) : x = y := by
  have eq : ∀ z : String, entryName z = "$in" ++ z := fun z => by
    first
      | rfl
      | (simp [entryName]; done)
  rw [eq, eq] at h
  have chars := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at chars
  exact String.toList_injective (List.append_cancel_left chars)

theorem targets_of_f (twice : Bool) : ((ms twice 2).store.roots.all fun e => match e.1 with
    | .binding a n => a != ([], 1) || !isEntryName n || n == entryName "v" || n == entryName "w"
    | _ => true) = true := by
  cases twice <;> decide +kernel

theorem f_boundary : boundaryOf prog callsDirect.callee = some fFn.boundary := by
  unfold boundaryOf
  rw [show prog.fn? callsDirect.callee = some fFn from f_fn]
  rfl

theorem passed_stand (twice : Bool) (n : Machine Pt) : PassedPathsStandAt (code twice) {} prog real n := by
  intro m₀ s st g m₁ act gn k gf gb site callee begins _ at₀ node bound
  obtain ⟨rfl, rfl, rfl, rfl⟩ := begins_at begins
  obtain ⟨rfl, rfl, rfl⟩ := call_at at₀ node
  cases f_boundary.symm.trans bound
  refine ⟨⟨chosen, fun x paths arg => ?_, fun x paths arg => ?_⟩, fun x u hu => ?_⟩
  · obtain ⟨hx, rfl⟩ := argument_at arg
    obtain ⟨u, sel, root, _⟩ := formed twice hx
    exact ⟨List.mem_singleton.mpr rfl, u, u, sel, root, Sel.IsPrefix.refl _⟩
  · obtain ⟨_, _, root, still⟩ := formed twice (argument_at arg).1
    exact ⟨_, root, fun _ => still⟩
  · obtain ⟨held, root, _⟩ := CallProof.referent_held hu
    have one : ((([], 1) : ActId) != ([], 1) || !isEntryName (entryName x) || entryName x == entryName "v" ||
        entryName x == entryName "w") = true :=
      List.all_eq_true.mp (targets_of_f twice) _ (StrandLocal.mem_of_root? root)
    rw [ov_isEntryName, bne_self_eq_false] at one
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at one
    rcases one with e | e <;> obtain rfl := entry_injective e <;> exact ⟨_, rfl⟩

/-! ### The appends keep what the paths step through -/

/-- `Store.KeepsStorage`, decided: `cells` has no segments. -/
def keepsStorage (st st' : Store) (w : Place) : Bool :=
  st.keepsHandle st' w &&
  (match descriptor st w, descriptor st' w with
    | some (n, h, c), some (n', h', c') =>
      h == h' && c == c' && decide (n ≤ n') && (decide (c < n) || decide (n' ≤ c))
    | some _, none => false
    | none, _ => true) &&
  match st.get? w, st'.get? w with
    | some (.owned (.agg ..)), some (.owned (.agg ..)) => true
    | some (.owned (.agg ..)), _ => false
    | _, _ => true

theorem keeps_of {st st' : Store} {w : Place} (h : keepsStorage st st' w = true) :
    Store.KeepsStorage cells st st' w := by
  unfold keepsStorage at h
  rw [Bool.and_eq_true] at h
  obtain ⟨both, parts⟩ := h
  obtain ⟨handle, words⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨fun n hd c at_ => ?_, fun k t ps at_ => ?_, fun _ _ _ _ _ _ => rfl, fun o here => ?_⟩
  · rw [at_] at words
    cases e : descriptor st' w with
    | none =>
      rw [e] at words
      cases words
    | some d =>
      obtain ⟨n', h', c'⟩ := d
      rw [e] at words
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at words
      obtain ⟨⟨⟨rfl, rfl⟩, le⟩, cap⟩ := words
      exact ⟨n', rfl, le, fun _ => by omega⟩
  · rw [at_] at parts
    cases e : st'.get? w with
    | none =>
      rw [e] at parts
      cases parts
    | some x =>
      rw [e] at parts
      cases x with
      | owned o =>
        cases o with
        | agg k' t' ps' => exact ⟨_, _, _, rfl⟩
        | _ => cases parts
      | _ => cases parts
  · exact Store.keepsHandle_of handle here

theorem window_kept (twice : Bool) :
    ∀ q < 5, keepsStorage (ms twice q).store (ms twice (q + 1)).store (v ([], 0) "a") = true := by
  cases twice <;> decide +kernel

theorem first_step {l : Loc FTy} {step : StepR FTy} {ts ss : List (StepR FTy)} {root : SRoot}
    (h : (l.extend [step]).extend ts = .path ⟨root, ss⟩) (short : ss.length ≤ 1) : l = .path ⟨root, []⟩ := by
  cases l with
  | cover a t suffix f => cases h
  | path p =>
    obtain ⟨R, qs⟩ := p
    have e : (⟨R, (qs ++ [step]) ++ ts⟩ : RPlace FTy) = ⟨root, ss⟩ :=
      Loc.path.inj (show Loc.path ⟨R, (qs ++ [step]) ++ ts⟩ = .path ⟨root, ss⟩ from h)
    have roots : R = root := congrArg RPlace.root e
    have len : ((qs ++ [step]) ++ ts).length = ss.length := congrArg (fun p : RPlace FTy => p.steps.length) e
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    cases qs with
    | nil => rw [roots]
    | cons _ _ =>
      simp only [List.length_cons] at len
      omega

/-- The one storage a path passed steps through is the window. -/
theorem storage_at {twice : Bool} {q : Nat} {act : ActId} {w : Place}
    (h : real.ArgumentStorage (code twice) {} prog entryCall (ms twice) q act w) : w = v ([], 0) "a" := by
  rcases h with h | ⟨_, paths, _, arg, _⟩
  rotate_left
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)
  obtain ⟨j, s, st, g, gn, k, gf, gb, site, paths, a, _, begins, at₀, node, arg, mem, l, l', step, ts, res, _, _,
    through, _, sel⟩ := h
  obtain ⟨_, _, _, rfl⟩ := begins_at begins
  obtain ⟨rfl, rfl, rfl⟩ := call_at at₀ node
  have path : ∃ ss : List RStep, ss.length ≤ 1 ∧ a = loc "a" ss := by
    rcases List.mem_cons.mp arg with e | arg
    · cases e
      exact ⟨[.index "i"], Nat.le_refl _, List.mem_singleton.mp mem⟩
    · rcases List.mem_cons.mp arg with e | arg
      · cases e
        exact ⟨[], Nat.zero_le _, List.mem_singleton.mp mem⟩
      · cases arg
  obtain ⟨ss, short, rfl⟩ := path
  obtain rfl := (exact_some res).2
  have start : l' = .path ⟨.binding "a", []⟩ := by
    rcases through with h | h <;> exact first_step h (by rw [List.length_map]; exact short)
  subst start
  have sel : some (Sel.one (Place.binding (head (ms twice 1)).act "a")) = some (.one w) := sel
  rw [head_act] at sel
  cases sel
  rfl

/-- A step from a storage outside every frozen value that crosses no handle
selects nothing in one. -/
theorem step_outside {tc : TypeCells FTy} {val : Valuation} {st : Store} {w : Place} {a : StepR FTy} {u : Sel}
    (ordinary : w.root.isFrozen = false) (nd : a ≠ .deref) (nc : a ≠ .content)
    (sel : ovStep tc val st (some (.one w)) a = some u) : u.inFrozen = false :=
  (ov_step_side (sel := .one w) trivial nd nc sel).trans ordinary

theorem changes (twice : Bool) :
    ∀ q, q < 5 → StorageChangesNamedAt (code twice) {} prog real entryCall (ms twice) q := by
  intro q lt
  refine ⟨fun act w _ storage => ?_, fun act _ j s st g gn k gf gb site paths a _ begins at₀ node arg mem l u res _
    _ sel frozen => ?_, fun _ paths a arg => ?_⟩
  · obtain rfl := storage_at storage
    exact .inl fun _ _ => keeps_of (window_kept twice q lt)
  · -- Both paths passed start at `a`, and at most one step selects an element.
    obtain ⟨_, _, _, rfl⟩ := begins_at begins
    obtain ⟨rfl, rfl, rfl⟩ := call_at at₀ node
    have outside : u.inFrozen = false := by
      rcases List.mem_cons.mp arg with e | arg
      · cases e
        obtain rfl := List.mem_singleton.mp mem
        obtain rfl := (exact_some (p := loc "a" [.index "i"]) res).2
        exact step_outside (w := .binding (head (ms twice 1)).act "a") (a := placed (.index "i")) rfl
          (fun e => by cases e) (fun e => by cases e) sel
      · rcases List.mem_cons.mp arg with e | arg
        · cases e
          obtain rfl := List.mem_singleton.mp mem
          obtain rfl := (exact_some (p := loc "a") res).2
          have sel : some (Sel.one (Place.binding (head (ms twice 1)).act "a")) = some u := sel
          cases sel
          rfl
        · cases arg
    rw [outside] at frozen
    cases frozen
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)

/-! ### The positions, the answers and the references -/

theorem positions_kept (twice : Bool) (n : Machine Pt) : CoverPositionsKeptAt (code twice) {} prog real n := by
  intro s st fr fn i f b _ at_
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ s₀ st₀ g m₁ gn k gf gb site ch w cv q x ts l us _ _ at₀ node same _ compared root res resl resq
    obtain ⟨rfl, rfl, rfl⟩ := call_at at₀ node
    subst same
    rcases (node_at at_).2 with ⟨e, _, _⟩ | ⟨_, rfl, rfl⟩
    · exact absurd e (by decide +kernel)
    cases compared with
    | row e mem =>
      cases root
      have eq : ts = e.steps.map placed := steps_of res
      have whole := (exact_some resq).2
      obtain rfl := (exact_some resl).2
      have both : (ch e.root).steps.map placed ++ us = (ch e.root).steps.map placed ++
          (e.steps.map (substStep fFn.boundary callsDirect.args)).map placed := by
        rw [← List.map_append]
        exact congrArg (fun l : Loc FTy => l.known.steps) whole
      obtain rfl := List.append_cancel_left both
      subst eq
      exact Entry.positions e mem
    | read rd _ mem _ _ => exact absurd mem (no_contract_read rd)
  · intro m₀ s₀ st₀ g m₁ k w cv x ts us begins _ at₀ node
    obtain ⟨_, _, _, rfl⟩ := begins_at begins
    cases (calls at₀ (head_call twice)).symm.trans node
  · intro _ j _ w cv x ts us _ res res'
    cases (show some (Loc.path ⟨.refParam x, ts⟩) = some (.path ⟨.refParam x, us⟩) from res.symm.trans res')
    rfl

theorem states_missed (twice : Bool) (n : Machine Pt) :
    ParametersMissOpenedStatesAt (code twice) {} prog real n := by
  intro s st fr fn i f x a u v _ _ _ _ opened
  cases (show false = true from opened)

theorem states_apart (twice : Bool) (n : Machine Pt) : OpenedStatesApartAt (code twice) {} real n := by
  intro s st fr fn i a a' t t' u v _ _ opened
  exact (List.not_mem_nil (show (a, t) ∈ ([] : List (String × FTy)) from opened)).elim

theorem answered (twice : Bool) : (Query.ltLen (symIx "i") ⟨.binding "a", []⟩).holds cells (fun _ => 3)
    (ms twice 1).store (head (ms twice 1)).act = true := by
  cases twice <;> decide +kernel

theorem answers (twice : Bool) (n : Machine Pt) : AnswersHoldAt (code twice) {} real n := by
  intro s st fr fn i q run site yes
  have yes : (fn == "main" && i == 1 && q == .ltLen (symIx "i") ⟨.binding "a", []⟩) = true := yes
  rw [Bool.and_eq_true, Bool.and_eq_true] at yes
  obtain ⟨⟨name, number⟩, asked⟩ := yes
  obtain rfl := eq_of_beq name
  obtain rfl := eq_of_beq number
  obtain rfl := eq_of_beq asked
  have one : ∀ x ∈ layout, x.2 = ("main", 1) → x.1 = (0, 1) := by decide +kernel
  obtain ⟨rfl, rfl⟩ := call_turn run (one _ (siteIn_mem layout fr.point ("main", 1) site) rfl)
  exact answered twice

theorem frames_held (twice : Bool) : ∀ q < 6, ∀ y ∈ (ms twice q).strands, ∀ h ∈ y.frames,
    heldWellFormed (ms twice q).store h.act = true := by
  cases twice <;> decide +kernel

/-! ## The statement, applied -/

/-- `ArgumentsStillSelect` at each machine up to the return, `f`'s appends one
and two in one node: no premise is left. -/
theorem kept (twice : Bool) {N : Nat} (le : N ≤ 5) :
    ArgumentsStillSelectAt (code twice) {} prog real entryCall (ms twice) N :=
  CallProof.argumentsStillSelect FTy Clause Rows Pt Unit prog (code twice) real {} entryCall judge reading (ms twice) N
    accepted (realizes twice) (structural twice) (members twice) (supplied twice) consts resolved
    (fun _ _ => lawful) no_summary (values twice) (made twice) ((run_to twice).before le)
    (stay_local twice le) (references twice le) (fun _ _ taken => by cases taken) (runs_read twice le)
    (passed_stand twice _) (fun q upto => states_held twice q (Nat.le_trans upto le))
    (fun q lt => changes twice q (Nat.lt_of_lt_of_le lt le))
    (fun q upto => frames_held twice q (Nat.lt_succ_of_le (Nat.le_trans upto le)))
    (fun n _ => ⟨positions_kept twice n, states_missed twice n, states_apart twice n⟩)
    (fun n _ _ _ _ => CallProof.callsJudgedTruly (answers twice n))

/-- Whether the head frame of the one strand runs a row. -/
def live (m : Machine Pt) : Bool := m.ended.isNone && match m.strand? [] with
  | some st => st.pending.isEmpty && (match st.mode with
      | .run => true
      | _ => false) && !st.frames.isEmpty
  | none => false

theorem running {twice : Bool} {k : Nat} (h : live (ms twice k) = true) :
    ∃ st, RunningFrame (code twice) {} (ms twice k) [] st (head (ms twice k)) := by
  unfold live at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ended, h⟩ := h
  cases look : (ms twice k).strand? [] with
  | none =>
    rw [look] at h
    cases h
  | some st =>
    rw [look] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨pending, mode⟩, frames⟩ := h
    refine ⟨st, nthRoot_le (code twice) {} (Nat.zero_le k), Option.isNone_iff_eq_none.mp ended, look,
      List.isEmpty_iff.mp pending, ?_, ?_⟩
    · cases e : st.mode with
      | run => rfl
      | _ =>
        rw [e] at mode
        cases mode
    · cases e : st.frames with
      | nil =>
        rw [e] at frames
        cases frames
      | cons f rest =>
        refine ⟨rest, ?_⟩
        unfold head
        rw [look]
        show f :: rest = st.frames.head?.getD _ :: rest
        rw [e]
        rfl

/-- What the statement says here: `v` refers to `a[3]` after the appends, and
the path `main` passed for it stands in that store and selects the same. -/
theorem element_kept (twice : Bool) : ∃ ch,
    PassedPaths real (ms twice 1) (head (ms twice 1)) "main" 1 fFn.boundary callsDirect.args (ms twice 2) ([], 1) ch ∧
      rootSel (ms twice 3).store ([], 1) (.refParam "v") = some (.one (slot 3)) ∧
      real.StillSelects (ms twice 1) (head (ms twice 1)) "main" 1 (ms twice 3).store (ch "v") (.one (slot 3)) := by
  obtain ⟨st, run⟩ := running (twice := twice) (k := 3) (by cases twice <;> decide +kernel)
  obtain ⟨st₁, run₁⟩ := running (twice := twice) (k := 1) (by cases twice <;> decide +kernel)
  have act : (head (ms twice 3)).act = ([], 1) := by cases twice <;> decide +kernel
  have refers : rootSel (ms twice 3).store ([], 1) (.refParam "v") = some (.one (slot 3)) :=
    Entry.one_of (by cases twice <;> decide +kernel)
  have begins : BeginsAt (code twice) {} (ms twice 1) [] st₁ (head (ms twice 1)) (ms twice (1 + 1))
      (head (ms twice 3)).act :=
    ⟨run₁, steps twice 1 (by decide), by cases twice <;> decide +kernel, by cases twice <;> decide +kernel⟩
  have used : InUse (code twice) {} (ms twice) 3 (head (ms twice 3)).act := by
    obtain ⟨y, hy, h, hh, e⟩ := CallProof.running_has run
    exact ⟨y, hy, h, hh, by rw [e]; exact .self⟩
  have at₀ : AtNode prog real (head (ms twice 1)).point "main" 1 mainFn mainBody :=
    ⟨by rw [head_call]; rfl, main_fn, rfl⟩
  have at_ : AtNode prog real (head (ms twice 3)).point "f" 1 fFn fBody :=
    ⟨by cases twice <;> decide +kernel, f_fn, rfl⟩
  obtain ⟨_, ch, named, still⟩ := ((kept twice (N := 3) (by decide)).called _ used 3 [] st (head (ms twice 3)) "f" 1
    fFn fBody (Nat.le_refl _) run rfl at_).1 1 [] st₁ (head (ms twice 1)) "main" 1 mainFn mainBody callsDirect begins
      (by decide) at₀ rfl rfl
  rw [act] at named still
  exact ⟨ch, named, refers,
    (still false (par "v") "v" _ (by decide +kernel) rfl refers).2.2 (.inr (in_order twice (by decide)))⟩

-- The return restores the original caller with the extended window.
#guard (head (ms false 4)).point == (1, 2) && (head (ms false 4)).act == ([], 1) &&
  (head (ms false 5)).point == (0, 2) && (head (ms false 5)).act == ([], 0) &&
  descriptor (ms false 5).store (v ([], 0) "a") == some (5, 0, 6)

end ArgumentPathCases.Applied
