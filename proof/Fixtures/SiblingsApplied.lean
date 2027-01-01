import Fixtures.ArgumentsApplied
import Fixtures.Concurrency
import Fixtures.MemberEnds
import Whitefoot.LaunchViewsProof

/-!
# `SiblingsKeepArguments` applied to a program

`main` makes a window `a` of four elements and calls `h(w: &a)`. `h` launches
two members under a permission that PAR-1 gives: the call `f(x: &w[i])`, `i` 3,
whose row reads `x`, and an append to `w`. In the execution of `ms`, `f` begins
and the append comes while it is in use. Every premise of
`siblingsKeepArguments` is proved of this program at the machine after the
append, and the proved statement is applied there: `x` is still what `w[i]`
selects.

An execution may interleave the members in any order, and a premise that speaks
of every machine that leads to the last one is read off a walk over all of them
(`node`, `walked`).
-/

namespace ArgumentPathCases.SiblingsApplied

open Kernel Probe Probe.Calls Probe.Dedup Probe.CallPlaces Probe.MemberEnds
open Probe.Concurrency (takeAll)
open ArgumentPathCases.Applied (cells lawful appending appending_ends withRef_ends not_length not_reference
  keepsStorage keeps_of first_step step_outside acts acts_of stays entry_kept calm entry_injective)

/-! ## The program and its code -/

/-- What a step passes for the one parameter `x`: the reference and its entry
target. -/
def one (x : String) (p : Place) : List (String × Held) := [(x, .ref p), (entryName x, .ref p)]

def launch (p : Place) : Control Pt := .overlap [((1, 1), one "w" p), ((1, 2), one "w" p)] [] (1, 3)
def callsF (p : Place) : Control Pt := .call (2, 0) (one "x" (element p)) [] (1, 4)

def code : Rows := Rows.ofFns [
  [ fun a => .write (v a "a") (windowOf 4) (.finish (.goto (0, 1))),
    fun a => .finish (.call (1, 0) (one "w" (v a "a")) [] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "w") fun w => withRef w fun p => .finish (launch p),
    fun a => .read (v a "w") fun w => withRef w fun p => .finish (callsF p),
    fun a => .read (v a "w") fun w => withRef w fun p => appending p (.finish (.goto (1, 4))),
    fun _ => .finish (.ret []),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]]

def callH : CallSite := { callee := "h", args := [.ref [loc "a"]] }

/-- The path `h` passes to `f`. -/
def elem : CodePath := par "w" [.index "i"]
def callF : CallSite := { callee := "f", args := [.ref [elem]] }

def mainBody : BodyView FTy := inOrder [.other, .call callH 0, .ret [(.owned, .record)]]

/-- The launch goes on at the run's end, and each member at its statement. -/
def hBody : BodyView FTy :=
  { nodes := [.other, .call callF 0, .other, .ret []], statements := List.range 4, entry := 0, normalExit := 5,
    returnSink := 4, vertices := 6, succ := fun i => ([[1, 2, 3], [3], [3], [4]][i]?).getD [],
    contributes := fun i =>
      if i == 2 then [⟨true, par "w" [.measure "len"]⟩, ⟨true, par "w" [.part .next]⟩] else [] }

def fBody : BodyView FTy := inOrder [.ret []] fun i => if i == 0 then [⟨false, par "x"⟩] else []

def mainFn : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]), body := some mainBody }
def hFn : Fn FTy Clause :=
  { name := "h", boundary := bnd [refP "w"] (ent .reads "w" [] :: appends "w"), body := some hBody }
def fFn : Fn FTy Clause :=
  { name := "f", boundary := bnd [refP "x"] [ent .reads "x" []], body := some fBody }

def prog : Prog FTy Clause := [mainFn, hFn, fFn]

def layout : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((1, 0), "h", 0), ((1, 1), "h", 1),
    ((1, 2), "h", 2), ((1, 3), "h", 3), ((2, 0), "f", 0)]

def entries : List (String × Pt) := [("main", (0, 0)), ("h", (1, 0)), ("f", (2, 0))]

/-- `i` is below the length of `w`. -/
def below : Query FTy := .ltLen (symIx "i") ⟨.refParam "w", []⟩

/-- The reading: `i` is 3, and `h` has proved it below the length of `w` at the
launch and at the call. -/
def real : Realization FTy Pt :=
  { realMembers layout entries "h" [(1, 1), (1, 2)] [(1, 4)] with
    states := fun fn i =>
      { tc := cells, pr := fun q => fn == "h" && (i == 0 || i == 1) && q == below, resolve := exact, opened := [] }
    val := fun _ _ _ => 3 }

theorem main_fn : prog.fn? "main" = some mainFn := by
  first | rfl | decide +kernel
theorem h_fn : prog.fn? "h" = some hFn := by
  first | rfl | decide +kernel
theorem f_fn : prog.fn? "f" = some fFn := by
  first | rfl | decide +kernel

/-! ## How each row ends -/

section
variable {ctl : Control Pt → Prop} {out : String → Prop} {a : ActId}

theorem launch_ends (no : out "not a reference") (h : ∀ p, ctl (launch p)) :
    RowEnds ctl out (Code.rowAt code ((1, 0) : Pt) a) :=
  RowEnds.read _ _ fun _ => withRef_ends no fun p => RowEnds.finish _ (h p)

theorem call_ends (no : out "not a reference") (h : ∀ p, ctl (callsF p)) :
    RowEnds ctl out (Code.rowAt code ((1, 1) : Pt) a) :=
  RowEnds.read _ _ fun _ => withRef_ends no fun p => RowEnds.finish _ (h p)

theorem append_ends (no : out "not a reference") (len : out "not a length") (h : ctl (.goto (1, 4))) :
    RowEnds ctl out (Code.rowAt code ((1, 2) : Pt) a) :=
  RowEnds.read _ _ fun _ => withRef_ends no fun _ => appending_ends len (RowEnds.finish _ h)

end

/-- No row starts a context, and one launches a run, of two members. -/
def Plain (pt : Pt) (ctl : Control Pt) : Prop :=
  (∀ e xs d n w, ctl ≠ .start e xs d n w) ∧
    ∀ members cells next, ctl = .overlap members cells next → pt = (1, 0) ∧ members.length = 2

theorem row_plain (pt : Pt) (a : ActId) : RowEnds (Plain pt) (fun _ => True) (Code.rowAt code pt a) := by
  obtain ⟨i, j⟩ := pt
  match i, j with
  | 0, 0 => exact RowEnds.write _ _ _ (RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩)
  | 0, 1 => exact RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 0, 2 => exact RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 0, _ + 3 => exact RowEnds.outside _ trivial
  | 1, 0 =>
    refine launch_ends trivial fun p => ⟨fun _ _ _ _ _ h => (by cases h), fun ms cs n h => ?_⟩
    cases h
    exact ⟨rfl, rfl⟩
  | 1, 1 => exact call_ends trivial fun p => ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 1, 2 => exact append_ends trivial trivial ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 1, 3 => exact RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 1, 4 => exact RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 1, _ + 5 => exact RowEnds.outside _ trivial
  | 2, 0 => exact RowEnds.finish _ ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | 2, _ + 1 => exact RowEnds.outside _ trivial
  | _ + 3, _ => exact RowEnds.outside _ trivial

/-! ## Every machine an execution reaches -/

/-- The window, and the element `f` is passed. -/
def windowAt : Place := v ([], 0) "a"
def third : Place := element windowAt

/-- The frames that run a row. -/
def runs (m : Machine Pt) : List (Strand Pt × Frame Pt) :=
  if m.ended.isSome then [] else m.strands.filterMap fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, fr :: _ => some (st, fr)
    | _, _, _ => none

/-- The strand, activation and point of each. -/
def heads : List (StrandId × ActId × Pt) :=
  [([], ([], 0), (0, 0)), ([], ([], 0), (0, 1)), ([], ([], 0), (0, 2)), ([], ([], 1), (1, 0)), ([], ([], 1), (1, 3)),
    ([0], ([0], 0), (1, 1)), ([0], ([0], 0), (1, 4)), ([0], ([0], 1), (2, 0)), ([1], ([1], 0), (1, 2)),
    ([1], ([1], 0), (1, 4))]

/-- The activations a step begins, after the frame that runs it. -/
def news : List (ActId × Pt × ActId) :=
  [(([], 0), (0, 1), ([], 1)), (([], 1), (1, 0), ([0], 0)), (([], 1), (1, 0), ([1], 0)), (([0], 0), (1, 1), ([0], 1))]

/-- What each entry target holds. -/
def passes : List (ActId × String × Held) :=
  [(([], 1), entryName "w", .ref windowAt), (([0], 0), entryName "w", .ref windowAt),
    (([1], 0), entryName "w", .ref windowAt), (([0], 1), entryName "x", .ref third)]

def keys : List (StrandId × MemberKey) :=
  [([0], { origin := [], site := 0, index := 0, taken := true }),
    ([1], { origin := [], site := 0, index := 1, taken := true })]

def refs (s : Store) : Bool := s.roots.all fun e => match e.1 with
  | .binding a n => !isEntryName n || passes.contains (a, n, e.2)
  | _ => true

/-- Path `a` selects place `p` where the step that begins `act` runs, the
parameter `x` refers to it after the step, and the path selects it there. -/
def formed (m : Machine Pt) (g : Frame Pt) (m' : Machine Pt) (act : ActId) (gn : String) (k : Nat) (a : CodePath)
    (x : String) (p : Place) : Bool :=
  Entry.isOne (real.selectedAt m g gn k a) p && Entry.isOne (rootSel m'.store act (.refParam x)) p &&
    match (real.states gn k).resolve a with
    | none => false
    | some l =>
      l.heldAt (real.states gn k).tc (real.val m g) (m.store.recall m'.store g.act) g.act (real.targets m g) &&
        l.targetHeld (real.states gn k).tc (real.val m g) (m.store.recall m'.store g.act) g.act (real.targets m g) &&
        Entry.isOne
          (l.select (real.states gn k).tc (real.val m g) (m.store.recall m'.store g.act) g.act (real.targets m g)) p

def formedAt (pt : Pt) (m : Machine Pt) (g : Frame Pt) (m' : Machine Pt) (act : ActId) : Bool :=
  if pt = (0, 1) then formed m g m' act "main" 1 (loc "a") "w" windowAt
  else if pt = (1, 1) then formed m g m' act "h" 1 elem "x" third else true

/-- What the rows at the launch and at the two calls take of the store. -/
def takes (pt : Pt) (m : Machine Pt) (fr : Frame Pt) : Bool :=
  if pt = (0, 1) then real.placesAt m fr "main" 1 (loc "a") == [windowAt]
  else if pt = (1, 0) then below.holds cells (fun _ => 3) m.store fr.act
  else if pt = (1, 1) then
    below.holds cells (fun _ => 3) m.store fr.act && real.placesAt m fr "h" 1 elem == [third] &&
      m.store.get? (v fr.act "w") == some (.ref windowAt)
  else true

/-- What holds of every machine an execution reaches. -/
def node (m : Machine Pt) : Bool :=
  ((runs m).all fun x => heads.contains (x.1.id, x.2.act, x.2.point) && x.1.redirect.isEmpty &&
    takes x.2.point m x.2 && (stepBy code takeAll m x.1.id).all fun m' => (acts m').all fun a =>
      (acts m).contains a || (news.contains (x.2.act, x.2.point, a) && formedAt x.2.point m x.2 m' a)) &&
  refs m.store && (m.members.all fun x => keys.contains x) && !m.store.holdsReference (.binding ([], 0) "a") &&
  (m.strands.all fun y => y.frames.all fun h => heldWellFormed m.store h.act) &&
  rowsStayLocalAt code takeAll m && readsNoInput code m && calm m

theorem walked :
    walk code takeAll node (fun _ _ => ()) (fun _ m => m.ended.isSome) 30 () (Machine.start code) = true := by
  decide +kernel

theorem at_all {m : Machine Pt} (h : Reaches code takeAll (Machine.start code) m) : node m = true :=
  walk_reaches walked h

structure Facts (m : Machine Pt) : Prop where
  run : ∀ x ∈ runs m, (heads.contains (x.1.id, x.2.act, x.2.point) && x.1.redirect.isEmpty &&
    takes x.2.point m x.2 && (stepBy code takeAll m x.1.id).all fun m' => (acts m').all fun a =>
      (acts m).contains a || (news.contains (x.2.act, x.2.point, a) && formedAt x.2.point m x.2 m' a)) = true
  refs : refs m.store = true
  members : ∀ x ∈ m.members, x ∈ keys
  bare : m.store.holdsReference (.binding ([], 0) "a") = false
  held : ∀ y ∈ m.strands, ∀ h ∈ y.frames, heldWellFormed m.store h.act = true
  stay : rowsStayLocalAt code takeAll m = true
  inputs : readsNoInput code m = true
  calm : calm m = true

theorem facts {m : Machine Pt} (h : Reaches code takeAll (Machine.start code) m) : Facts m := by
  have all := at_all h
  unfold node at all
  simp only [Bool.and_eq_true] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨run, refs⟩, members⟩, bare⟩, held⟩, stay⟩, inputs⟩, calm⟩ := all
  exact ⟨fun x mem => List.all_eq_true.mp run x mem, refs,
    fun x mem => List.contains_iff_mem.mp (List.all_eq_true.mp members x mem), by simpa using bare,
    fun y hy h hh => List.all_eq_true.mp (List.all_eq_true.mp held y hy) h hh, stay, inputs, calm⟩

/-- What the walk shows of a running frame. -/
structure Row (m : Machine Pt) (s : StrandId) (st : Strand Pt) (fr : Frame Pt) : Prop where
  head : (s, fr.act, fr.point) ∈ heads
  plain : st.reach.redirect = []
  takes : takes fr.point m fr = true
  steps : ∀ m', stepBy code takeAll m s = some m' → ∀ a ∈ acts m', a ∉ acts m →
    (fr.act, fr.point, a) ∈ news ∧ formedAt fr.point m fr m' a = true

theorem running {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt}
    (h : RunningFrame code takeAll m s st fr) : Row m s st fr := by
  obtain ⟨reach, ended, look, pending, mode, rest, frames⟩ := h
  have name : st.id = s := eq_of_beq (List.find?_some (p := fun x : Strand Pt => x.id == s) look)
  have mem : (st, fr) ∈ runs m := by
    unfold runs
    rw [ended]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_filterMap.mpr ⟨st, List.mem_of_find?_eq_some look, by simp only [pending, mode, frames]⟩
  have all := (facts reach).run _ mem
  simp only [Bool.and_eq_true] at all
  obtain ⟨⟨⟨head, plain⟩, takes⟩, steps⟩ := all
  subst name
  have steps : ((stepBy code takeAll m st.id).all fun m' => (acts m').all fun a => (acts m).contains a ||
      (news.contains (fr.act, fr.point, a) && formedAt fr.point m fr m' a)) = true := steps
  refine ⟨List.contains_iff_mem.mp head, by rw [reach_redirect]; exact List.isEmpty_iff.mp plain, takes,
    fun m' step a ha no => ?_⟩
  rw [step] at steps
  have one := List.all_eq_true.mp (show ((acts m').all _) = true from steps) a ha
  rcases Bool.or_eq_true_iff.mp one with old | new
  · exact absurd (List.contains_iff_mem.mp old) no
  · obtain ⟨mem, form⟩ := Bool.and_eq_true_iff.mp new
    exact ⟨List.contains_iff_mem.mp mem, form⟩

/-- The three steps that begin an activation: the two calls and the launch. -/
theorem begins_at {m₀ m₁ : Machine Pt} {s : StrandId} {st : Strand Pt} {g : Frame Pt} {act : ActId}
    (h : BeginsAt code takeAll m₀ s st g m₁ act) :
    (g.act = ([], 0) ∧ g.point = (0, 1) ∧ act = ([], 1) ∧ formed m₀ g m₁ act "main" 1 (loc "a") "w" windowAt = true) ∨
      (g.act = ([], 1) ∧ g.point = (1, 0) ∧ (act = ([0], 0) ∨ act = ([1], 0))) ∨
      (g.act = ([0], 0) ∧ g.point = (1, 1) ∧ act = ([0], 1) ∧ formed m₀ g m₁ act "h" 1 elem "x" third = true) := by
  obtain ⟨mem, form⟩ := (running h.running).steps m₁ h.step act (acts_of h.begun) fun old => by
    obtain ⟨y, hy, old⟩ := List.mem_flatMap.mp old
    obtain ⟨f, hf, e⟩ := List.mem_map.mp old
    exact h.fresh y hy f hf e
  unfold news at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨a, pt, e⟩ | ⟨a, pt, e⟩ | ⟨a, pt, e⟩ | ⟨a, pt, e⟩
  · rw [pt] at form
    exact .inl ⟨a, pt, e, form⟩
  · exact .inr (.inl ⟨a, pt, .inl e⟩)
  · exact .inr (.inl ⟨a, pt, .inr e⟩)
  · rw [pt] at form
    exact .inr (.inr ⟨a, pt, e, form⟩)

theorem pass_eq {act a : ActId} {x n : String} {p q : Place} {ks : List Place}
    (e : (act, entryName x, Held.ref p ks) = (a, entryName n, Held.ref q)) :
    act = a ∧ x = n ∧ Sel.one p = .one q := by
  obtain ⟨first, rest⟩ := Prod.mk.inj e
  obtain ⟨name, held⟩ := Prod.mk.inj rest
  exact ⟨first, entry_injective name, congrArg Sel.one (Held.ref.inj held).1⟩

/-- What each parameter refers to. -/
theorem refers {s : Store} (h : refs s = true) {act : ActId} {x : String} {u : Sel}
    (hu : rootSel s act (.refParam x) = some u) :
    ((act = ([], 1) ∨ act = ([0], 0) ∨ act = ([1], 0)) ∧ x = "w" ∧ u = .one windowAt) ∨
      (act = ([0], 1) ∧ x = "x" ∧ u = .one third) := by
  have held : ∀ y, s.root? (.binding act (entryName x)) = some y → (act, entryName x, y) ∈ passes := by
    intro y look
    have one : (!isEntryName (entryName x) || passes.contains (act, entryName x, y)) = true :=
      List.all_eq_true.mp h _ (StrandLocal.mem_of_root? look)
    rw [ov_isEntryName] at one
    exact List.contains_iff_mem.mp one
  simp only [rootSel] at hu
  split at hu
  · rename_i p ks look
    have mem := held _ look
    cases hu
    unfold passes at mem
    rcases List.mem_cons.mp mem with e | mem
    · exact .inl ⟨.inl (pass_eq e).1, (pass_eq e).2⟩
    rcases List.mem_cons.mp mem with e | mem
    · exact .inl ⟨.inr (.inl (pass_eq e).1), (pass_eq e).2⟩
    rcases List.mem_cons.mp mem with e | mem
    · exact .inl ⟨.inr (.inr (pass_eq e).1), (pass_eq e).2⟩
    · exact .inr (pass_eq (List.mem_singleton.mp mem))
  · rename_i b es ks look
    exact absurd (held _ look) (by simp [passes])
  · cases hu

theorem one_roots {p : Place} {ok : Root → Prop} (h : ok p.root) : (Sel.one p).RootsIn ok :=
  ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact h, fun b hb => by cases hb⟩

theorem referent_root {s : Store} (h : refs s = true) {act : ActId} {x : String} {u : Sel}
    (hu : rootSel s act (.refParam x) = some u) : u.RootsIn fun R => R = .binding ([], 0) "a" := by
  rcases refers h hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact one_roots rfl

theorem recall_refs {before now : Store} (h : refs before = true) (h' : refs now = true) (act : ActId) :
    refs (before.recall now act) = true := by
  refine List.all_eq_true.mpr fun e mem => ?_
  have mem : e ∈ (now.roots.filter fun e => !before.recalls now act e.1) ++
      before.roots.filter fun e => before.recalls now act e.1 := mem
  rcases List.mem_append.mp mem with here | there
  · exact List.all_eq_true.mp h' e (List.mem_filter.mp here).1
  · exact List.all_eq_true.mp h e (List.mem_filter.mp there).1

/-! ## The nodes -/

theorem at_point {pt : Pt} {fn fn₀ : String} {i i₀ : Nat} {f f₀ : Fn FTy Clause} {b b₀ : BodyView FTy}
    (h : AtNode prog real pt fn i f b) (site : siteIn layout pt = some (fn₀, i₀)) (hf : prog.fn? fn₀ = some f₀)
    (hb : f₀.body = some b₀) : fn = fn₀ ∧ i = i₀ ∧ f = f₀ ∧ b = b₀ := by
  cases (show some (fn₀, i₀) = some (fn, i) from site.symm.trans h.site)
  cases hf.symm.trans h.fn
  cases hb.symm.trans h.body
  exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {pt : Pt} {fn : String} {i : Nat} {f : Fn FTy Clause} {b : BodyView FTy}

theorem at_main (h : AtNode prog real pt fn i f b) (e : pt = (0, 1)) :
    fn = "main" ∧ i = 1 ∧ f = mainFn ∧ b = mainBody := at_point h (by rw [e]; rfl) main_fn rfl
theorem at_launch (h : AtNode prog real pt fn i f b) (e : pt = (1, 0)) :
    fn = "h" ∧ i = 0 ∧ f = hFn ∧ b = hBody := at_point h (by rw [e]; rfl) h_fn rfl
theorem at_call (h : AtNode prog real pt fn i f b) (e : pt = (1, 1)) :
    fn = "h" ∧ i = 1 ∧ f = hFn ∧ b = hBody := at_point h (by rw [e]; rfl) h_fn rfl
theorem at_append (h : AtNode prog real pt fn i f b) (e : pt = (1, 2)) :
    fn = "h" ∧ i = 2 ∧ f = hFn ∧ b = hBody := at_point h (by rw [e]; rfl) h_fn rfl

end

theorem h_boundary : boundaryOf prog callH.callee = some hFn.boundary := by
  unfold boundaryOf
  rw [show prog.fn? callH.callee = some hFn from h_fn]
  rfl
theorem f_boundary : boundaryOf prog callF.callee = some fFn.boundary := by
  unfold boundaryOf
  rw [show prog.fn? callF.callee = some fFn from f_fn]
  rfl

theorem argument_h {x : String} {paths : List CodePath}
    (h : hFn.boundary.argument callH.args x = some (.ref paths)) : x = "w" ∧ paths = [loc "a"] := by
  by_cases e : x = "w"
  · subst e
    cases h
    exact ⟨rfl, rfl⟩
  · have none_ : hFn.boundary.argument callH.args x = none := by
      simp [Boundary.argument, hFn, bnd, refP, List.findIdx?_cons, Ne.symm e]
    cases none_.symm.trans h

theorem argument_f {x : String} {paths : List CodePath}
    (h : fFn.boundary.argument callF.args x = some (.ref paths)) : x = "x" ∧ paths = [elem] := by
  by_cases e : x = "x"
  · subst e
    cases h
    exact ⟨rfl, rfl⟩
  · have none_ : fFn.boundary.argument callF.args x = none := by
      simp [Boundary.argument, fFn, bnd, refP, List.findIdx?_cons, Ne.symm e]
    cases none_.symm.trans h

/-! ## The premises of the program -/

theorem accepted : Accepted prog real.states := by
  have all : (prog.all fun f => (fnCheck prog (real.states f.name) f).isNone) = true := by decide +kernel
  exact fun f mem => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all f mem)

/-- A call with one reference argument passes the place its path names. -/
theorem one_arg {places : CodePath → List Place} {site : CallSite} {callee : Fn FTy Clause} {x : String}
    {a : CodePath} {p : Place} (hg : prog.fn? site.callee = some callee) (hx : callee.boundary.params = [refP x])
    (ha : site.args = [.ref [a]]) (at_ : places a = [p]) : RefArgsRealized prog places site (one x p) := by
  refine ⟨by rw [ha]; exact Nat.succ_le_succ (Nat.zero_le _), fun k paths h arg given => ?_⟩
  rw [ha] at arg
  match k with
  | 0 =>
    cases (show some (CallArg.ref [a]) = some (.ref paths) from arg)
    cases (show some (Held.ref p) = some h from given)
    refine ⟨⟨a, List.mem_singleton.mpr rfl, by rw [at_]; rfl⟩, fun g q hg' hq => ?_⟩
    cases hg.symm.trans hg'
    rw [hx] at hq
    cases (show some (refP x) = some q from hq)
    exact .tail _ (.head _)
  | k + 1 => cases (show (none : Option CallArg) = some (.ref paths) from arg)

theorem destinations : DestinationsRealized code takeAll prog real := by
  refine destinations_by_site code takeAll prog real layout (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact dest_site main_fn rfl (dest_rows fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · intro m s st fr f b store evs ctl run pt hf hb hx
    cases main_fn.symm.trans hf
    cases (show some mainBody = some b from hb)
    have row := running run
    have heads_main : ∀ x ∈ heads, x.2.2 = (0, 1) → x.2.1 = ([], 0) := by decide +kernel
    have act : fr.act = ([], 0) := heads_main _ row.head pt
    have at_ := row.takes
    rw [pt] at at_
    have at_ : (real.placesAt m fr "main" 1 (loc "a") == [windowAt]) = true := at_
    obtain rfl := exec_finish hx
    show ResultsTo _ _ [] [] ∧ RefArgsRealized prog (real.placesAt m fr "main" 1) callH (one "w" (v fr.act "a"))
    rw [act]
    exact ⟨resultsTo_nil (fun _ h => by cases h), one_arg h_fn rfl rfl (eq_of_beq at_)⟩
  · exact dest_site main_fn rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))
  · exact dest_site h_fn rfl (dest_rows fun _ _ => launch_ends trivial fun _ => by exact trivial)
  · intro m s st fr f b store evs ctl run pt hf hb hx
    cases h_fn.symm.trans hf
    cases (show some hBody = some b from hb)
    have row := running run
    have at_ := row.takes
    rw [pt] at at_
    have at_ : (below.holds cells (fun _ => 3) m.store fr.act && real.placesAt m fr "h" 1 elem == [third] &&
      m.store.get? (v fr.act "w") == some (.ref windowAt)) = true := at_
    simp only [Bool.and_eq_true] at at_
    obtain ⟨⟨_, places⟩, holds⟩ := at_
    obtain ⟨y, _, got, hx⟩ := exec_read (p := v fr.act "w")
      (k := fun w => withRef w fun p => .finish (callsF p)) row.plain hx
    cases (eq_of_beq holds).symm.trans got
    obtain rfl := exec_finish (c₀ := callsF windowAt) hx
    show ResultsTo _ _ [] [] ∧ RefArgsRealized prog (real.placesAt m fr "h" 1) callF (one "x" third)
    exact ⟨resultsTo_nil (fun _ h => by cases h), one_arg f_fn rfl rfl (eq_of_beq places)⟩
  · exact dest_site h_fn rfl (dest_rows fun _ _ => append_ends trivial trivial (by exact trivial))
  · exact dest_site h_fn rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))
  · exact dest_site f_fn rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))

theorem realizes : RealizesCalls code takeAll prog real := by
  refine realizesCalls_of code takeAll prog real layout (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    destinations
  · exact site_at main_fn rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at main_fn rfl fun act => node_source (by decide) (by decide) rfl h_fn rfl
      (RowEnds.finish _ (sourceCallEnds_call real hFn callH (1, 0) (one "w" (v act "a")) [] (0, 2) rfl rfl rfl))
  · exact site_at main_fn rfl fun _ => node_retValue (by decide) (by decide) rfl (statusOwned 0) rfl rfl
  · exact site_at h_fn rfl fun _ => node_other (by decide) (by decide) rfl
      (launch_ends not_reference fun _ => by exact trivial)
  · exact site_at h_fn rfl fun _ => node_source (by decide) (by decide) rfl f_fn rfl
      (call_ends not_reference fun p =>
        sourceCallEnds_call real fFn callF (2, 0) (one "x" (element p)) [] (1, 4) rfl rfl rfl)
  · exact site_at h_fn rfl fun _ => node_other (by decide) (by decide) rfl
      (append_ends not_reference not_length (by exact trivial))
  · exact site_at h_fn rfl fun _ => node_ret (by decide) (by decide) rfl (fun k => k []) retAll rfl
      (fun _ => ReachesWith.here [] rfl) (fun rs _ => .inl (returnsHeld_retAll rs))
  · exact site_at f_fn rfl fun _ => node_ret (by decide) (by decide) rfl (fun k => k []) retAll rfl
      (fun _ => ReachesWith.here [] rfl) (fun rs _ => .inl (returnsHeld_retAll rs))

theorem structural : ControlCellsStructural code prog real := by
  refine structural_of code prog real layout (fun _ => rfl) ⟨"main", mainFn, mainBody, main_fn, rfl, rfl, rfl⟩
    (entries_of (prog := prog) (l := layout) (es := entries) (by decide +kernel))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide +kernel)
  · exact structural_at main_fn rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl rfl (by decide +kernel)))
  · exact structural_at main_fn rfl fun _ => RowEnds.finish _
      (structural_next (0, 2) 2 rfl rfl rfl (by decide +kernel))
  · exact structural_at main_fn rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at h_fn rfl fun _ => launch_ends trivial fun _ =>
      structural_run [(1, 1), (1, 2)] (1, 3) 3 rfl rfl rfl (by decide +kernel) fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl ⟨1, rfl, by decide +kernel⟩
        · exact .inl ⟨2, rfl, by decide +kernel⟩
  · exact structural_at h_fn rfl fun _ => call_ends trivial fun _ => structural_toEnd (1, 4) rfl rfl rfl
  · exact structural_at h_fn rfl fun _ => append_ends trivial trivial (structural_toEnd (1, 4) rfl rfl rfl)
  · exact structural_at h_fn rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at f_fn rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)

theorem members_at :
    MembersRealized code prog (realMembers layout entries "h" [(1, 1), (1, 2)] [(1, 4)]) := by
  refine members_of ?_ ?_ (by decide +kernel) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro pt h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro pt h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · exact fun _ => RowEnds.write _ _ _ (RowEnds.finish _ (memberCtl_out (0, 1) rfl rfl rfl ⟨rfl, rfl⟩))
  · exact fun _ => RowEnds.finish _ (memberCtl_out (0, 2) rfl rfl rfl ⟨rfl, rfl⟩)
  · exact fun _ => RowEnds.finish _ (memberCtl_end rfl rfl rfl)
  · exact fun _ => launch_ends trivial fun _ => memberCtl_run [(1, 1), (1, 2)] (1, 3) rfl rfl rfl (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact .inl rfl) ⟨rfl, rfl⟩
  · exact fun _ => call_ends trivial fun _ => memberCtl_in (1, 4) rfl rfl rfl rfl (.inr rfl)
  · exact fun _ => append_ends trivial trivial (memberCtl_in (1, 4) rfl rfl rfl rfl (.inr rfl))
  · exact fun _ => RowEnds.finish _ (memberCtl_end rfl rfl rfl)
  · exact fun _ => RowEnds.finish _ (memberCtl_end rfl rfl rfl)

theorem members : MembersRealized code prog real := members_at

theorem supplied : SuppliedCodeConfined code prog real :=
  ⟨fun _ h => (h rfl).elim, (noSupplied code prog layout (entryIn entries) (by decide +kernel)).2⟩

theorem consts : ConstArgsUnwritten prog :=
  show constArgsUnwritten prog = true by decide +kernel

theorem resolved : PathsResolveByStep prog real := by
  have h := resolves (prog := prog) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => 3)
  exact ⟨fun _ _ _ _ => rfl, h.rooted, h.resolved, h.appended, h.cut, h.covers, h.own, h.call, h.called, h.passed,
    h.opened, h.selfTail, trivialProjection (by decide +kernel) _⟩

theorem no_summary : ∀ f ∈ prog, f.boundary.NamesNoSummary := by
  intro f mem
  unfold prog at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem values : StartArgsAreValues (P := Pt) code :=
  fun pt act _ _ _ _ _ _ _ _ _ h => ((RowEnds.exec (row_plain pt act) h).1 _ _ _ _ _ rfl).elim

/-- `main` takes no argument, so the call that starts it passes none. -/
def entryCall : EntryCall FTy where
  site := { callee := "main", args := [] }
  state := { real.states "main" 0 with pr := fun _ => false }
  val := fun _ => 3
  act := ([], 0)
  passed := fun _ => loc "a"

theorem made : EntryCallMade code prog real entryCall := by
  intro fn f b j at_
  obtain ⟨rfl, _, rfl, rfl⟩ := at_point at_ (rfl : siteIn layout (0, 0) = some ("main", 0)) main_fn rfl
  have none_ : ∀ {w : Bool} {cv : CodePath}, (w, cv) ∈ comparedCovers mainFn.boundary → False :=
    fun {w cv} mem => by cases (show (w, cv) ∈ ([] : List (Bool × CodePath)) from mem)
  exact {
    judged := Option.isNone_iff_eq_none.mp (by decide +kernel)
    answers := fun q yes => by cases (show false = true from yes)
    chosen := fun y paths given => by cases (show (none : Option CallArg) = some (.ref paths) from given)
    selects := ⟨by decide +kernel, fun _ _ _ _ mem => (none_ mem).elim⟩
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

/-! ## The execution -/

/-- The strand that takes each step. Member `[0]` calls `f` in step 3, and
member `[1]` appends in step 4. -/
def who : Nat → StrandId
  | 3 => [0]
  | 4 => [1]
  | _ => []

def ms : Nat → Machine Pt
  | 0 => Machine.start code
  | k + 1 => (stepBy code takeAll (ms k) (who k)).getD (ms k)

theorem steps_on : ∀ k < 5, (stepBy code takeAll (ms k) (who k)).isSome = true := by decide +kernel

theorem steps {k : Nat} (lt : k < 5) : stepAt code takeAll (ms k) (.strand (who k)) = some (ms (k + 1)) := by
  obtain ⟨m, step⟩ := Option.isSome_iff_exists.mp (steps_on k lt)
  have next : ms (k + 1) = m := by
    show (stepBy code takeAll (ms k) (who k)).getD (ms k) = m
    rw [step]
    rfl
  rw [next]
  exact step

theorem run_to : RunTo code takeAll ms 5 := ⟨rfl, fun _ lt => ⟨_, steps lt⟩⟩

theorem reached : ∀ {k : Nat}, k ≤ 5 → Reaches code takeAll (Machine.start code) (ms k)
  | 0, _ => .refl _
  | k + 1, le => Lineage.append (reached (by omega)) (.step _ _ _ _ (steps (by omega)) (.refl _))

/-! ## The premises of the run -/

theorem stay_local (m : Machine Pt) : RowsStayLocalIn code takeAll m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl took hst hmode hp hf hrow
    obtain ⟨reach, m₁, step, _⟩ := took
    have here := facts reach
    have hsrc := rowsStayLocalAt_row here.stay hst hmode hp hf hrow (by simp [step])
    exact rowSources_of_rowSourcesB hsrc (PremisesWalked.readsInputs_ctl here.inputs hst hf hrow)
  · intro m₀ m₁ st k dest writes next reach _ _ hst hmode
    have h1 := List.all_eq_true.mp (facts reach).inputs st (List.mem_of_find?_eq_some hst)
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p took hst hmode _ _ _
    have h1 := List.all_eq_true.mp (facts took.1).calm st hst
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next b reads pass hst hmode _ _ _
    have h1 := List.all_eq_true.mp (facts pass.1).calm st hst
    simp [hmode] at h1

theorem all_stay : ∀ q < 6, ∀ q' < 6, q ≤ q' → stays (ms q) (ms q') = true := by decide +kernel

theorem references : ReferencesKept code takeAll prog real ms 5 where
  entries q q' act x le upto has has' :=
    entry_kept (all_stay q (by omega) q' (by omega) le) (acts_of has) (acts_of has') x
  referents q q' act x u hq hq' _ hu :=
    CallProof.roots_imp (referent_root (facts (reached hq)).refs hu) fun _ e => by
      rw [e]
      exact (facts (reached hq')).bare
  members j s st g act gn k gf gb owner x u begins lt at₀ node owns hu := by
    obtain ⟨_, _, f, _, mine, saved⟩ := owns
    obtain rfl : act = owner := mine.symm.trans saved
    rcases begins_at begins with ⟨_, pt, _⟩ | ⟨a, pt, e⟩ | ⟨_, pt, _⟩
    · obtain ⟨_, rfl, _, rfl⟩ := at_main at₀ pt
      cases node
    · have three : ∀ j < 5, (ms j).strands.all (fun y => y.frames.all fun h => h.act != ([], 1) ||
          Entry.isOne (rootSel (ms j).store ([], 1) (.refParam "w")) windowAt) = true := by decide +kernel
      obtain ⟨y, hy, h, hh, e'⟩ := CallProof.running_has begins.running
      have one : (h.act != ([], 1) || Entry.isOne (rootSel (ms j).store ([], 1) (.refParam "w")) windowAt) = true :=
        List.all_eq_true.mp (List.all_eq_true.mp (three j lt) y hy) h hh
      rw [e', a, bne_self_eq_false, Bool.false_or] at one
      rcases refers (facts (reached (by omega : j + 1 ≤ 5))).refs hu with ⟨_, rfl, rfl⟩ | ⟨e'', _, _⟩
      · show rootSel (ms j).store g.act _ = _
        rw [a]
        exact Entry.one_of one
      · rcases e with e | e <;> exact absurd (e.symm.trans e'') (by decide)
    · obtain ⟨_, rfl, _, rfl⟩ := at_call at₀ pt
      cases node

theorem states_held : ∀ q, q ≤ 5 → PassedStatesHeldAt code takeAll real ms q := by
  intro p _ q act x u le _ hu y _ h _ _
  refine ⟨fun _ => CallProof.roots_imp (referent_root (facts (reached (by omega))).refs hu) fun R e o e' => ?_,
    fun s fn i a v _ _ opened _ => ?_⟩
  · rw [e] at e'
    cases e'
  · cases (show false = true from opened)

/-! ### The judgment of the run -/

/-- The accesses of the two members, as PAR-1 lists them. -/
def callMember : Member CodePath := { accesses := [{ use := .read, place := some elem }] }
def appendMember : Member CodePath :=
  { accesses := [{ use := .write, place := some (par "w" [.measure "len"]) },
      { use := .write, place := some (par "w" [.part .next]) }] }

/-- The state at the launch, with the answers of `h`'s row. -/
def launchState : OverlapAt FTy := (real.states "h" 0).withRow hFn.boundary

def launchReading : RunReading Pt CodePath FTy where
  views := fun pt => if pt = (1, 0) then .run [callMember, appendMember] else .run []
  states := fun _ => launchState
  loc := fun _ q => exact q
  val := real.val
  targets := real.targets

/-- OWN-7's judgment of what two paths resolve to at the launch. -/
def apart : Option (Loc FTy) → Option (Loc FTy) → Derived
  | some l, some l' => if judgeLoc launchState.tc launchState.pr l l' = .disjoint then .proved else .unproved
  | _, _ => .unproved

def judge : Judges CodePath where
  separate := fun p q => apart (exact p) (exact q)
  obligations := fun _ => .proved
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

theorem permits (pt : Pt) : (launchReading.views pt).permits judge = true := by
  show (if pt = (1, 0) then SiteView.run [callMember, appendMember] else .run []).permits judge = true
  split <;> decide +kernel

theorem permitted : PermittedChoice judge (viewsAt code launchReading.views (ms 5)) takeAll :=
  LaunchViews.permittedChoice_viewsAt (fun _ _ f _ _ _ _ _ _ => permits f.point) (reached (Nat.le_refl _))

theorem separates (pt : Pt) : launchReading.SeparatesAt judge pt := by
  rintro l l' ⟨_, _, p, q, _, _, _, sep, hl, hl'⟩
  have hl : exact p = some l := hl
  have hl' : exact q = some l' := hl'
  have sep : apart (exact p) (exact q) = .proved := sep
  rw [hl, hl'] at sep
  have sep : (if judgeLoc launchState.tc launchState.pr l l' = .disjoint then Derived.proved else .unproved) =
      .proved := sep
  split at sep
  · rename_i yes
    exact yes
  · cases sep

theorem answers (n : Machine Pt) : AnswersHoldAt code takeAll real n := by
  intro s st fr fn i q run site yes
  have yes : (fn == "h" && (i == 0 || i == 1) && q == below) = true := yes
  rw [Bool.and_eq_true, Bool.and_eq_true] at yes
  obtain ⟨⟨name, number⟩, asked⟩ := yes
  obtain rfl := eq_of_beq name
  obtain rfl := eq_of_beq asked
  have two : ∀ x ∈ layout, x.2.1 = "h" → (x.2.2 == 0 || x.2.2 == 1) = true → x.1 = (1, 0) ∨ x.1 = (1, 1) := by
    decide +kernel
  have at_ := (running run).takes
  rcases two _ (siteIn_mem layout fr.point ("h", i) site) rfl number with e | e
  · have e : fr.point = (1, 0) := e
    rw [e] at at_
    exact at_
  · have e : fr.point = (1, 1) := e
    rw [e] at at_
    have at_ : (below.holds cells (fun _ => 3) n.store fr.act && real.placesAt n fr "h" 1 elem == [third] &&
      n.store.get? (v fr.act "w") == some (.ref windowAt)) = true := at_
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp at_).1).1

/-- The launch is at one point and makes two members. -/
theorem launch_at {m : Machine Pt} {st : Strand Pt} {g : Frame Pt} {members : List (Pt × List (String × Held))}
    {cells : List Cell} {next : Pt} (site : AtSite code m st g members cells next) :
    g.point = (1, 0) ∧ members.length = 2 := by
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  exact (RowEnds.exec (row_plain g.point g.act) row).2 _ _ _ rfl

theorem member_at {j : Nat} {s : StrandId} {st : Strand Pt} {g : Frame Pt} {y : StrandId} {key : MemberKey}
    (h : MemberBegins code takeAll ms 5 j s st g y key) :
    g.point = (1, 0) ∧ ((y = [0] ∧ key.index = 0) ∨ (y = [1] ∧ key.index = 1)) := by
  have lt := h.lt
  have named : ∀ x ∈ keys, (x.1 = [0] ∧ x.2.index = 0) ∨ (x.1 = [1] ∧ x.2.index = 1) := by decide +kernel
  have which := named _ ((facts (reached (by omega : j + 1 ≤ 5))).members _ h.listed)
  refine ⟨?_, which⟩
  rcases begins_at h.begins with ⟨_, _, e, _⟩ | ⟨_, pt, _⟩ | ⟨_, _, e, _⟩
  · cases (Prod.mk.inj e).2
  · exact pt
  · cases (Prod.mk.inj e).2

theorem call_contributes : nodeContributes prog hBody 1 = [⟨false, elem⟩] := by
  first | rfl | decide +kernel
theorem append_contributes : nodeContributes prog hBody 2 =
    [⟨true, par "w" [.measure "len"]⟩, ⟨true, par "w" [.part .next]⟩] := by
  first | rfl | decide +kernel

theorem reads_self {p : CodePath} {l : Loc FTy} (h : exact p = some l) (tg tg' : Nat × String → Option Sel) :
    l.ReadsAs (fun _ => 3) (fun _ => 3) tg tg' l := by
  rw [(exact_some h).2]
  exact ⟨rfl, rfl, rfl⟩

theorem listed : MembersListedAt code takeAll prog real launchReading ms 5 := by
  intro j t s₀ s st₀ st g fr y key fn i f b x z l begins _ _ run act at_ mem _ res
  have res : exact x.path = some l := res
  obtain ⟨pt, which⟩ := member_at begins
  have head := (running run).head
  have ends (e : fr.point = (1, 4)) : False := by
    have site : siteIn layout fr.point = some (fn, i) := at_.site
    rw [e] at site
    cases site
  rcases which with ⟨rfl, index⟩ | ⟨rfl, index⟩
  · have two : ∀ x ∈ heads, x.2.1 = ([0], 0) → x.2.2 = (1, 1) ∨ x.2.2 = (1, 4) := by decide +kernel
    rcases two _ head act with e | e
    · obtain ⟨_, rfl, _, rfl⟩ := at_call at_ e
      rw [call_contributes] at mem
      obtain rfl := List.mem_singleton.mp mem
      have view : ((launchReading.views g.point).member key.index).accesses =
          [{ use := .read, place := some elem }] := by
        rw [pt, index]
        rfl
      rw [view]
      exact ⟨_, .head _, elem, l, rfl, rfl, fun no => (by cases no), rfl, res, reads_self (p := elem) res _ _⟩
    · exact (ends e).elim
  · have two : ∀ x ∈ heads, x.2.1 = ([1], 0) → x.2.2 = (1, 2) ∨ x.2.2 = (1, 4) := by decide +kernel
    rcases two _ head act with e | e
    · obtain ⟨_, rfl, _, rfl⟩ := at_append at_ e
      rw [append_contributes] at mem
      have view : ((launchReading.views g.point).member key.index).accesses = appendMember.accesses := by
        rw [pt, index]
        rfl
      rw [view]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, _, l, rfl, rfl, fun _ => rfl, rfl, res, reads_self (p := par "w" [.measure "len"]) res _ _⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨_, .tail _ (.head _), _, l, rfl, rfl, fun _ => rfl, rfl, res,
          reads_self (p := par "w" [.part .next]) res _ _⟩
    · exact (ends e).elim

theorem runs_read : RunsRead code takeAll prog real judge launchReading ms 5 where
  viewed j lt s st g members cells next fn i f b run site _ at_ := by
    obtain ⟨pt, two⟩ := launch_at site
    obtain ⟨rfl, rfl, rfl, rfl⟩ := at_launch at_ pt
    refine ⟨⟨[callMember, appendMember], by rw [pt]; rfl, two.symm⟩, rfl⟩
  separates _ _ _ g _ _ _ _ _ _ _ := separates g.point
  judged j lt s st g members cells next fn i f b l l' run site _ at_ _ sep :=
    ⟨((real.states fn i).withRow f.boundary).pr,
      fun q yes => ⟨yes, fun no => answers (ms j) s st g fn i q run at_.site (CallProof.own_answer no yes)⟩, sep⟩
  listed := listed
  calls j t s₀ s st₀ st g fr y key act fn i f b begins _ begun e at_ := by
    obtain ⟨_, which⟩ := member_at begins
    rcases begins_at begun with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, pt, _⟩
    · rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd (a.symm.trans e) (by decide)
    · rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd (a.symm.trans e) (by decide)
    · obtain ⟨_, rfl, _, rfl⟩ := at_call at_ pt
      intro no
      cases no
  waits j t s₀ s st₀ st g fr y key act fn i f callee b site begins _ begun e at_ node found waits := by
    have none_ : ∀ g ∈ prog, g.boundary.waits = false := by decide
    rw [none_ callee (List.mem_of_find?_eq_some found)] at waits
    cases waits
  opens _ _ _ _ _ _ _ _ yes := by cases (show false = true from yes)
  passes j t s₀ s st₀ st g fr y key fn i f b x a begins _ run act at_ mem root := by
    obtain ⟨_, which⟩ := member_at begins
    have head := (running run).head
    have ends (e : fr.point = (1, 4)) : False := by
      have site : siteIn layout fr.point = some (fn, i) := at_.site
      rw [e] at site
      cases site
    rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have two : ∀ x ∈ heads, x.2.1 = ([0], 0) → x.2.2 = (1, 1) ∨ x.2.2 = (1, 4) := by decide +kernel
      rcases two _ head act with e | e
      · obtain ⟨_, rfl, _, rfl⟩ := at_call at_ e
        rw [call_contributes] at mem
        obtain rfl := List.mem_singleton.mp mem
        cases root
      · exact ends e
    · have two : ∀ x ∈ heads, x.2.1 = ([1], 0) → x.2.2 = (1, 2) ∨ x.2.2 = (1, 4) := by decide +kernel
      rcases two _ head act with e | e
      · obtain ⟨_, rfl, _, rfl⟩ := at_append at_ e
        rw [append_contributes] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · cases root
        · obtain rfl := List.mem_singleton.mp mem
          cases root
      · exact ends e

/-! ### The paths passed stand -/

theorem formed_spec {m m' : Machine Pt} {g : Frame Pt} {act : ActId} {gn : String} {k : Nat} {a : CodePath}
    {x : String} {p : Place} (h : formed m g m' act gn k a x p = true) :
    real.selectedAt m g gn k a = some (.one p) ∧ rootSel m'.store act (.refParam x) = some (.one p) ∧
      real.StillSelects m g gn k m'.store a (.one p) := by
  unfold formed at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨sel, root⟩, still⟩ := h
  refine ⟨Entry.one_of sel, Entry.one_of root, ?_⟩
  cases res : (real.states gn k).resolve a with
  | none =>
    rw [res] at still
    cases still
  | some l =>
    rw [res] at still
    simp only [Bool.and_eq_true] at still
    exact ⟨l, _, res, still.1.1, still.1.2, Entry.one_of still.2, Sel.IsPrefix.refl _⟩

theorem passed_stand (m : Machine Pt) : PassedPathsStandAt code takeAll prog real m := by
  intro m₀ s st g m₁ act gn k gf gb site callee begins _ at₀ node bound
  have after : refs m₁.store = true := (facts (Lineage.append begins.running.1
    (.step _ _ _ (.strand s) begins.step (.refl _)))).refs
  rcases begins_at begins with ⟨_, pt, rfl, form⟩ | ⟨_, pt, _⟩ | ⟨_, pt, rfl, form⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_main at₀ pt
    cases (show some callH = some site from node)
    cases h_boundary.symm.trans bound
    obtain ⟨sel, root, still⟩ := formed_spec form
    refine ⟨⟨fun _ => loc "a", fun x paths arg => ?_, fun x paths arg => ?_⟩, fun x u hu => ?_⟩
    · obtain ⟨rfl, rfl⟩ := argument_h arg
      exact ⟨List.mem_singleton.mpr rfl, _, _, sel, root, Sel.IsPrefix.refl _⟩
    · obtain ⟨rfl, rfl⟩ := argument_h arg
      exact ⟨_, root, fun _ => still⟩
    · rcases refers after hu with ⟨_, rfl, _⟩ | ⟨e, _⟩
      · exact ⟨_, rfl⟩
      · exact absurd e (by decide)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_launch at₀ pt
    cases node
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_call at₀ pt
    cases (show some callF = some site from node)
    cases f_boundary.symm.trans bound
    obtain ⟨sel, root, still⟩ := formed_spec form
    refine ⟨⟨fun _ => elem, fun x paths arg => ?_, fun x paths arg => ?_⟩, fun x u hu => ?_⟩
    · obtain ⟨rfl, rfl⟩ := argument_f arg
      exact ⟨List.mem_singleton.mpr rfl, _, _, sel, root, Sel.IsPrefix.refl _⟩
    · obtain ⟨rfl, rfl⟩ := argument_f arg
      exact ⟨_, root, fun _ => still⟩
    · rcases refers after hu with ⟨e, _⟩ | ⟨_, rfl, _⟩
      · rcases e with e | e | e <;> exact absurd e (by decide)
      · exact ⟨_, rfl⟩

/-! ### The append keeps what the paths step through -/

theorem window_kept : ∀ q < 5, keepsStorage (ms q).store (ms (q + 1)).store windowAt = true := by decide +kernel

/-- The one storage a path passed steps through is the window. -/
theorem storage_at {q : Nat} (lt : q < 5) {act : ActId} {w : Place}
    (h : real.ArgumentStorage code takeAll prog entryCall ms q act w) : w = windowAt := by
  rcases h with h | ⟨_, paths, _, arg, _⟩
  rotate_left
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)
  obtain ⟨j, s, st, g, gn, k, gf, gb, site, paths, a, less, begins, at₀, node, arg, mem, l, l', step, ts, res, _, _,
    through, _, sel⟩ := h
  rcases begins_at begins with ⟨here, pt, _, _⟩ | ⟨_, pt, _⟩ | ⟨here, pt, _, _⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_main at₀ pt
    cases (show some callH = some site from node)
    cases List.mem_singleton.mp arg
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := (exact_some (p := loc "a") res).2
    have start : l' = .path ⟨.binding "a", []⟩ := by
      rcases through with h | h <;> exact first_step h (Nat.zero_le _)
    subst start
    have sel : some (Sel.one (Place.binding g.act "a")) = some (.one w) := sel
    rw [here] at sel
    cases sel
    rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_launch at₀ pt
    cases node
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_call at₀ pt
    cases (show some callF = some site from node)
    cases List.mem_singleton.mp arg
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := (exact_some (p := elem) res).2
    have start : l' = .path ⟨.refParam "w", []⟩ := by
      rcases through with h | h <;> exact first_step h (Nat.le_refl _)
    subst start
    have sel : rootSel ((ms j).store.recall (ms q).store g.act) g.act (.refParam "w") = some (.one w) := sel
    rcases refers (recall_refs (facts (reached (by omega))).refs (facts (reached (by omega))).refs g.act) sel with
      ⟨_, _, e⟩ | ⟨_, e, _⟩
    · cases e
      rfl
    · exact absurd e (by decide)

theorem changes : ∀ q, q < 5 → StorageChangesNamedAt code takeAll prog real entryCall ms q := by
  intro q lt
  refine ⟨fun act w _ storage => ?_, fun act _ j s st g gn k gf gb site paths a less begins at₀ node arg mem l u res _
    _ sel frozen => ?_, fun _ paths a arg => ?_⟩
  · obtain rfl := storage_at lt storage
    exact .inl fun _ _ => keeps_of (window_kept q lt)
  · have outside : u.inFrozen = false := by
      rcases begins_at begins with ⟨_, pt, _, _⟩ | ⟨_, pt, _⟩ | ⟨here, pt, _, _⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_main at₀ pt
        cases (show some callH = some site from node)
        cases List.mem_singleton.mp arg
        obtain rfl := List.mem_singleton.mp mem
        obtain rfl := (exact_some (p := loc "a") res).2
        have sel : some (Sel.one (Place.binding g.act "a")) = some u := sel
        cases sel
        rfl
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_launch at₀ pt
        cases node
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_call at₀ pt
        cases (show some callF = some site from node)
        cases List.mem_singleton.mp arg
        obtain rfl := List.mem_singleton.mp mem
        obtain rfl := (exact_some (p := elem) res).2
        have sel : ovStep (real.states "h" 1).tc (real.val (ms j) g) ((ms j).store.recall (ms q).store g.act)
            (rootSel ((ms j).store.recall (ms q).store g.act) g.act (.refParam "w")) (placed (.index "i")) =
              some u := sel
        cases root : rootSel ((ms j).store.recall (ms q).store g.act) g.act (.refParam "w") with
        | none =>
          rw [root] at sel
          cases sel
        | some y =>
          rw [root] at sel
          rcases refers (recall_refs (facts (reached (by omega))).refs (facts (reached (by omega))).refs g.act)
            root with ⟨_, _, rfl⟩ | ⟨_, e, _⟩
          · exact step_outside (w := windowAt) (a := placed (.index "i")) rfl (fun e => by cases e)
              (fun e => by cases e) sel
          · exact absurd e (by decide)
    rw [outside] at frozen
    cases frozen
  · cases (show CallArg.ref paths ∈ ([] : List CallArg) from arg)

/-! ### The positions -/

theorem positions_h : ∀ e ∈ hFn.boundary.row, SamePositions (fun _ => 3) (fun _ => 3) (e.steps.map placed)
    ((e.steps.map (substStep hFn.boundary callH.args)).map placed) := by
  unfold SamePositions
  decide +kernel
theorem positions_f : ∀ e ∈ fFn.boundary.row, SamePositions (fun _ => 3) (fun _ => 3) (e.steps.map placed)
    ((e.steps.map (substStep fFn.boundary callF.args)).map placed) := by
  unfold SamePositions
  decide +kernel

/-- The steps a cover adds to its argument's path are its own, substituted. -/
theorem compared_steps {callee : Boundary FTy Clause} {args : List CallArg} {ch : String → CodePath} {w : Bool}
    {cv q : CodePath} {x : String} {ts us : List (StepR FTy)} {l : Loc FTy}
    (no : callee.contractReads = []) (compared : ComparedAs callee args ch w cv q)
    (root : cv.root = .refParam x) (res : exact cv = some (.path ⟨.refParam x, ts⟩)) (resl : exact (ch x) = some l)
    (resq : exact q = some (l.extend us)) :
    ∃ e ∈ callee.row, ts = e.steps.map placed ∧ us = (e.steps.map (substStep callee args)).map placed := by
  cases compared with
  | row e mem =>
    cases root
    have eq : ts = e.steps.map placed := steps_of res
    have whole := (exact_some resq).2
    obtain rfl := (exact_some resl).2
    have both : (ch e.root).steps.map placed ++ us = (ch e.root).steps.map placed ++
        (e.steps.map (substStep callee args)).map placed := by
      rw [← List.map_append]
      exact congrArg (fun l : Loc FTy => l.known.steps) whole
    exact ⟨e, mem, eq, List.append_cancel_left both⟩
  | read _ _ mem _ _ =>
    rw [no] at mem
    cases mem

/-- Neither function has a clause, and no type of the fixture carries an
invariant. -/
theorem no_contract_h : hFn.boundary.contractReads = [] := List.isEmpty_iff.mp (by decide +kernel)
theorem no_contract_f : fFn.boundary.contractReads = [] := List.isEmpty_iff.mp (by decide +kernel)

theorem positions_kept (n : Machine Pt) : CoverPositionsKeptAt code takeAll prog real n := by
  intro s st fr fn i f b _ at_
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ s₀ st₀ g m₁ gn k gf gb site ch w cv q x ts l us begins _ at₀ node same _ compared root res resl resq
    rcases begins_at begins with ⟨_, pt, _, _⟩ | ⟨_, pt, _⟩ | ⟨_, pt, _, _⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_main at₀ pt
      cases (show some callH = some site from node)
      obtain rfl : "h" = fn := same
      cases h_fn.symm.trans at_.fn
      obtain ⟨e, mem, rfl, rfl⟩ := compared_steps (callee := hFn.boundary) no_contract_h compared root res resl resq
      exact positions_h e mem
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_launch at₀ pt
      cases node
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := at_call at₀ pt
      cases (show some callF = some site from node)
      obtain rfl : "f" = fn := same
      cases f_fn.symm.trans at_.fn
      obtain ⟨e, mem, rfl, rfl⟩ := compared_steps (callee := fFn.boundary) no_contract_f compared root res resl resq
      exact positions_f e mem
  · intro _ _ _ _ _ k w cv x ts us _ _ _ _ _ res res'
    cases (show some (Loc.path ⟨.refParam x, ts⟩) = some (.path ⟨.refParam x, us⟩) from res.symm.trans res')
    rfl
  · intro _ j _ w cv x ts us _ res res'
    cases (show some (Loc.path ⟨.refParam x, ts⟩) = some (.path ⟨.refParam x, us⟩) from res.symm.trans res')
    rfl

theorem states_missed (n : Machine Pt) : ParametersMissOpenedStatesAt code takeAll prog real n := by
  intro s st fr fn i f x a u v _ _ _ _ opened
  cases (show false = true from opened)

theorem states_apart (n : Machine Pt) : OpenedStatesApartAt code takeAll real n := by
  intro s st fr fn i a a' t t' u v _ _ opened
  exact (List.not_mem_nil (show (a, t) ∈ ([] : List (String × FTy)) from opened)).elim

theorem frames_held : ∀ q, q ≤ 5 → FramesHoldReferencesAt (ms q) := fun _ le => (facts (reached le)).held

/-! ## The statements, applied -/

/-- `ArgumentsStillSelect` at the machine after the append, with an overlap
taken: no premise is left. -/
theorem kept : ArgumentsStillSelectAt code takeAll prog real entryCall ms 5 :=
  CallProof.argumentsStillSelect FTy Clause Rows Pt CodePath prog code real takeAll entryCall judge launchReading ms 5
    accepted realizes structural members supplied consts resolved (fun _ _ => lawful) no_summary values made run_to
    (stay_local _) references permitted runs_read (passed_stand _) states_held changes frames_held
    (fun n _ => ⟨positions_kept n, states_missed n, states_apart n⟩)
    (fun n _ _ _ _ => CallProof.callsJudgedTruly (answers n))

theorem given : CallProof.Given prog code real judge launchReading takeAll entryCall ms 5 where
  laid := ⟨accepted, realizes.1, structural, members, supplied⟩
  consts := consts
  paths := resolved
  cells _ _ := lawful
  written := no_summary
  values := values
  made := made
  run := run_to
  rows := stay_local _
  refs := references
  launched _ _ _ g _ _ _ _ _ _ _ := permits g.point
  runs _ := runs_read
  passed := CallProof.passedOn run_to (passed_stand _)
  states := states_held
  changes := changes
  formed := frames_held
  nodes _ le := ⟨CallProof.positionsOn run_to le (positions_kept _), states_missed _, states_apart _⟩
  answers n _ := CallProof.callsJudgedTruly (answers (ms n))
  names := .own

theorem siblings : SiblingsKeepArguments code takeAll prog real ms 5 := CallProof.siblingsKeepArguments given

/-- The call to h has entered, and its first overlap is about to launch. -/
theorem beforeLaunch : RowRangesApartHoldsAt code takeAll prog real (ms 2) := by
  have ordered : NoneTaken (ms 2) := by
    have empty : (ms 2).members = [] := by decide +kernel
    intro x hx
    rw [empty] at hx
    cases hx
  -- A pending launch needs no evidence about the members it has yet to start.
  have pending : CallProof.Given prog code real judge launchReading takeAll entryCall ms 2 :=
    { given.before (q := 2) (by decide) with
      launched := fun taken => (taken ordered).elim
      runs := fun taken => (taken ordered).elim }
  exact (pending.nextRows (pending.before (q := 1) (by decide)).kept ordered).2.ranges

/-- What the statement says here: the append of member `[1]` keeps the path
passed for `f`, which runs under member `[0]`. -/
theorem append_beside : ActivationPathsKept code takeAll prog real ms 5 ([0], 1) := by
  have there : ∀ q < 6, 4 ≤ q → ([0], 1) ∈ acts (ms q) := by decide +kernel
  have used : ∀ {q}, 4 ≤ q → q ≤ 5 → InUse code takeAll ms q ([0], 1) := fun {q} le upto => by
    obtain ⟨y, hy, mem⟩ := List.mem_flatMap.mp (there q (by omega) le)
    obtain ⟨h, hh, e⟩ := List.mem_map.mp mem
    exact ⟨y, hy, h, hh, by rw [e]; exact .self⟩
  exact siblings 4 (.strand [1]) [1] [0] { origin := [], site := 0, index := 1, taken := true }
    { origin := [], site := 0, index := 0, taken := true } ([0], 1) (by decide) (steps (k := 4) (by decide))
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (by decide) (List.prefix_refl _) (List.prefix_refl _)
    (used (by decide) (Nat.le_refl _))
    ((given.before (q := 4) (by decide)).kept.called _ (used (Nat.le_refl _) (by decide)))

#print axioms CallProof.siblingsKeepArguments
#print axioms CallProof.argumentsStillSelect
#print axioms CallProof.Setting.ranges
#print axioms CallProof.Given.initialRows
#print axioms CallProof.Given.nextRows
#print axioms CallProof.RowsAt.answer
#print axioms beforeLaunch
#print axioms append_beside

end ArgumentPathCases.SiblingsApplied
