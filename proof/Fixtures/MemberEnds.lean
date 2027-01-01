import Fixtures.CallsTesting
import Fixtures.Dedup

/-!
# Where the members of an overlapped run end

Two codes in which every member completes, each shown to realize its program's
calls (`RealizesCalls`), to follow its bodies' graphs
(`ControlCellsStructural`) and to end its members where the layout says
(`MembersRealized`), and run under both choices at the site, overlapped and in
order. The first is `Fixtures/CallsTesting.lean`'s overlapped run, whose
member ends where it starts, as an iteration of a counted loop with an empty
body does; the second has two members that execute statements first.

Then the layouts and codes these premises refuse: a member's end that the
layout does not mark, one placed at a node of the body, a member that starts
at its body's normal exit (`whyNormalExit`), a return of nothing at
a function's own node, a member that returns a value, and a function whose
statements go on at a member's end, whose call is stuck (`whyResults`).
-/

namespace Probe.MemberEnds

open Kernel Probe Probe.Calls Probe.Dedup

/-! ## Layouts that mark members' points -/

/-- The function a list of points is marked with. -/
def classIn (fn : String) (l : List Pt) (pt : Pt) : Option String := if pt ∈ l then some fn else none

theorem classIn_mem {fn g : String} {l : List Pt} {pt : Pt} (h : classIn fn l pt = some g) :
    pt ∈ l ∧ g = fn := by
  unfold classIn at h
  split at h
  · rename_i hm
    cases h
    exact ⟨hm, rfl⟩
  · cases h

/-- A layout whose points `inside` are where members of `fn` execute, and
whose points `ends` are where they end. -/
def realMembers (l : List (Pt × String × Nat)) (es : List (String × Pt)) (fn : String)
    (inside ends : List Pt) : Realization FTy Pt :=
  { realOf l (entryIn es) with inMember := classIn fn inside, memberEnd := classIn fn ends }

/-- What `MembersRealized` asks of a control at point `pt` of function `fn`. -/
abbrev MemberCtl (r : Realization FTy Pt) (fn : String) (pt : Pt) (ctl : Control Pt) : Prop :=
  (∀ n ∈ ctl.memberEntries, r.memberPoint fn n) ∧
    (r.inMember pt = some fn → ctl.leaves = false ∧ ∀ n ∈ ctl.continuations, r.memberPoint fn n) ∧
    (r.inMember pt = none → ∀ n ∈ ctl.continuations, r.inMember n = none ∧ r.memberEnd n = none)

theorem members_of {c : Rows} {prog : Prog FTy Clause} {l : List (Pt × String × Nat)}
    {es : List (String × Pt)} {fn : String} {inside ends : List Pt}
    (hends : ∀ pt ∈ ends, siteIn l pt = none ∧ classIn fn inside pt = none ∧
      ∀ act : ActId, Code.rowAt c pt act = .finish (.ret []))
    (hin : ∀ pt ∈ inside, ∃ i, siteIn l pt = some (fn, i))
    (hentry : ∀ x ∈ es, classIn fn inside x.2 = none ∧ classIn fn ends x.2 = none)
    (h : EachSite (fun pt g _ => ∀ act : ActId,
      RowEnds (MemberCtl (realMembers l es fn inside ends) g pt) (fun _ => True) (Code.rowAt c pt act)) l) :
    MembersRealized c prog (realMembers l es fn inside ends) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pt g hg
    have hg : classIn fn ends pt = some g := hg
    obtain ⟨hm, _⟩ := classIn_mem hg
    obtain ⟨hs, hi, hr⟩ := hends pt hm
    exact ⟨hs, rfl, hi, fun act => MemberEndRow.empty (hr act)⟩
  · intro pt g hg
    have hg : classIn fn inside pt = some g := hg
    obtain ⟨hm, he⟩ := classIn_mem hg
    rw [he]
    exact hin pt hm
  · intro g e he
    exact hentry (g, e) (entryIn_mem es g e he)
  · intro pt act g i f b hs _ _
    exact eachSite_mem _ pt g i l h (siteIn_mem l pt (g, i) hs) act

/-- A run's step, at a point no member executes at. -/
theorem memberCtl_run {r : Realization FTy Pt} {fn : String} {pt : Pt} {ctl : Control Pt} (es : List Pt)
    (n : Pt) (hm : ctl.memberEntries = es) (hc : ctl.continuations = [n]) (hp : r.inMember pt = none)
    (he : ∀ x ∈ es, r.memberPoint fn x) (hn : r.inMember n = none ∧ r.memberEnd n = none) :
    MemberCtl r fn pt ctl := by
  refine ⟨by rw [hm]; exact he, fun h => ?_, fun _ x hx => ?_⟩
  · rw [hp] at h
    cases h
  · rw [hc, List.mem_singleton] at hx
    rw [hx]
    exact hn

/-- A control that goes on at one point, at a point no member executes at. -/
theorem memberCtl_out {r : Realization FTy Pt} {fn : String} {pt : Pt} {ctl : Control Pt} (n : Pt)
    (hm : ctl.memberEntries = []) (hc : ctl.continuations = [n]) (hp : r.inMember pt = none)
    (hn : r.inMember n = none ∧ r.memberEnd n = none) : MemberCtl r fn pt ctl :=
  memberCtl_run [] n hm hc hp (fun _ h => by cases h) hn

/-- A control that goes on nowhere, at a point no member executes at. -/
theorem memberCtl_end {r : Realization FTy Pt} {fn : String} {pt : Pt} {ctl : Control Pt}
    (hm : ctl.memberEntries = []) (hc : ctl.continuations = []) (hp : r.inMember pt = none) :
    MemberCtl r fn pt ctl := by
  refine ⟨fun x hx => ?_, fun h => ?_, fun _ x hx => ?_⟩
  · rw [hm] at hx
    cases hx
  · rw [hp] at h
    cases h
  · rw [hc] at hx
    cases hx

/-- A member's step, which goes on at one of the members' points or at an
end. -/
theorem memberCtl_in {r : Realization FTy Pt} {fn : String} {pt : Pt} {ctl : Control Pt} (n : Pt)
    (hm : ctl.memberEntries = []) (hc : ctl.continuations = [n]) (hl : ctl.leaves = false)
    (hp : r.inMember pt = some fn) (hn : r.memberPoint fn n) : MemberCtl r fn pt ctl := by
  refine ⟨fun x hx => ?_, fun _ => ⟨hl, fun x hx => ?_⟩, fun h => ?_⟩
  · rw [hm] at hx
    cases hx
  · rw [hc, List.mem_singleton] at hx
    rw [hx]
    exact hn
  · rw [hp] at h
    cases h

/-- A run's step follows the structural graph. -/
theorem structural_run {r : Realization FTy Pt} {fn : String} {b : BodyView FTy} {i : Nat} {ctl : Control Pt}
    (es : List Pt) (n : Pt) (j : Nat) (hm : ctl.memberEntries = es) (hc : ctl.continuations = [n])
    (hs : r.site n = some (fn, j)) (hj : j ∈ b.succ i ∧ j < b.nodes.length)
    (he : ∀ x ∈ es, (∃ k, r.site x = some (fn, k) ∧ k ∈ reachableVertices b) ∨ r.memberEnd x = some fn) :
    StructuralCtl r fn b i ctl := by
  refine ⟨fun x hx => ?_, by rw [hm]; exact he⟩
  rw [hc, List.mem_singleton] at hx
  rw [hx]
  exact .inl ⟨j, hs, j, hj.1, .here hj.2⟩

/-- A step to a member's end follows the structural graph. -/
theorem structural_toEnd {r : Realization FTy Pt} {fn : String} {b : BodyView FTy} {i : Nat}
    {ctl : Control Pt} (n : Pt) (hm : ctl.memberEntries = []) (hc : ctl.continuations = [n])
    (hn : r.memberEnd n = some fn) : StructuralCtl r fn b i ctl := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hc, List.mem_singleton] at hx
    rw [hx]
    exact .inr hn
  · rw [hm] at hx
    cases hx

/-- A closed fact about a layout, by computation. -/
macro "layout_fact" : tactic =>
  `(tactic| first | rfl | decide | exact ⟨rfl, rfl⟩ | exact ⟨by decide, by decide⟩)

/-- A return of an exit status. -/
def retStatus : NodeView FTy := .ret [(.owned, .record)]

/-- Every site taken. -/
def taken : Env := { overlap := fun _ _ => true }

/-- Whether each member of a run's one site was run as the choice says. -/
def membersTaken (o : Outcome Pt) : List Bool := (machineOf o).members.map (·.2.taken)

/-! ## A member that ends where it starts -/

/-- `Fixtures/CallsTesting.lean`'s overlapped run. -/
def runSame : Rows := Rows.ofFns (CallTesting.runOf CallTesting.passSame).fns

def mainS : Fn FTy Clause :=
  { name := "main",
    boundary := bnd [refP "a", refP "b"] [ent .reads "b" [], ent .writes "a" []] (results := [.record]),
    body := some (bodyOf [.other, .other, retStatus]) }
def progS : Prog FTy Clause := [mainS]
def layoutS : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 3), "main", 2)]
def realS : Realization FTy Pt := realMembers layoutS [("main", (0, 0))] "main" [] [(0, 2)]

theorem fnS_main : progS.fn? "main" = some mainS := by
  first | rfl | (simp [Prog.fn?, List.find?, progS, mainS]; done)

-- Both choices run the member to its end and `main` to its own.
#guard exitOf (run runSame) == some 0 && membersTaken (run runSame) == [false]
#guard exitOf (run runSame taken) == some 0 && membersTaken (run runSame taken) == [true]

theorem runSame_realizes (env : Env) : RealizesCalls runSame env progS realS := by
  refine realizesCalls_of runSame env progS realS layoutS (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩
    (destinations_of runSame env progS realS layoutS (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩)
  · exact site_at fnS_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))))))))
  · exact site_at fnS_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial))
  · exact site_at fnS_main rfl fun _ => node_retValue (by decide) (by decide) rfl (statusOwned 0) rfl rfl
  · exact dest_at fnS_main rfl fun _ _ =>
      RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))))))
  · exact dest_at fnS_main rfl fun _ _ =>
      RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnS_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)

theorem runSame_structural : ControlCellsStructural runSame progS realS := by
  refine structural_of runSame progS realS layoutS (fun _ => rfl)
    ⟨"main", mainS, _, fnS_main, rfl, by layout_fact, by layout_fact⟩
    (entries_of (l := layoutS) (es := [("main", (0, 0))]) (by first | rfl | decide | decide +kernel))
    ⟨?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnS_main rfl fun _ =>
      RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.finish _
          (structural_next (0, 1) 1 rfl rfl (by layout_fact) (by first | decide | rfl))))))))
  · exact structural_at fnS_main rfl fun _ => RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ =>
      RowEnds.finish _ (structural_run [(0, 2)] (0, 3) 2 rfl rfl (by layout_fact) (by first | decide | rfl)
        (fun x hx => by
          rw [List.mem_singleton] at hx
          subst hx
          exact .inr (by layout_fact)))
  · exact structural_at fnS_main rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)

theorem runSame_members : MembersRealized runSame progS realS := by
  refine members_of (l := layoutS) ?_ (fun _ h => by cases h) ?_ ⟨?_, ?_, ?_, trivial⟩
  · intro pt h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨by layout_fact, by layout_fact, fun _ => rfl⟩
  · intro x h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨by layout_fact, by layout_fact⟩
  · exact fun _ =>
      RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.finish _
          (memberCtl_out (0, 1) rfl rfl (by layout_fact) (by layout_fact))))))))
  · exact fun _ => RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ =>
      RowEnds.finish _ (memberCtl_run [(0, 2)] (0, 3) rfl rfl (by layout_fact)
        (fun x hx => by
          rw [List.mem_singleton] at hx
          subst hx
          exact .inr (by layout_fact))
        (by layout_fact))
  · exact fun _ => RowEnds.finish _ (memberCtl_end rfl rfl (by layout_fact))

/-! ## Members that execute statements first -/

/-- A write of a binding, then on to `next`. -/
def writeTo (x : String) (next : Pt) : ActId → Row Pt := fun a =>
  .write (v a x) (.owned (u8 1)) (.finish (.goto next))

/-- `main` runs two members: the first executes two statements, the second
one, and both end at `(0, 6)`. -/
def stepsFirst : Rows := Rows.ofFns [[
  writeTo "x" (0, 1),
  fun _ => .finish (.overlap [((0, 2), []), ((0, 4), [])] [] (0, 5)),
  writeTo "y" (0, 3),
  writeTo "z" (0, 6),
  writeTo "w" (0, 6),
  fun _ => .finish (.ret [statusOwned 0]),
  fun _ => .finish (.ret []) ]]

def mainT : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]),
    body := some (bodyWith [.other, .other, .other, .other, .other, retStatus]
      [[1], [2, 5], [3], [4], [5], [6]]) }
def progT : Prog FTy Clause := [mainT]
def layoutT : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((0, 4), "main", 4), ((0, 5), "main", 5)]
def realT : Realization FTy Pt :=
  realMembers layoutT [("main", (0, 0))] "main" [(0, 2), (0, 3), (0, 4)] [(0, 6)]

theorem fnT_main : progT.fn? "main" = some mainT := by
  first | rfl | (simp [Prog.fn?, List.find?, progT, mainT]; done)

#guard exitOf (run stepsFirst) == some 0 && membersTaken (run stepsFirst) == [false, false]
#guard exitOf (run stepsFirst taken) == some 0 && membersTaken (run stepsFirst taken) == [true, true]

theorem stepsFirst_realizes (env : Env) : RealizesCalls stepsFirst env progT realT := by
  refine realizesCalls_of stepsFirst env progT realT layoutT (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    (destinations_of stepsFirst env progT realT layoutT (fun _ => rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.finish _ (by exact trivial))
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnT_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact site_at fnT_main rfl fun _ => node_retValue (by decide) (by decide) rfl (statusOwned 0) rfl rfl
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial))
  · exact dest_at fnT_main rfl fun _ _ => RowEnds.finish _ (by exact trivial)

theorem stepsFirst_structural : ControlCellsStructural stepsFirst progT realT := by
  refine structural_of stepsFirst progT realT layoutT (fun _ => rfl)
    ⟨"main", mainT, _, fnT_main, rfl, by layout_fact, by layout_fact⟩
    (entries_of (l := layoutT) (es := [("main", (0, 0))]) (by first | rfl | decide | decide +kernel))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnT_main rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by layout_fact) (by first | decide | rfl)))
  · exact structural_at fnT_main rfl fun _ =>
      RowEnds.finish _ (structural_run [(0, 2), (0, 4)] (0, 5) 5 rfl rfl (by layout_fact)
        (by first | decide | rfl)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inl ⟨2, by layout_fact, by decide⟩
          · exact .inl ⟨4, by layout_fact, by decide⟩))
  · exact structural_at fnT_main rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_next (0, 3) 3 rfl rfl (by layout_fact) (by first | decide | rfl)))
  · exact structural_at fnT_main rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_toEnd (0, 6) rfl rfl (by layout_fact)))
  · exact structural_at fnT_main rfl fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (structural_toEnd (0, 6) rfl rfl (by layout_fact)))
  · exact structural_at fnT_main rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)

theorem stepsFirst_members : MembersRealized stepsFirst progT realT := by
  refine members_of (l := layoutT) ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro pt h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨by layout_fact, by layout_fact, fun _ => rfl⟩
  · intro pt h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨2, by layout_fact⟩
    · exact ⟨3, by layout_fact⟩
    · exact ⟨4, by layout_fact⟩
  · intro x h
    rw [List.mem_singleton] at h
    subst h
    exact ⟨by layout_fact, by layout_fact⟩
  · exact fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (memberCtl_out (0, 1) rfl rfl (by layout_fact) (by layout_fact)))
  · exact fun _ => RowEnds.finish _ (memberCtl_run [(0, 2), (0, 4)] (0, 5) rfl rfl (by layout_fact)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl (by layout_fact)
        · exact .inl (by layout_fact))
      (by layout_fact))
  · exact fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (memberCtl_in (0, 3) rfl rfl rfl (by layout_fact) (.inl (by layout_fact))))
  · exact fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (memberCtl_in (0, 6) rfl rfl rfl (by layout_fact) (.inr (by layout_fact))))
  · exact fun _ => RowEnds.write _ _ _ (RowEnds.finish _
      (memberCtl_in (0, 6) rfl rfl rfl (by layout_fact) (.inr (by layout_fact))))
  · exact fun _ => RowEnds.finish _ (memberCtl_end rfl rfl (by layout_fact))

/-! ## What the premises refuse -/

theorem rowEnds_finish {ctl : Control Pt → Prop} {out : String → Prop} {k : Control Pt}
    (h : RowEnds ctl out (.finish k)) : ctl k := by
  cases h
  assumption

/-- No node but a return, the return sink and a forwarding construct returns:
at an ordinary node a return, of nothing too, realizes no statement. -/
theorem noReturnAtOther {c : Rows} {prog : Prog FTy Clause} {r : Realization FTy Pt} {f : Fn FTy Clause}
    {b : BodyView FTy} {pt : Pt} {act : ActId} {i : Nat} {vs : List Owned}
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other)
    (hrow : Code.rowAt c pt act = .finish (.ret vs)) : ¬ NodeRealized c prog r f b pt act i := by
  intro h
  have h' : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (Code.rowAt c pt act) := by
    first
      | simpa [NodeRealized, hi, hr, hn] using h
      | (unfold NodeRealized at h
         try dsimp only at h
         rw [ite_eq_right hi, ite_eq_right hr, hn] at h
         exact h)
  rw [hrow] at h'
  exact rowEnds_finish h'

/-- `main` runs one member, which returns `vs` at once. -/
def oneMember (vs : List Owned) : Rows := Rows.ofFns [[
  fun _ => .finish (.overlap [((0, 1), [])] [] (0, 2)),
  fun _ => .finish (.ret vs),
  fun _ => .finish (.ret [statusOwned 0]) ]]

def mainU : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]), body := some (bodyOf [.other, retStatus]) }
def progU : Prog FTy Clause := [mainU]
def layoutU : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 2), "main", 1)]

theorem fnU_main : progU.fn? "main" = some mainU := by
  first | rfl | (simp [Prog.fn?, List.find?, progU, mainU]; done)

#guard exitOf (run (oneMember [])) == some 0 && exitOf (run (oneMember []) taken) == some 0

/-- A member's end that the layout does not mark. -/
example : ¬ ControlCellsStructural (oneMember []) progU (realMembers layoutU [("main", (0, 0))] "main" [] []) := by
  intro h
  have row : RowEnds _ _ (Row.finish (.overlap [((0, 1), [])] [] (0, 2)) : Row Pt) :=
    h.2.2.1 (0, 0) ([], 0) "main" 0 mainU _ rfl fnU_main rfl
  rcases (rowEnds_finish row).2 (0, 1) (List.mem_singleton.mpr rfl) with ⟨j, hj, _⟩ | hj
  · have hj : (none : Option (String × Nat)) = some ("main", j) := hj
    cases hj
  · have hj : (none : Option String) = some "main" := hj
    cases hj

/-- `main` runs one member, which starts at its body's normal exit. -/
def exitMember : Rows := Rows.ofFns [[
  fun _ => .finish (.overlap [((0, 1), [])] [] (0, 2)),
  fun _ => .outside whyNormalExit,
  fun _ => .finish (.ret [statusOwned 0]) ]]

def layoutE : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 2), "main", 1), ((0, 1), "main", 3)]

/-- Whether some strand of a stopped run is stuck for `why`. -/
def someStopsFor (why : String) : Outcome Pt → Bool
  | .stopped stops _ => stops.any fun x => match x.2 with
    | .stuck w => w == why
    | _ => false
  | _ => false

-- The member arrives at the exit, which no return leaves, under each choice.
#guard someStopsFor whyNormalExit (run exitMember) && someStopsFor whyNormalExit (run exitMember taken)

/-- No statement a member executes is at a body's normal exit, which an
accepted body's entry does not reach. -/
example : ¬ ControlCellsStructural exitMember progU (realMembers layoutE [("main", (0, 0))] "main" [(0, 1)] []) := by
  intro h
  have row : RowEnds _ _ (Row.finish (.overlap [((0, 1), [])] [] (0, 2)) : Row Pt) :=
    h.2.2.1 (0, 0) ([], 0) "main" 0 mainU _ rfl fnU_main rfl
  rcases (rowEnds_finish row).2 (0, 1) (List.mem_singleton.mpr rfl) with ⟨j, hj, reached⟩ | hj
  · have hj : some ("main", 3) = some ("main", j) := hj
    cases hj
    exact absurd reached (by decide)
  · have hj : (none : Option String) = some "main" := hj
    cases hj

/-- `main` with its member's end placed at a node of its body. -/
def mainW : Fn FTy Clause :=
  { mainU with body := some (bodyWith [.other, .other, retStatus] [[1, 2], [2], [3]]) }
def progW : Prog FTy Clause := [mainW]
def layoutW : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2)]

theorem fnW_main : progW.fn? "main" = some mainW := by
  first | rfl | (simp [Prog.fn?, List.find?, progW, mainW, mainU]; done)

/-- A member's end placed at a node: the node's row ends in no return. -/
example (env : Env) :
    ¬ RealizesCalls (oneMember []) env progW (realMembers layoutW [("main", (0, 0))] "main" [] []) := by
  intro h
  exact noReturnAtOther (by decide) (by decide) rfl rfl
    (h.1 (0, 1) ([], 0) "main" 1 mainW _ rfl fnW_main rfl)

/-- `main` calls `g`, whose one statement is followed by `rest`. -/
def callsG (g : List (ActId → Row Pt)) : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r"] (0, 1)), fun _ => .finish (.ret [statusOwned 0]) ], g ]

def mainG : Fn FTy Clause :=
  { name := "main", boundary := bnd [] [] (results := [.record]), body := some (bodyOf [callOf "g", retStatus]) }
def gG : Fn FTy Clause := srcFn "g" (bodyOf [.other, retU8])
def progG : Prog FTy Clause := [mainG, gG]
def layoutG : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 1), "main", 1), ((1, 0), "g", 0)]
def realG : Realization FTy Pt := realMembers layoutG [("main", (0, 0)), ("g", (1, 0))] "g" [] [(1, 1)]

theorem fnG_main : progG.fn? "main" = some mainG := by
  first | rfl | (simp [Prog.fn?, List.find?, progG, mainG, gG, srcFn]; done)
theorem fnG_g : progG.fn? "g" = some gG := by
  first | rfl | (simp [Prog.fn?, List.find?, progG, mainG, gG, srcFn]; done)

/-- A return of nothing at an ordinary node of a function that a call
runs. -/
example (env : Env) : ¬ RealizesCalls (callsG [fun _ => .finish (.ret [])]) env progG realG := by
  intro h
  exact noReturnAtOther (by decide) (by decide) rfl rfl
    (h.1 (1, 0) ([], 0) "g" 0 gG _ rfl fnG_g rfl)

/-- A member that returns a value. -/
example : ¬ MembersRealized (oneMember [u8 0]) progU (realMembers layoutU [("main", (0, 0))] "main" [] [(0, 1)]) := by
  intro h
  have row : MemberEndRow ([], 0) (Row.finish (.ret [u8 0]) : Row Pt) :=
    (h.1 (0, 1) "main" (by layout_fact)).2.2.2 ([], 0)
  obtain ⟨owner, names, eq⟩ := row
  cases names <;> cases eq

/-- `g` goes on, after its statement, at a point marked as a member's end. -/
def intoEnd : Rows := callsG [fun _ => .finish (.goto (1, 1)), fun _ => .finish (.ret [])]

-- The call of `g` would return without its result, which is one of the
-- reasons the calls' judgments exclude.
#guard match run intoEnd with
  | .stopped [([], .stuck why)] _ => why == whyResults
  | _ => false
example : L6Stuck whyResults := by unfold L6Stuck; decide

/-- Its rows follow the bodies' graphs, a member's end being marked there. -/
example : ControlCellsStructural intoEnd progG realG := by
  refine structural_of intoEnd progG realG layoutG (fun _ => rfl)
    ⟨"main", mainG, _, fnG_main, rfl, by layout_fact, by layout_fact⟩
    (entries_of (l := layoutG) (es := [("main", (0, 0)), ("g", (1, 0))])
      (by first | rfl | decide | decide +kernel)) ⟨?_, ?_, ?_, trivial⟩ (by decide)
  · exact structural_at fnG_main rfl fun _ => RowEnds.finish _
      (structural_next (0, 1) 1 rfl rfl (by layout_fact) (by first | decide | rfl))
  · exact structural_at fnG_main rfl fun _ => RowEnds.finish _ (structural_end rfl rfl)
  · exact structural_at fnG_g rfl fun _ => RowEnds.finish _
      (structural_toEnd (1, 1) rfl rfl (by layout_fact))

/-- No activation of a function reaches a member's end. -/
example : ¬ MembersRealized intoEnd progG realG := by
  intro h
  have row : RowEnds _ _ (Row.finish (.goto (1, 1)) : Row Pt) :=
    h.2.2.2 (1, 0) ([], 0) "g" 0 gG _ rfl fnG_g rfl
  have none : realG.memberEnd (1, 1) = none :=
    ((rowEnds_finish row).2.2 (by layout_fact) (1, 1) (List.mem_singleton.mpr rfl)).2
  have marked : realG.memberEnd (1, 1) = some "g" := by layout_fact
  rw [marked] at none
  cases none

end Probe.MemberEnds
