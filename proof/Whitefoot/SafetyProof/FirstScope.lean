module

public import Whitefoot.ReadBodies.Releases
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.SourceRowsProof
public import Whitefoot.MemberRowsProof
public import Whitefoot.OwnProofs.CutRow

@[expose] public section


namespace Kernel.MemberEntry

/-- The two answers supplied by the ownership body at the point and
activation asked for by the row. A remaining part may have a path. -/
structure ReleaseRoots (prm : RowParams) : Prop where
  edge : ∀ pt act gone, ∀ e ∈ prm.release pt act gone, ∃ name, e.1.root = .binding act name
  part : ∀ pt act gone rest, prm.remaining pt act gone = some rest →
    ∀ e ∈ rest, ∃ name, e.1.root = .binding act name

theorem bodyReleases {Ty : Type} [DecidableEq Ty] {prm : RowParams}
    (bodies : ReadBodies.ReadBodies Ty) (tc : TypeCells Ty)
    (release : prm.release = releaseParam tc bodies.edge)
    (remaining : prm.remaining = fun pt act _ => bodies.remaining tc pt act) :
    ReleaseRoots prm := by
  constructor
  · intro pt act gone e mem
    rw [release] at mem
    unfold releaseParam at mem
    generalize bodies.edge pt gone = data at mem
    obtain ⟨body, state, scopes⟩ := data
    obtain ⟨⟨name, ty⟩, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨name, rfl⟩
  intro pt act gone rest left e mem
  rw [remaining] at left
  change bodies.remaining tc pt act = some rest at left
  unfold ReadBodies.ReadBodies.remaining at left
  obtain ⟨⟨body, js⟩, _, mapped⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨⟨loc, ty⟩, _, found⟩ := FormsProof.mapM_from _ _ mapped e mem
  dsimp only at found
  split at found
  · obtain ⟨path, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨_, rfl⟩
  · cases found

namespace Scope

def Roots (rel : List (Place × (Owned → List ObjId))) : Prop :=
  ∀ e ∈ rel, ∃ a name, e.1.root = .binding a name

def Check : Control SourcePt → Prop
  | .scopeExit _ rel _ => Roots rel
  | _ => True

private theorem single {a : ActId} {n : String} {walk : Owned → List ObjId} :
    Roots [(Place.binding a n, walk)] := by
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨a, n, rfl⟩

private theorem results {names : List String} {a : ActId} {ws : List (Owned → List ObjId)} :
    Roots ((names.map (Place.binding a)).zip ws) := by
  intro e mem
  obtain ⟨n, _, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).1
  exact ⟨a, n, congrArg Place.root eq.symm⟩

variable {prm : RowParams}

private theorem released (rd : ReleaseRoots prm) (pt : SourcePt) (act : ActId) (gone : List String) :
    Roots (prm.release pt act gone) := by
  intro e mem
  obtain ⟨x, eq⟩ := rd.edge pt act gone e mem
  exact ⟨act, x, eq⟩

private theorem leave (rd : ReleaseRoots prm) {mk : SourcePt → List Passed → SourcePt}
    {info : PosLookup} {f : SourceFn} {act : ActId} {pos : SPos} {ph : Nat} {established : List String}
    {target : Option Arrival} {first : List (Place × (Owned → List ObjId))} {own : List String}
    (extra : Roots first) :
    RowFinishes Check (edge mk prm info f act pos ph established target first own) := by
  apply RowFinishes.of_edge (Q := Check) (fun _ => trivial)
  intro _ _ _ owed e mem
  rcases owed e mem with h | ⟨pt, gone, h⟩
  · exact extra e h
  · exact released rd pt act gone e h

private theorem hold (rd : ReleaseRoots prm) (mk : SourcePt → List Passed → SourcePt) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes Check (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    generalize m.held = held
    induction held with
    | nil =>
      refine .finish _ (fun e mem => ?_)
      obtain ⟨x, eq⟩ := rd.part pt act m.ended rest left e mem
      exact ⟨act, x, eq⟩
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

local macro "scope_cases" rd:ident : tactic => `(tactic|
  repeat' first
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ True.intro
    | exact RowFinishes.finish _ single
    | exact RowFinishes.finish _ (by intro e mem; cases mem)
    | exact RowFinishes.finish _ (released $rd _ _ _)
    | exact hold $rd _ _ _ _ _ _ _
    | exact leave $rd single
    | exact leave $rd results
    | exact leave $rd (by intro e mem; cases mem)
    | (apply RowFinishes.of_targetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_targetUpdateRow <;> intros <;> trivial)
    | (apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_tailRow <;> intros <;> trivial)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split)

set_option maxHeartbeats 5000000 in
private theorem statement (rd : ReleaseRoots prm) (mk : SourcePt → List Passed → SourcePt)
    (src : Source) (info : PosLookup) (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) :
    RowFinishes Check (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  scope_cases rd

private theorem listed (rd : ReleaseRoots prm) (mk : SourcePt → List Passed → SourcePt)
    (src : Source) (pt : SourcePt) (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowFinishes Check (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  scope_cases rd

private theorem source (rd : ReleaseRoots prm) (mk : SourcePt → List Passed → SourcePt)
    (src : Source) (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes Check (sourceRowWith mk prm src info pt act) := by
  unfold sourceRowWith
  repeat' first
    | exact .outside _
    | exact statement rd _ _ _ _ _ _ _
    | exact hold rd _ _ _ _ _ _ _
    | exact listed rd _ _ _ _ _ _ _ _
    | dsimp only
    | split

private theorem plain (c : SiteCode) (rd : ReleaseRoots c.base.params) (pt : SourcePt) (act : ActId) :
    RowFinishes Check (c.plainRow pt act) := by
  apply c.plainRow_finishes (Q := Check) pt act (source rd _ _ _ _ _) (fun _ => trivial)
  intro _ _ _ owes e mem
  obtain ⟨q, gone, h⟩ := owes e mem
  exact released rd q act gone e h

private theorem member (w : MemberAt) (act : ActId) (c : Control SourcePt) (h : Check c) :
    Check (w.control act c) := by
  cases c <;> try exact True.intro
  case scopeExit ends rel next =>
    intro e mem
    obtain ⟨x, present, rfl⟩ := List.mem_map.mp mem
    obtain ⟨a, n, eq⟩ := h x (List.mem_filter.mp present).1
    change ∃ a n, (w.place act x.1).root = .binding a n
    by_cases own : a = act
    · exact ⟨w.home act n, n, by simp [MemberAt.place, eq, own]⟩
    · exact ⟨a, n, by simp [MemberAt.place, eq, own]⟩

private theorem atPoint (c : SiteCode) (rd : ReleaseRoots c.base.params) (pt : SourcePt) (act : ActId) :
    RowFinishes Check (Code.rowAt c pt act) := by
  refine c.rowAt_cases pt act (K := RowFinishes Check) ?_ (source rd _ _ _ _ _)
    (fun _ => plain c rd _ _) (.finish _ trivial)
    (fun w => w.handBack_finishes act trivial) ?_ ?_
  · intro s _
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _ trivial
      | exact readRefs_finishes _ (fun _ => .finish _ trivial) _ _
      | split
  · intro caller _ _ _
    exact memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => trivial
  · intro w _ _
    exact w.row_finishes act (member w act) (plain c.marking ⟨rd.edge, rd.part⟩ _ _)

end Scope

theorem scopeRoots {code : Started SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId}
    {s t : Store} {events : List RowEvent} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : SourcePt}
    (rd : ReleaseRoots code.code.base.params)
    (path : RowPrefix r (Code.rowAt code pt act) s (.finish (.scopeExit ends rel next)) t events) :
    ∀ x ∈ rel, ∃ a name, x.1.root = .binding a name := by
  have ran : execRow r (Code.rowAt code.code pt act) s [] = .ok t events (.scopeExit ends rel next) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  exact own_execRow_finishes r (Scope.atPoint code.code rd pt act) ran

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.bodyReleases
#print axioms Kernel.MemberEntry.scopeRoots
