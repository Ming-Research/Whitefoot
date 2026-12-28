import Fixtures.LoweringWalks
import Fixtures.SecondCaseLowered
import Whitefoot.Concurrency

/-!
# What the second program's rows cannot end with

The program has no `start` statement and no overlap site, so no row of its
lowering starts a context or an overlap site, whatever its reads give. This is
read from the bodies and from the shape of the lowering, with no execution.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture

/-- The control neither starts a context nor an overlap site. -/
def startsNothing : Control OwnFixture.Pt → Bool
  | .start .. | .overlap .. => false
  | _ => true

private def eventStarts : Ev String → Bool
  | .start .. => true
  | _ => false

private abbrev Dull (row : Row OwnFixture.Pt) : Prop := RowFinishes (fun c => startsNothing c = true) row

private theorem callControl_dull (L : Lowered) (f : Nat) (hs : List Held) (dest : List Place)
    (next : OwnFixture.Pt) : startsNothing (callControl L f hs dest next) = true := by
  unfold callControl
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem lastRow_dull (L : Lowered) (c : Ctx String) (b : Body String) (fn : Nat) (act : ActId)
    (node : Node String) (st : AState String) (rel : List (Place × (Owned → List ObjId))) (ends : List String)
    (k : Nat) (e : Ev String) (none : eventStarts e = false) : Dull (lastRow L c b fn act node st rel ends k e) := by
  unfold lastRow
  dsimp only
  split <;> first
    | exact .finish _ rfl
    | exact fin_argsRow _ _ fun _ => .finish _ (callControl_dull _ _ _ _ _)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => by
        try dsimp only
        split <;> first
          | exact .consume _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (callControl_dull _ _ _ _ _)
          | exact .read _ _ fun _ => fin_argsRow _ _ fun _ => .finish _ (callControl_dull _ _ _ _ _)
    | exact fin_leavesRow _ _ fun _ => by
        split <;> first
          | exact .finish _ rfl
          | exact .outside _
    | exact fin_leavesRow _ _ fun _ => .finish _ rfl
    | (simp [eventStarts] at none; done)
    | exact .write _ _ _ (.finish _ rfl)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => .finish _ rfl
    | exact fin_evRow (.finish _ rfl)
    | exact fin_resolveRow fun _ => fin_onePlace fun _ => .read _ _ fun _ => by
        split <;> first
          | exact .finish _ rfl
          | exact .outside _
    | exact fin_handlesRow _ _ fun _ => by
        split <;> first
          | exact fin_writesRow _ _ (.finish _ rfl)
          | exact .outside _

private theorem evsRow_dull (L : Lowered) (c : Ctx String) (b : Body String) (fn : Nat) (act : ActId)
    (node : Node String) (rel : List (Place × (Owned → List ObjId))) (ends : List String) :
    ∀ (k : Nat) (st : AState String) (evs : List (Ev String)), (∀ e ∈ evs, eventStarts e = false) →
      Dull (evsRow L c b fn act node rel ends k st evs)
  | _, _, [], _ => .finish _ rfl
  | i, st, [e], dull => lastRow_dull L c b fn act node st rel ends i e (dull e List.mem_cons_self)
  | i, st, e :: e' :: es, dull => by
    have other : Dull (evRow c b act st i e
        (evsRow L c b fn act node rel ends (i + 1) (evStep c st e).1 (e' :: es))) :=
      fin_evRow (evsRow_dull L c b fn act node rel ends (i + 1) (evStep c st e).1 (e' :: es)
        fun x hx => dull x (List.mem_cons_of_mem _ hx))
    unfold evsRow
    split
    · refine (fin_decisionRow _ _ _).mono fun _ hc => ?_
      obtain ⟨_, rfl⟩ := hc
      rfl
    · exact fin_argsRow _ _ fun _ => .finish _ rfl
    · exact other

private theorem no_starts :
    (secondCaseProg.all fun b => b.nodes.all fun n => n.evs.all fun e => !eventStarts e) = true := by
  decide +kernel

private theorem events_dull {fn j : Nat} {b : Body String} {node : Node String}
    (hb : secondCaseLowered.prog[fn]? = some b) (hn : b.nodes[j]? = some node) :
    ∀ e ∈ node.evs, eventStarts e = false := by
  intro e he
  have h1 := List.all_eq_true.1 no_starts b (List.mem_of_getElem? hb)
  have h2 := List.all_eq_true.1 h1 node (List.mem_of_getElem? hn)
  simpa using List.all_eq_true.1 h2 e he

private theorem nodeRow_dull (fn j : Nat) (act : ActId) : Dull (nodeRow secondCaseLowered fn j act) := by
  unfold nodeRow
  split
  · exact .outside _
  · split
    · dsimp only
      first
        | exact evsRow_dull _ _ _ fn act _ _ _ _ _ _ (events_dull ‹_› ‹_›)
        | (split
           exact evsRow_dull _ _ _ fn act _ _ _ _ _ _ (events_dull ‹_› ‹_›))
    · exact .outside _

private theorem patchRow_dull {f : Place → Held → Held} {row : Row OwnFixture.Pt} (h : Dull row) :
    Dull (patchRow f id row) := by
  induction h with
  | read p k _ ih => exact .read p _ ih
  | consume p k _ ih => exact .consume p _ ih
  | write p v next _ ih => exact .write p _ _ ih
  | claim p u k _ ih => exact .claim p u _ ih
  | outside why => exact .outside why
  | finish c hq => exact .finish c hq

private theorem patches_op {pt : OwnFixture.Pt} {g : Row OwnFixture.Pt → Row OwnFixture.Pt}
    (mem : (pt, g) ∈ secondCaseLowered.patch) : ∃ x op, g = opPatch x op := by
  change (pt, g) ∈ secondCasePatches wrapAdd at mem
  simp only [secondCasePatches, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with h | h | h | h | h | h | h | h | h <;> exact ⟨_, _, h.2⟩

private theorem rowAt_dull (pt : OwnFixture.Pt) (act : ActId) : Dull (Code.rowAt secondCaseLowered pt act) := by
  change Dull (secondCaseLowered.rowAt pt act)
  unfold Lowered.rowAt
  split
  · rename_i g found
    obtain ⟨x, op, rfl⟩ := patches_op (List.mem_of_find?_eq_some found)
    exact patchRow_dull (nodeRow_dull _ _ act)
  · exact nodeRow_dull _ _ act

/-- No row of the program starts a context or an overlap site. -/
theorem row_starts_nothing {pt : OwnFixture.Pt} {act : ActId} {r : StrandReach} {s s' : Store}
    {accs : List RowEvent} {ctl : Control OwnFixture.Pt}
    (h : execRow r (Code.rowAt secondCaseLowered pt act) s [] = .ok s' accs ctl) : startsNothing ctl = true :=
  own_execRow_finishes r (rowAt_dull pt act) h

theorem start_values : StartArgsAreValues secondCaseLowered :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => absurd (row_starts_nothing h) Bool.false_ne_true

end SecondCaseRuns.LoweredWalk
