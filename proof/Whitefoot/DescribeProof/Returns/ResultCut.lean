module

public import Whitefoot.DescribeProof.BodyEdges
public import Whitefoot.EntryReturnStatements

/-!
# Where a continuation writes the result back

A call that ends its row lands as its statement has it (`Landed`). Only an in-place update
takes the result through a reference, and its one write is the first act after the call
(`result_first`). So at the cut before that write the store is the one the call left. The
continuation is any one the code has for the calling point: each comes from an edge of that
point, and keeps the order of the acts of the edge (`continuation_delivered`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallLanding CallEdges FormsProof _root_.Kernel.DescribeProof.Formed

/-- An act that is not among the later acts of a list is the first of any sublist it is in. -/
theorem first_of_sublist {α : Type} {x y : α} {first rest ys : List α} (sub : (first ++ x :: rest).Sublist (y :: ys))
    (no : x ∉ ys) : first = [] ∧ x = y := by
  have inside : x ∈ first ++ x :: rest := List.mem_append_right _ List.mem_cons_self
  rcases List.sublist_cons_iff.1 sub with all | ⟨r, eq, tail⟩
  · exact absurd (all.subset inside) no
  · cases first with
    | nil => exact ⟨rfl, (List.cons.inj eq).1⟩
    | cons z zs =>
      have eq : zs ++ x :: rest = r := (List.cons.inj eq).2
      have later : x ∈ r := eq ▸ List.mem_append_right zs List.mem_cons_self
      exact absurd (tail.subset later) no

section Edge

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt resume : SourcePt} {act : ActId} {ctl : Control SourcePt} {dests : List Place} {ed : SymEdge σ} {c : SymCall σ}
  {t : Tree}

/-- The write of a call's result through a reference is an in-place update's, and the first
act of the continuation. -/
theorem result_first (landed : Delivered prm sp src f pt t act dests ctl resume ed c)
    {after first rest : List (Act σ)} (sub : after.Sublist c.after) {ref : String} {path : SPath} {kind : WriteKind}
    {ver : String} (cut : after = first ++ .through ref path kind ver :: rest) :
    first = [] ∧ ∃ s rd fuel param place next, Rowed f pt t s ∧
      Landed prm src f pt.pos s (.updated param place next) ∧
      ∃ dc nm result site stem before, updateActs rd fuel dc param place nm result site stem =
        some (before, c.info, .through ref path kind ver) := by
  subst cut
  have inside : Act.through ref path kind ver ∈ c.after :=
    sub.subset (List.mem_append_right _ List.mem_cons_self)
  rcases landed.2 with ⟨s, rd, fuel, l, rowed, lands, _, _, edge⟩ | ⟨_, _, _, _, _, _, list, _⟩
  · obtain ⟨taken, gone, split, leaves, takes⟩ := edge.takes
    have no : Act.through ref path kind ver ∉ gone := fun mem => by
      obtain ⟨_, eq, _⟩ := leaves _ mem
      cases eq
    rw [split] at inside sub
    have inside := (List.mem_append.1 inside).resolve_right no
    cases l with
    | bound =>
      obtain ⟨_, rfl⟩ := takes
      cases List.mem_singleton.1 inside
    | listed =>
      obtain ⟨_, _, _, rfl⟩ := takes
      rcases List.mem_append.1 inside with inside | inside
      · rcases List.mem_cons.1 inside with eq | inside
        · cases eq
        · obtain ⟨_, _, inside⟩ := List.mem_flatMap.1 inside
          simp at inside
      · cases List.mem_singleton.1 inside
    | held =>
      have takes : taken = [] := takes
      rw [takes] at inside
      cases inside
    | updated param place next =>
      obtain ⟨dc, nm, result, site, stem, before, put, made, rfl⟩ := takes
      obtain ⟨empty, eq⟩ := first_of_sublist (ys := gone) sub no
      subst eq
      exact ⟨empty, s, rd, fuel, param, place, next, rowed, lands, dc, nm, result, site, stem, before, made⟩
  · obtain ⟨held, _, after⟩ := list.leaves
    rw [after] at inside
    rcases List.mem_append.1 inside with inside | inside
    · obtain ⟨_, _, eq⟩ := List.mem_map.1 inside
      cases eq
    · obtain ⟨_, _, eq⟩ := List.mem_map.1 inside
      cases eq

end Edge

/-- A continuation of the calling point is an edge's whose call the row makes. -/
theorem continuation_delivered {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {f : SourceFn} {t : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop} {ctl : Control SourcePt}
    {dests : List Place} {resume : SourcePt} {store : Store} {events : List RowEvent}
    (returns : Resumes ctl dests resume) (reads : R.Reads src) (here : Here R src m prior s g strand f t st inputs)
    (ran : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] = .ok store events ctl)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after) :
    ∃ ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f g.point, ∃ c, ed.call = some c ∧
      before = ed.acts ∧ info = c.info ∧ after.Sublist c.after ∧
      Delivered (R.params src) (R.stateParams src) (R.source src) f g.point t g.act dests ctl resume ed c := by
  have listed := into_mem into fun _ _ is => nomatch is
  rw [symbolic_table] at listed
  obtain ⟨fn, mem, listed⟩ := List.mem_flatMap.1 listed
  obtain ⟨_, _, entry, table, _⟩ := part_built R src reads fn mem
  obtain ⟨ed, edge, from_, acts, c, called, given, sub⟩ := table_call_after entry (table ▸ listed) rfl
  obtain ⟨at_, named, plain⟩ := edge_from edge
  have source : ed.src = g.point := of_inj plain here.caller (congrArg SPt.fn from_).symm from_.symm
  rw [source] at at_ named
  have same := same_of_nodup_map reads.functionKeys fn mem f here.mem (named.symm.trans here.named)
  subst fn
  rcases here.row ran (fun _ eq => by cases returns <;> cases eq) with row | ⟨_, _, eq⟩
  · rw [row] at ran
    exact ⟨ed, at_, c, called, acts, given, sub, source_lands returns here.fn_ here.named here.caller here.stands
      (RootTypes.stmt_derived reads here.mem here.stands) ran at_ called⟩
  · cases returns <;> cases eq

end Kernel.DescribeProof.Returns
