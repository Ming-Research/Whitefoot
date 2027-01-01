module

public import Whitefoot.SafetyProof.SourceTurns

/-!
# The turns that run no row, in the source's names

A strand that owes a release, the end of an object's life or the end of an
activation takes that step before any row, and one the host has answered takes
the answer. Neither step runs a row, and the projected run takes the same one in
the other names (`Before.owedTurn`, `Before.resumeTurn`). An activation a strand
still has to end has no frame, so no member's names move it (`fixed_owed`).
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps DescribeProof.MemberStacks

variable {Ty : Type} {nodes : NodeMap SourcePt Ty} {tests : StrandId → List Held → Test}
  {steps : StrandId → Nat → Nat}

/-- An activation that a strand has yet to end is no longer on a stack, so the
names of the running members leave it as it is. -/
theorem fixed_owed {c : SiteCode} {m : Machine SourcePt} (here : Located c m) {st : Strand SourcePt}
    (mem : st ∈ m.strands) {act : ActId} (owed : .drop act ∈ st.pending) : Fixed (viewNames m.running) act := by
  have due : act ∈ FrameReach.drops st.pending := List.mem_filterMap.mpr ⟨.drop act, owed, rfl⟩
  refine here.unframed ?_
  rintro base ⟨t, ht, f, hf, same, _⟩
  have top : act ∈ FrameReach.owned t := same ▸ owned_frame hf
  have id_ : t.id = st.id := (here.inv.apart t ht st mem act top).1 act (List.mem_append_right _ due) rfl
  have one : t = st := SerialSites.nodup_inj here.inv.nd t ht st mem id_
  subst one
  have once := here.inv.once t ht
  have framed : act ∈ (FrameReach.keys t).map (·.1) :=
    List.mem_map.mpr ⟨FrameReach.key f, List.mem_map_of_mem hf, same⟩
  exact (List.nodup_append.mp once).2.2 act framed act due rfl

namespace Before

variable {b : Started SiteCode} {ty : SourceTyping} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)} {s : StrandId} {st : Strand SourcePt}

/-- A turn at which the strand takes a step it owes. -/
theorem owedTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (found : (ms i).strand? s = some st) {q : Pending} {rest : List Pending} (owed : st.pending = q :: rest) :
    Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  obtain ⟨n', step, next⟩ := B.read.stepOwed (d := InOrder.Program.mk b)
    ⟨viewNames_rootMap _, viewNames_injective _⟩ (namedStack_empty nodes _) readStrand_origin B.orders here.inv.nd
    B.taken B.ready found owed fun act is =>
      fixed_owed here (List.mem_of_find?_eq_some found) (by rw [owed, is]; exact List.mem_cons_self)
  refine ⟨n', tests, step, next, B.tested.kept B.reach B.taken found ?_⟩
  rintro ⟨none_, _⟩
  rw [owed] at none_
  cases none_

/-- A turn at which the strand takes the host's answer to its call and goes on.
The stack is read as it is for the frame's own rows. -/
theorem resumeTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (found : (ms i).strand? s = some st) (owes : st.pending = []) {call : Nat} {dest : Place} {writes : List Place}
    {next next' : SourcePt} {v : Held} (mode : st.mode = .host call dest writes next (some v))
    {a : Frame SourcePt} {as : List (Frame SourcePt)} (frames : st.frames = a :: as)
    {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    (stack : namedStack nodes (viewNames (ms i).running) (a :: as) = y :: ys)
    {L : SourcePt → SourcePt → Prop} {E : SourcePt → Prop}
    (after : Stacks (viewNames (ms i).running) L E (fun q => .own (q.atSite (viewNames (ms i).running)))
      (namedStack nodes (viewNames (ms i).running)) (ms i).counts a as y ys)
    (on : L next next') : Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  have straight : st.redirect = [] := by
    have flat := here.straight st (List.mem_of_find?_eq_some found)
    unfold Strand.reach at flat
    split at flat <;> exact flat
  have goes : namedStack nodes (viewNames (ms i).running) ({ a with point := next } :: as) =
      { y with point := .own (next.atSite (viewNames (ms i).running)) } :: ys :=
    (after.here _ _ on).trans
      (congrArg (fun q => ({ y with point := q } : Frame (InOrder.Point SourcePt)) :: ys) (after.point _ _ on).symm)
  obtain ⟨n', step, more⟩ := B.read.stepResume (d := InOrder.Program.mk b)
    ⟨viewNames_rootMap _, viewNames_injective _⟩ (namedStack_empty nodes _) readStrand_origin B.orders here.inv.nd
    B.taken B.ready found owes straight mode frames stack goes
  refine ⟨n', tests, step, more, B.tested.kept B.reach B.taken found ?_⟩
  rintro ⟨_, runs⟩
  rw [mode] at runs
  cases runs

end Before

#print axioms fixed_owed
#print axioms Before.owedTurn
#print axioms Before.resumeTurn

end Kernel.MemberEntry
