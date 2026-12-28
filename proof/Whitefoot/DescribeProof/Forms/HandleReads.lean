import Whitefoot.DescribeProof.Forms.Entering
import Whitefoot.DescribeProof.Forms.SecondRow
import Whitefoot.DescribeProof.Expressions.RowReads

/-!
# Reading the handles before the wait (part L8, #2123)

An operation can stop the row while it computes a handle place. Each
earlier handle contributes its walk and one read to the prefix of acts
and to the records at which the next walk starts.
-/

namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StateProof.Growing

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {st : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)}
  {done : List (Act (R.setting src))} {acc : List RowEvent}

private theorem does_handle (row : Evaluates R src env start m prior s f st strand fn tree rd fuel id)
    (plain : strand.reach.redirect = []) (known : ReferentsKnown st)
    {q : PlaceAt} {r name : String} (root : q.root = some r) (direct : q.through = none)
    (along : Along R src m prior s f st inputs done a held)
    (edge : OnEdge R src f st (done ++ [.read name r q.path]))
    {p : Place} {k : ObjId → Row SourcePt}
    (names : ∀ v, held v → CoversUnder (R.setting src) (st.applyAll done) a v →
      a.store.placeExists p = true → q.InUse (st.applyAll done) [.read name r q.path] →
        q.Is (st.applyAll done) a v p)
    (stood : Stood R src m s f st strand (.read p fun h => match h with
      | .owned (.handle o) => k o
      | _ => .outside "an atomic statement's handle place that holds no handle") acc done a)
    (more : ∀ o out acc, Along R src m prior s f st inputs (done ++ [.read name r q.path]) a out →
      Stood R src m s f st strand (k o) acc (done ++ [.read name r q.path]) a →
      Does strand.reach (fun _ _ _ => True) (R.SiteReached src) (k o) a.store acc) :
    Does strand.reach (fun _ _ _ => True) (R.SiteReached src) (.read p fun h => match h with
      | .owned (.handle o) => k o
      | _ => .outside "an atomic statement's handle place that holds no handle") a.store acc := by
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro why stop owner
  simp only [execRow] at stop
  split at stop
  · rename_i v defined got
    have advance := stood.path.step (.read rfl defined got)
    split at stop
    · rename_i o eq
      subst v
      have same : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
      have exists_ := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 defined).1).1
      dsimp only at exists_ got
      rw [same] at exists_ got
      obtain ⟨after, transfer⟩ := edge
      have all := row.formed _ after transfer
      rw [actsFormed_append, Bool.and_eq_true] at all
      have well := RootTypes.applyAll_wf row.laws row.wellFormed all.1
      have one := all.2
      simp only [State.actsFormed, Bool.and_true] at one
      have read := handle_read_taken row.laws root direct well
        (ReferentsKnown.acts row.laws row.wellFormed all.1 known) one names exists_ got
      refine (more o _ _ (along.step read (fun _ => rfl)) ⟨advance, ?_⟩).2 why stop owner
      apply (validAs_reads (fun e mem => by rw [List.mem_singleton.1 mem]; rfl)).2
      simp only [Act.formedIn, Bool.and_eq_true] at one
      have quiet := (readPlace_wf row.laws well (root := r) (fresh_name one.1.1)
        (subscripts_has (capturePath_subscripts one.1.2))).quiet
      intro x mem
      rw [State.applyAll_append] at mem
      apply stood.valid x
      rw [← quiet.roots]
      exact mem
    · cases stop
      exact absurd owner (by decide +kernel)
  · cases stop
    exact absurd owner (by decide +kernel)

end Kernel.FormsProof
