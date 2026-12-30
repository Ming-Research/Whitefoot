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
    (plain : strand.reach.redirect = []) (known : FormalsNamed st)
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
    · have same : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
      have exists_ := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 defined).1).1
      dsimp only at exists_ got
      rw [same] at exists_ got
      obtain ⟨after, transfer⟩ := edge
      have all := row.formed _ after transfer
      rw [actsFormed_append, Bool.and_eq_true] at all
      have initial := wellFormed_iff.1 row.wellFormed
      have well := RootTypes.applyAll_wf row.laws initial all.1
      have one := all.2
      simp only [State.actsFormed, Bool.and_true] at one
      have read := handle_read_taken row.laws root direct well.wellFormed
        (FormalsNamed.acts row.laws initial all.1 known) one names exists_ got
      refine (more _ _ _ (along.step read (fun _ => rfl)) ⟨advance, ?_⟩).2 why stop owner
      rw [validAs_reads (fun e mem => by rw [List.mem_singleton.1 mem]; rfl)]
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

/-- The acts up to an operation failure while looking up any one of the
targets suffice. No assumption about a later handle is needed. -/
theorem does_handles (row : Evaluates R src env start m prior s f st strand fn tree rd fuel id)
    (plain : strand.reach.redirect = []) (known : FormalsNamed st)
    {tag : Nat → String → String} {ps : List Tree} {i : Nat} {acts : List (Act (R.setting src))}
    (inside : ∀ p ∈ ps, Walked fn f.point.pos id p ∧ p.prod = "place")
    (made : handleReads rd fuel tag (ps.zipIdx i) = some acts)
    (along : Along R src m prior s f st inputs done a held)
    (edge : OnEdge R src f st (done ++ acts))
    {k : List ObjId → Row SourcePt}
    (stood : Stood R src m s f st strand
      (withHandles (R.params src) (R.source src) f.readAct rd.names fuel ps k) acc done a)
    (finish : ∀ os t acc, Does strand.reach (fun _ _ _ => True) (R.SiteReached src) (k os) t acc) :
    Does strand.reach (fun _ _ _ => True) (R.SiteReached src)
      (withHandles (R.params src) (R.source src) f.readAct rd.names fuel ps k) a.store acc := by
  induction ps generalizing i acts done a held acc k with
  | nil => exact finish [] _ _
  | cons p ps ih =>
    rw [List.zipIdx_cons, handleReads] at made
    obtain ⟨⟨walk, q⟩, gives, made⟩ := Option.bind_eq_some_iff.1 made
    dsimp only at made
    split at made
    · rename_i r root direct
      obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.1 made
      obtain rfl := Option.some.inj eq
      let act : Act (R.setting src) := .read (tag i "handle") r q.path
      have all : OnEdge R src f st (done ++ walk ++ [act] ++ tail) := by
        rw [List.append_assoc, List.append_assoc, List.singleton_append]
        exact edge
      obtain ⟨seen, place⟩ := inside p List.mem_cons_self
      rw [withHandles] at stood ⊢
      refine does_place row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads seen .plain place gives along all.before
        (fun _ => ⟨act, ⟨.root r, q.path⟩, by simp [PlaceAt.paths, root], rfl, all.before⟩)
        stood fun place b out acc along' _ stood' names => ?_
      refine does_handle row plain known root direct along' all.before (p := place.place)
        (k := fun o => withHandles (R.params src) (R.source src) f.readAct rd.names fuel ps
          fun os => k (o :: os))
        (fun v holds covers there uses => direct_is direct (names v holds covers there uses)) stood' ?_
      intro o out' acc' along'' stood''
      exact ih (fun t mem => inside t (List.mem_cons_of_mem _ mem)) rest along'' all stood''
        (fun os => finish (o :: os))
    · cases made

end Kernel.FormsProof
