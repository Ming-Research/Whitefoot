module

public import Whitefoot.DescribeProof.Forms.Entering
public import Whitefoot.DescribeProof.Forms.SecondRow
public import Whitefoot.DescribeProof.Expressions.RowReads

/-!
# Reading the handles before the wait (part L8, #2123)

An operation can stop the row while it computes a handle place. Each
earlier handle contributes its walk and one read to the prefix of acts
and to the records at which the next walk starts.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StateProof.Growing

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {st : State (R.setting src)} {inputs held : SValuation → Prop} {a : ArrivalAt (R.setting src)}
  {done : List (Act (R.setting src))} {acc : List RowEvent}

private theorem lookup_path {σ : StateSetting} {q : PlaceAt} {name : String} {act : Act σ}
    (reading : q.reading name = some act) : ∃ path ∈ q.paths, act.place? = some path := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at reading
    subst act
    exact ⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, root], rfl⟩
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at reading
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
      subst act
      exact ⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, root, through], rfl⟩

private theorem does_handle (row : Evaluates R src env start m prior s f st strand fn tree rd fuel id)
    (measure : rd.measure = measured? (R.params src) (R.source src))
    {p : Tree} (typed : (f.point.pos, placeExpr p) ∈ typedExprs fn) (place : p.prod = "place")
    {name : String} {acts : List (Act (R.setting src))} {q : PlaceAt} {act : Act (R.setting src)}
    (gives : placeActs rd name fuel p = some (acts, q)) (reading : q.reading name = some act)
    (along : Along R src m prior s f st inputs done a held)
    (edge : OnEdge R src f st (done ++ (acts ++ [act])))
    {k : ObjId → Row SourcePt}
    (stood : Stood R src m s f st strand
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place fun h => match h with
        | .owned (.handle o) => k o
        | _ => .outside "an atomic statement's handle place that holds no handle") acc done a)
    (more : ∀ o b out acc, Along R src m prior s f st inputs (done ++ (acts ++ [act])) b out →
      Stood R src m s f st strand (k o) acc (done ++ (acts ++ [act])) b →
      Does strand.reach (fun _ _ _ => True) (R.SiteReached src) (k o) b.store acc) :
    Does strand.reach (fun _ _ _ => True) (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place fun h => match h with
        | .owned (.handle o) => k o
        | _ => .outside "an atomic statement's handle place that holds no handle") a.store acc := by
  let next : Held → Row SourcePt := fun h => match h with
    | .owned (.handle o) => k o
    | _ => .outside "an atomic statement's handle place that holds no handle"
  obtain ⟨fin, walk, passes⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel p a.store
  have before := along.inRow stood.valid.validWith edge
  cases fin with
  | stops why =>
    have took := row.expressions.places s f strand row.ordinary row.ready row.at_ fn row.fn_ tree rd fuel f.point.pos id
      row.reads fuel (Nat.le_refl _) p place (.inl typed) .plain name acts q gives [act] _ a held acc before
      ⟨fun z => .read z.place next, a.store, stood.path, keepsComplete_refl _⟩ _ walk
    rw [← List.append_assoc] at edge
    obtain ⟨path, mem, at_⟩ := lookup_path reading
    have stop := (walked along (Formed.place_rootless gives) edge.before
      (fun _ => ⟨act, path, mem, at_, edge⟩) took).2
    exact does_walk walk (by intro _ _ _ eq; cases eq) stop
  | gives t events z =>
    refine does_walk walk ?_ (by intro _ eq; cases eq)
    intro u es y eq
    cases eq
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro why stop owner
    change execRow strand.reach (.read z.place next) t (acc ++ events) = .stuck why at stop
    rw [execRow] at stop
    split at stop
    · rename_i value defined got
      have path := (prefix_after stood.path (passes (fun z => .read z.place next))).step (.read rfl defined got)
      obtain ⟨i, rfl⟩ : ∃ i, value = .owned (.handle i) := by
        cases value with
        | owned u =>
          cases u with
          | handle i => exact ⟨i, rfl⟩
          | _ => cases stop; exact absurd owner (by decide +kernel)
        | _ => cases stop; exact absurd owner (by decide +kernel)
      have full := lookup_walk (i := i) walk defined got
      obtain ⟨b, out, taken, same, left⟩ := row.expressions.handleValue s f strand row.at_ fn row.fn_ tree rd fuel
        row.reads measure p place typed name acts q gives act reading _ _ _ acc before
        (.inl ⟨row.ordinary, row.ready, next, stood.path⟩) _ _ _ full
      have rootless := Formed.rootless_append (Formed.place_rootless gives)
        (Formed.rootless_cons (Formed.reading_rootless _ _ _ reading) Formed.rootless_nil)
      have after := along.step taken (places_stay taken rootless)
      rw [← same] at stop path
      refine (more i b out _ after ⟨path, ?_, ?_⟩).2 why stop owner
      · rw [State.applyAll_append, List.append_assoc]
        exact left.2.1 stood.valid
      · rw [State.applyAll_append, List.append_assoc]
        exact left.2.2 stood.entries
    · cases stop
      exact absurd owner (by decide +kernel)

/-- The acts up to an operation failure while looking up any one of the
targets suffice. No assumption about a later handle is needed. -/
theorem does_handles (row : Evaluates R src env start m prior s f st strand fn tree rd fuel id)
    (measure : rd.measure = measured? (R.params src) (R.source src))
    {inner : List (String × String)}
    {tag : Nat → String → String} {ps : List Tree} {i : Nat} {acts : List (Act (R.setting src))}
    (inside : ∀ p ∈ ps, (f.point.pos, placeExpr p) ∈ typedExprs fn ∧ p.prod = "place")
    (made : handleReads inner rd fuel tag (ps.zipIdx i) = some acts)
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
    · obtain ⟨act, reading, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.1 made
      obtain rfl := Option.some.inj eq
      have all : OnEdge R src f st (done ++ (walk ++ [act]) ++ tail) := by
        rw [List.append_assoc, List.append_assoc, List.singleton_append]
        exact edge
      obtain ⟨seen, place⟩ := inside p List.mem_cons_self
      rw [withHandles] at stood ⊢
      refine does_handle row measure seen place gives reading along all.before
        (k := fun o => withHandles (R.params src) (R.source src) f.readAct rd.names fuel ps
          fun os => k (o :: os)) stood ?_
      intro o b out acc' along'' stood''
      exact ih (fun t mem => inside t (List.mem_cons_of_mem _ mem)) rest along'' all stood''
        (fun os => finish (o :: os))
    · cases made

end Kernel.FormsProof
