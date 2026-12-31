module

public import Whitefoot.DescribeProof.Expressions.UpdateArguments
public import Whitefoot.DescribeProof.Expressions.Calls
public import Whitefoot.DescribeProof.Expressions.GuardPositions
public import Whitefoot.DescribeProof.Expressions.WaitingHandles

/-!
# Expression walks at a described machine (#2154)

The place walk uses the same induction as the operands of a call. Its
consumer needs the place selected by the paths, while the induction also
tracks the keys of each projection.
-/

@[expose] public section


namespace Kernel.DescribeProof

/-- Extend the checked lookup by the final read. A successful execution
returning a handle cannot end in a reference read. -/
def ExtendsLookup (m : Machine SourcePt) (act : ActId) (t : Store) (r : StrandReach)
    (i : ObjId) (x y : Row SourcePt) : Prop :=
  HandleReads m act t x → ∀ u acc events,
    execRow r y t acc = .ok u events (FormsProof.heldMark (.owned (.handle i))) → HandleReads m act t y

private theorem lookup_relation {m : Machine SourcePt} {act : ActId} {t : Store} {r : StrandReach}
    (plain : r.redirect = []) (i : ObjId) : OperandRelation (ExtendsLookup m act t r i) where
  outside := fun _ safe _ _ _ _ => safe
  consume := by
    intro p k l mark rest safe
    cases safe
  read := by
    intro p k l rest safe u acc events run
    rw [execRow, plain] at run
    split at run
    · rename_i h _ got
      intro v get
      have same : h = v := Option.some.inj (got.symm.trans get)
      subst v
      exact ⟨(safe h got).1, rest h (safe h got).2 _ _ _ run⟩
    · cases run

private theorem handle_values (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake) (others : OthersAndAtomic) : EveryDescribed HandleValueTake := by
  intro R w permits src env start received h free m prior so s f strand found fn fn_ tree rd fuel reads
    measure p isPlace typedP name acts q gives act reading st a held acc row active t events i walk
  let finish : Held → Row SourcePt := fun x => .finish (FormsProof.heldMark x)
  have run : execRow strand.reach
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place finish)
      a.store [] = .ok t ([] ++ events) (FormsProof.heldMark (.owned (.handle i))) :=
    walk finish []
  have none_ : measured? (R.params src) (R.source src) p = none := by
    apply Classical.byContradiction
    intro some_
    exact own_execRow_finishes strand.reach (measured_stops h.reads.places.measures some_ _) run
  have made := CallTaken.old_atom (rd := rd) isPlace (by rw [measure, none_]) gives reading
  have atom : withAtom (Q := SourcePt) (R.params src) (R.source src) f.readAct rd.names (fuel + 1) (.node "atom" [p]) =
      fun k : Held → Row SourcePt =>
        withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun z => .read z.place k := by
    obtain ⟨ps, rfl⟩ := RootTypes.node_of isPlace (by decide)
    exact funext fun k => withAtom_place rfl none_ k
  rw [← atom] at walk
  have noBorrow : borrowedOutright (atomExpr (.node "atom" [p])) = none := by
    obtain ⟨ps, rfl⟩ := RootTypes.node_of isPlace (by decide)
    rfl
  have edge : EdgeOf R src m prior s f ((acts ++ [act]) ++ []) st a held := by
    rw [List.append_nil]
    exact ⟨row.1, row.2.2⟩
  have runs := h.runsAt free (newest_reached so.execution)
  rcases active with ⟨ready, k, path⟩ | ⟨rfl, live, idle, callers, o, header, seen, next, x, mode, frames, target⟩
  · obtain ⟨good, running⟩ := row_runs runs ready found
    have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ good running.2.1 found).1
    let K := rowWalking runs (h.tries free) ready found plain (writes R w permits src env start received h free m prior so) False
    have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
      K fn_ reads (.inl ready) (fun edge => edge) (fun stands => ⟨_, RowAt.valid stands⟩)
      (fun _ {_ _ _} stands => by
        obtain ⟨u, path, _⟩ := RowAt.stands stands
        exact whole R w permits src env start received h free m prior so s f strand ready found u _ path)
    have result := (operands_taken places forms entries selections given (fuel + 1)).1.reads
      _ (Nat.le_refl _) p isPlace typedP .plain _ name _ name made [] st a held acc k edge (given.namesPlaced row)
      (by rw [atom]; exact ⟨⟨_, path, FormsProof.keepsComplete_refl _, False.elim⟩, row.2.1⟩)
    obtain ⟨fin, ran, taken⟩ := (result.resolve_left (fun bad => bad.1 noBorrow)).taken
    have eq := Walks.unique walk ran
    subst fin
    obtain ⟨b, out, steps, same, valid, _⟩ := taken
    exact ⟨b, out, steps, same, valid⟩
  · have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ runs.source live found).1
    let K := handleWalking (R := R) (src := src) (m := m) (s := s) (f := f) (prior := prior) plain
    have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
      K fn_ reads (.inr ⟨live, strand, callers, o, header, seen, next, found, idle, mode, frames⟩)
      (fun edge => edge) (fun stands => ⟨_, HandleAt.valid stands⟩) (fun no => (no trivial).elim)
    have safe := handlesRead_of_waiting covered R w permits src env start received h free m prior so live s f strand
      callers o header seen next found idle mode frames fn fn_ tree rd fuel f.point.pos id reads x p target
      (.inl typedP) name acts q gives [act] st a held row
    have full := (lookup_relation (m := m) (act := f.readAct) (t := a.store) plain i).operands
      (R.params src) (R.source src) f.readAct rd.names fuel
    have valid := full.2.1 p (fun _ => .outside "end of handle resolution") (fun z => .read z.place finish)
      (by
        intro z _ u acc evs ran
        rw [execRow, plain] at ran
        split at ran
        · rename_i value _ got
          intro v get
          have same : value = v := Option.some.inj (got.symm.trans get)
          subst v
          have eq : value = .owned (.handle i) := FormsProof.heldMark_names (P := SourcePt) _ _ (by
            simp only [finish, execRow, RowResult.ok.injEq] at ran
            exact ran.2.2)
          subst value
          exact ⟨fun _ _ => .inl rfl, trivial⟩
        · cases ran) safe _ _ _ run
    have result := (operands_taken places forms entries selections given (fuel + 1)).1.reads
      _ (Nat.le_refl _) p isPlace typedP .plain _ name _ name made [] st a held [] finish edge (given.namesPlaced row)
      (by rw [atom]; exact ⟨valid, (fun _ mem => by cases mem), row.2.1⟩)
    obtain ⟨fin, ran, taken⟩ := (result.resolve_left (fun bad => bad.1 noBorrow)).taken
    have eq := Walks.unique walk ran
    subst fin
    obtain ⟨b, out, steps, same, left, _⟩ := taken
    exact ⟨b, out, steps, same, left⟩

/-- Compose the expression walks given the place step, the formation of references
and of selections and their lengths (#2259), whole selecting sets (#2169), exchanges
(#2224), the targets of direct host borrows (#2231) and correspondence with
the final host event (#2136). #2259
starts from #2200's conditional place step and from `references_form_of`. -/
theorem expressions_of_origin_walks (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (exchange : EveryDescribed RowExchangesAtOrigin) : ExpressionsTakeActs := by
  intro covered formed typed ways selects refs known led keys writes others R w permits src env start received h free m prior so
  refine ⟨values_of_exchange places forms entries selections whole covered formed typed ways selects refs known led keys writes others exchange
      R w permits src env start received h free m prior so, ?_,
    guards_of_reads places forms entries selections covered formed typed ways selects refs known led keys others
      R w permits src env start received h free m prior so,
    handles_of_waiting places forms entries selections covered formed typed ways selects refs known led keys others
      R w permits src env start received h free m prior so,
    handle_values places forms entries selections whole covered formed typed ways selects refs known led keys writes others
      R w permits src env start received h free m prior so,
    callsTake_of_places places forms entries selections whole borrows matchHost covered formed typed ways selects refs known led keys writes others
      R w permits src env start received h free m prior so⟩
  intro s f strand ready found fn fn_ tree rd fuel q written reads n le p isPlace walked origin name acts at_ gives
    later st a held acc row
  rintro ⟨k, u, prefix_, kept⟩ fin walk
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨good, run⟩ := row_runs runs ready found
  have plain := Hold.reach_redirect_nil strand (exitStackOrigins _ _ _ _ _ _ _ good run.2.1 found).1
  let K := rowWalking runs (h.tries free) ready found plain (writes R w permits src env start received h free m prior so) False
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    K fn_ reads (.inl ready) (fun edge => edge) (fun stands => ⟨_, RowAt.valid stands⟩)
    (fun _ {_ _ _} stands => by
      obtain ⟨u, path, _⟩ := RowAt.stands stands
      exact whole R w permits src env start received h free m prior so s f strand ready found u _ path)
  have result := (operands_taken places forms entries selections given fuel).1.places n le p isPlace walked origin n name acts at_ gives
    later st a held acc k ⟨row.1, row.2.2⟩ (given.namesPlaced row) ⟨⟨u, prefix_, kept, False.elim⟩, row.2.1⟩
  obtain ⟨actual, ran, taken⟩ := result.taken
  rw [Walks.unique walk ran]
  cases actual with
  | stops why => exact taken
  | gives t es place =>
    obtain ⟨b, out, steps, same, left, says⟩ := taken
    exact ⟨b, out, steps, same, left, fun v hv cover => (says v hv cover).1⟩

theorem expressions_of_walks (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (exchange : EveryDescribed RowExchanges) : ExpressionsTakeActs :=
  expressions_of_origin_walks places forms entries selections whole borrows matchHost (rowExchanges_at_origin exchange)

#print axioms expressions_of_walks

end Kernel.DescribeProof
