module

public import Whitefoot.DescribeProof.Expressions.WaitingPrefix
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.KnownReferents.Atomic
public import Whitefoot.DescribeProof.SiteReturns

/-!
# Every handle a waiting strand finds again (#2225)

A waiting strand's repeated lookup is compared with its row at the begin,
and each symbolic prefix with the waiting machine. The prefix changes the
store at the statement's bindings and states. The lookup reads neither: the
bindings are written after it, and nothing selects a state's fallback name.

`handles_read_at` takes the steps that led to the waiting machine (`LandsAt`),
and `handlesRead_of_waiting` applies it at every described machine of a run.
-/

@[expose] public section


namespace Kernel.DescribeProof

open WaitingCuts StrandLocal

/-- The name the symbolic code gives an opened state is reserved. -/
theorem opened_reserved (x : String) (pos : SPos) : ¬ OpenName (referentName (binderName x pos)) := by
  intro open_
  have chars : (referentName (binderName x pos)).toList = (binderName x pos).toList ++ ['^'] := by
    rw [referentName, String.toList_append, show "^".toList = ['^'] by decide]
  have marked : '@' ∈ (referentName (binderName x pos)).toList := by
    rw [chars, RootTypes.binder_chars]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have last : (referentName (binderName x pos)).toList.getLast? = some '^' := by
    rw [chars, List.getLast?_concat]
  have named : namesOpened (referentName (binderName x pos)) = true := by
    unfold namesOpened
    rw [last, List.contains_iff_mem.mpr marked]
    decide
  rw [open_.bound] at named
  cases named

/-- The roots a statement's acts install are distinct where its binders are. -/
private theorem names_nodup : ∀ {l : List String}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, b ≠ referentName a) →
    (l.flatMap fun b => [referentName b, b]).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, once, apart => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp once
    have mine : a ≠ referentName a := apart a List.mem_cons_self a List.mem_cons_self
    have later := names_nodup rest fun x hx y hy =>
      apart x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    refine List.nodup_cons.mpr ⟨fun mem => ?_, List.nodup_cons.mpr ⟨fun mem => ?_, later⟩⟩
    · rcases List.mem_cons.mp mem with eq | mem
      · exact mine eq.symm
      obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp mem
      rcases List.mem_cons.mp mem with eq | mem
      · have eq := congrArg referentBinding eq
        rw [referentBinding_referentName, referentBinding_referentName] at eq
        exact fresh (Option.some.inj eq ▸ hb)
      · exact apart a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (List.mem_singleton.mp mem).symm
    · obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp mem
      rcases List.mem_cons.mp mem with eq | mem
      · exact apart b (List.mem_cons_of_mem _ hb) a List.mem_cons_self eq
      · exact fresh (List.mem_singleton.mp mem ▸ hb)

/-- Once the base name has resolved, a final dereference reads the
reference and follows its target without consulting any more names. -/
private theorem final_deref_scope {prm : RowParams} {src : Source} {act : ActId}
    {outer : List (String × String)} (inner : List (String × String))
    {n : Nat} {p : KeyedPlace} {step : Tree} {tok : Tok} (leaf : step.kids = [.leaf tok])
    {k : KeyedPlace → Row SourcePt} :
    withSteps prm src act outer (n + 1 + 1) p [step] k =
      withSteps prm src act inner (n + 1 + 1) p [step] k := by
  conv => lhs; rw [withSteps]
  conv => rhs; rw [withSteps]
  simp only [leaf]
  refine congrArg (Row.read p.place) (funext fun h => ?_)
  cases h with
  | ref q ks =>
    show withSteps prm src act outer (n + 1) { place := q, keys := ks } [] k =
      withSteps prm src act inner (n + 1) { place := q, keys := ks } [] k
    rw [withSteps, withSteps]
  | range => rfl
  | owned => rfl

/-- The reads of a waiting handle at each symbolic prefix. Coverage gives the
valuation at the cut, and no expression theorem is used. -/
theorem handles_read_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : RunsCovered)
    (tries : AttemptsMatch w src env start received)
    (rows : ∀ n ∈ prior, RowsStayLocalIn (R.started src start received) env n)
    (so : DescribedSoFar (R := R) src env start received m prior) : HandlesRead R src env start m prior := by
  intro live s f strand callers o header seen next found idle mode
    frames fn fn_ tree rd fuel q written reads x p member walked name acts at_ _ later st a held row
  obtain ⟨caller, phase, stmt, state, stands, kind, here⟩ := waiting_origin h covered so found mode frames fn_
  have hf := List.mem_of_find?_eq_some fn_
  obtain ⟨rfl, rfl, scope⟩ := target_scope h.reads hf stands kind reads member walked fun mem =>
    handle_scope_at h.accepts h.reads caller fn_ stands phase kind here mem
  have plain : ∀ g, Ready m s g → g.point.caller = none := by
    rintro g ⟨_, y, there, _, _, run, _⟩
    obtain rfl := Option.some.inj (found.symm.trans there)
    rw [mode] at run
    cases run
  have outer : HandleReads m f.readAct a.store
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (stmt.stmt.tokens.length * 4 + 8) p fun _ => .outside "end of handle resolution") := by
    refine waiting_lookup_at h tries rows so.execution live found idle mode frames phase fn_ stands kind member
      fun place near apart open_ v got => ?_
    have names : namesAt stmt.stmt f.point.pos = ((atomicTargets stmt.stmt).map fun t =>
        binderName t.1 (f.point.pos ++ [0])).flatMap fun b => [referentName b, b] := by
      simp only [namesAt, atomicBindings, List.flatMap_map]
    refine cut_reads h covered so plain caller fn_ stands phase kind row ?_ place near ?_ v got
    · rw [names]
      refine names_nodup (KnownReferents.atomic_names (h.reads.keys fn hf) stands kind) fun a _ b hb => ?_
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
      exact RootTypes.binder_no_referent _ _ _
    · rw [names]
      intro y mem root
      obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp mem with rfl | mem
      · exact FormsProof.open_root (opened_reserved _ _) open_ root
      · rw [List.mem_singleton.mp mem] at root
        exact apart z hz root
  rcases scope with names | ⟨bare, same⟩
  · rwa [names]
  unfold barePlace at bare
  split at bare
  · rename_i y kids
    rw [show stmt.stmt.tokens.length * 4 + 8 = stmt.stmt.tokens.length * 4 + 6 + 1 + 1 from rfl, withPlace]
    simp only [kids]
    split
    · rw [withSteps, HandleReads]
      trivial
    · split
      · rw [withSteps, HandleReads]
        trivial
      · rw [HandleReads]
        trivial
  · rename_i y step kids
    unfold isReferentStep at bare
    split at bare
    · rename_i tok leaf
      simp only [handleScope, kids, beq_iff_eq] at same
      rw [show stmt.stmt.tokens.length * 4 + 8 = stmt.stmt.tokens.length * 4 + 5 + 1 + 1 + 1 from rfl,
        withPlace] at outer ⊢
      simp only [kids] at outer ⊢
      rw [same] at outer
      cases lookup : rd.names.lookup y.text with
      | none =>
        simp only [lookup] at outer
        cases value : (R.params src).constant (R.source src) y.text with
        | none => simp only [value] at outer; exact outer
        | some v =>
          simp only [value] at outer
          rw [final_deref_scope rd.names leaf] at outer
          exact outer
      | some r =>
        simp only [lookup] at outer
        rw [final_deref_scope rd.names leaf] at outer
        exact outer
    · cases bare
  · cases bare

/-- The same at every described machine of a run. -/
theorem handlesRead_of_waiting (covered : RunsCovered) : EveryDescribed HandlesRead := by
  intro R w permits src env start received h free m prior so
  exact handles_read_at (h.lands free so.execution) covered (h.tries free)
    (fun n _ => SiteSteps.rows_local (P := SourcePt) h.contexts.places free n) so

/-- `handles_of_reads` with the reads given by its own coverage. -/
theorem handles_of_waiting (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) :
    EveryDescribed HandlesTake :=
  handles_of_reads places forms entries selections covered formed typed ways selects refs known led keys others
    (handlesRead_of_waiting covered)

end Kernel.DescribeProof
