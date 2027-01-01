module

public import Whitefoot.DescribeProof.KnownReferents.ExactWalks
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# Where each run of a function's bindings starts (part L8, #2272)

Every state of an accepted program, and every state on the way through a list of its acts,
holds an `ExactRun` for each binding of a run whose start the source fixes
(`runs_states`, `runs_along`). The induction is that of `good_states`: a call, a loop's
header and a join keep the versions of these bindings and the nodes below them.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open RootTypes (Measured entryLists PartList Fixed Want)
open _root_.Kernel.DescribeProof.Formed

/-- The type of a function's root, a binding or what a binding refers to: the one each
row of the function wants it to have. -/
structure RootTyped {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (r : String) (ty : σ.Ty) : Prop where
  binding : r ∈ bindingRoots f → Fixed prm sp src f r ty
  referent : ∀ b ∈ bindingRoots f, r = referentName b → ∃ t, Fixed prm sp src f b t ∧ σ.referent t = some ty

theorem RootTyped.one {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} (map : RootTypes.MapGiven prm sp src f rootTy pageTy)
    {r : String} {t u : σ.Ty} (known : r ∈ bindingRoots f ∨ ∃ b ∈ bindingRoots f, r = referentName b)
    (ht : RootTyped prm sp src f r t) (hu : RootTyped prm sp src f r u) : t = u := by
  rcases known with here | ⟨b, here, eq⟩
  · exact Option.some.inj ((ht.binding here _ _ map).symm.trans (hu.binding here _ _ map))
  · obtain ⟨t', ft, rt⟩ := ht.referent b here eq
    obtain ⟨u', fu, ru⟩ := hu.referent b here eq
    obtain rfl := Option.some.inj ((ft _ _ map).symm.trans (fu _ _ map))
    exact Option.some.inj (rt.symm.trans ru)

variable {R : Reader} {prog : SourceProgram} {f : SourceFn}

/-- What the source fixes of the bindings of `f` in the program `prog`. -/
abbrev fixesOf (R : Reader) (prog : SourceProgram) (f : SourceFn) : Fixes :=
  sourceFixes (R.params prog) (R.source prog) (R.stateParams prog) f

/-- Each binding of a run of `f` holds a run whose start is a fixed place. -/
def RunsIn (R : Reader) (prog : SourceProgram) (f : SourceFn) (st : State (R.setting prog)) : Prop :=
  Runs (fixesOf R prog f) (RootTyped (R.params prog) (R.stateParams prog) (R.source prog) f) st

theorem run_no_part (reads : R.Reads prog) (hf : f ∈ (R.source prog).fns) {r : String}
    (run : (fixesOf R prog f).run r) : ¬ (fixesOf R prog f).part r :=
  RunOf.no_part reads hf run

/-- Each state on the way through a list of acts of a function has the types of its roots. -/
theorem list_typed (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {o : Option (State (R.setting prog))} {acts : List (Act (R.setting prog))}
    {st : State (R.setting prog)} (part : PartList R prog f (p, o, acts)) (at_ : o = some st)
    (formed : st.actsFormed acts = true) :
    AtParts st acts (RootTypes.Typed (RootTyped (R.params prog) (R.stateParams prog) (R.source prog) f)) := by
  intro pre post eq r ty typed
  have want := ((RootTypes.part_coded R prog accepts reads laws hf).2 _ part).2 st at_ formed pre post eq
  exact ⟨(want.2 r ty typed).binding, (want.2 r ty typed).referent⟩

theorem list_runs (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {o : Option (State (R.setting prog))} {acts : List (Act (R.setting prog))}
    {st : State (R.setting prog)} (part : PartList R prog f (p, o, acts)) (at_ : o = some st)
    (formed : st.actsFormed acts = true) (walks : Walks (fixesOf R prog f) acts) (wf : WF st)
    (g : Good (fixesOf R prog f) st) (runs : RunsIn R prog f st) : AtParts st acts (RunsIn R prog f) :=
  walks.runs laws (source_sound accepts reads laws f hf) (fun _ run => run_no_part reads hf run) wf g formed
    (list_typed accepts reads laws hf part at_ formed) runs

theorem runs_measured {a b : State (R.setting prog)} (laws : StateLaws (R.setting prog)) (m : Measured a b) (wf : WF a)
    (runs : RunsIn R prog f a) : RunsIn R prog f b :=
  (m (fun t => WF t ∧ RunsIn R prog f t) (fun _ h =>
    have more := readMeasures_more laws h.1
    ⟨more.wf, h.2.same (same_quiet more.quiet)⟩) ⟨wf, runs⟩).2

/-- The state of each point holds, for each binding of a run whose start the source fixes,
a run that starts there. -/
theorem runs_states (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog)) :
    ∀ p st, stateAt (R.symbolic prog) (R.derives prog) p = some st →
      ∀ f ∈ (R.source prog).fns, p.fn = f.name → RunsIn R prog f st := by
  intro p st h
  refine (RootTypes.code_induction (acceptedCodeFormed R prog accepts reads)
    (fun p st => ∀ f ∈ (R.source prog).fns, p.fn = f.name → RunsIn R prog f st) (fun p _ st h came f hf fn => ?_)
    p st h).2.2
  have states := good_states (G := fixesOf R prog) accepts reads laws (source_sound accepts reads laws)
    (source_walks R prog accepts reads laws)
  have S := source_sound accepts reads laws f hf
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨i, mem⟩ := stated_entry reads h
  have inside := in_part reads hf mem fn
  have I := (part_walks R prog (source_walks R prog accepts reads laws f hf) entry).1 _ inside
  have lists : ∀ x ∈ entryLists (R.symbolic prog) (R.derives prog) i, PartList R prog f x :=
    fun x hx => .inl ⟨_, inside, hx⟩
  rw [into_entry (table_nodup R prog reads) mem] at came
  -- What holds after the acts `as` that start in the state of the point `q`.
  have after : ∀ {q : SPt} {as : List (Act (R.setting prog))} {s : State (R.setting prog)},
      PartList R prog f (q, stateAt (R.symbolic prog) (R.derives prog) q, as) →
      stateAt (R.symbolic prog) (R.derives prog) q = some s → q.fn = f.name → Walks (fixesOf R prog f) as →
      s.actsFormed as = true → RunsIn R prog f s →
      (WF (s.applyAll as) ∧ Good (fixesOf R prog f) (s.applyAll as)) ∧ RunsIn R prog f (s.applyAll as) := by
    intro q as s part hs here walks formed runs
    have g := states q s hs f hf here
    exact ⟨walks.done laws S g.1 g.2 formed,
      (list_runs accepts reads laws hf part hs formed walks g.1 g.2 runs).all⟩
  cases i with
  | entry sig =>
    refine runs_measured laws came.2 (good_entry laws came.1 I).1 fun r ver run hv => ?_
    exact absurd hv (entry_no_run laws came.1 I run)
  | step q acts =>
    obtain ⟨s, hs, hP, formed, m⟩ := came
    have done := after (lists _ List.mem_cons_self) hs I.1 I.2 formed (hP f hf I.1)
    exact runs_measured laws m done.1.1 done.2
  | join j fk ins =>
    obtain ⟨fs, sts, hj, each, m⟩ := came
    have all : ∀ s ∈ sts, (WF s ∧ Good (fixesOf R prog f) s) ∧ RunsIn R prog f s := by
      intro s hs
      obtain ⟨x, hx, t, ht, hP, formed, rfl⟩ := each s hs
      exact after (lists _ (List.mem_map.2 ⟨x, hx, rfl⟩)) ht (I x hx).1 (I x hx).2 formed (hP f hf (I x hx).1)
    obtain ⟨joined, first, mem, nodes, same⟩ := join_good laws S hj fun s hs => (all s hs).1
    refine runs_measured laws m joined.1 fun r ver run hv => ?_
    obtain ⟨x, ty, ts, fixed, value⟩ := (all first mem).2 r ver run (same r ver (.inr (.inr run)) hv)
    exact ⟨x, ty, ts, fixed.kept nodes, value.kept nodes⟩
  | header q acts hd =>
    obtain ⟨n, s, hs, hP, formed, hh, m⟩ := came
    have done := after (lists _ List.mem_cons_self) hs I.1.1 I.1.2 formed (hP f hf I.1.1)
    have head := header_same laws (R.derives prog) done.1.1 I.2 hh
    exact runs_measured laws m head.1 (done.2.same head.2)
  | continuation q before info more =>
    obtain ⟨s, hs, hP, h1, h2, h3, m⟩ := came
    have done := after (lists _ List.mem_cons_self) hs I.1 I.2.1 h1 (hP f hf I.1)
    have call := call_same laws done.1.1 done.1.2 h2
    have good := good_call laws S done.1.1 done.1.2 h2
    have last := list_runs accepts reads laws hf (lists _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by rw [hs]; rfl) h3 I.2.2 good.1 good.2 (done.2.same call.2)
    exact runs_measured laws m (RootTypes.applyAll_wf laws good.1 h3) last.all
  | invariant q acts inv site =>
    obtain ⟨s, hs, hP, formed, m⟩ := came
    have done := after (lists _ List.mem_cons_self) hs I.1 I.2 formed (hP f hf I.1)
    have quiet := RootTypes.invariant_quiet laws (R.derives prog) done.1.1 inv site
    exact runs_measured laws m quiet.2 (done.2.same (same_quiet quiet.1))

/-- It holds as well in each state on the way through a list of acts. -/
theorem runs_along (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {st : State (R.setting prog)} {acts : List (Act (R.setting prog))}
    (mem : (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) (fn : p.fn = f.name) :
    AtParts st acts (RunsIn R prog f) := by
  have S := source_sound accepts reads laws f hf
  have formed := transfers_formed R prog accepts reads p st acts mem
  have walks := transfer_walks (G := fixesOf R prog) reads (source_walks R prog accepts reads laws) hf mem fn
  have start := good_along (G := fixesOf R prog) accepts reads laws (source_sound accepts reads laws)
    (source_walks R prog accepts reads laws) hf p st acts [] acts mem fn rfl
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  have here := ((RootTypes.part_coded R prog accepts reads laws hg).2 _ part).1
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf (here.symm.trans fn)
  subst same
  refine list_runs accepts reads laws hf part rfl formed walks start.1 start.2 ?_
  have plain : ∀ {q : SPt} {as : List (Act (R.setting prog))},
      (p, some st, acts) = (q, stateAt (R.symbolic prog) (R.derives prog) q, as) → RunsIn R prog g st := by
    intro q as e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    obtain ⟨h, _⟩ := Prod.mk.inj e
    exact runs_states accepts reads laws q st h.symm g hf ((congrArg SPt.fn ep.symm).trans fn)
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ | header q as _ => exact plain (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain e
      -- The second list starts in the continuation, after the argument acts and the call.
      obtain ⟨sig, entry, _⟩ := reads.entry g hf
      have I := (part_walks R prog (source_walks R prog accepts reads laws g hf) entry).1 _ ht
      obtain ⟨_, _, _, _, placed, table, _⟩ := RootTypes.part_placed R prog accepts reads laws hf
      have ht' := ht
      rw [table] at ht'
      obtain ⟨last, hl⟩ := placed.stated _ ht'
      obtain ⟨s, hs, _, hb, hi, _⟩ := placed.came ht' hl
      have e : (p, some st, acts) = (q, (stateAt (R.symbolic prog) (R.derives prog) q).map
          (fun t => callContinuation _ (t.applyAll before) info), after) := List.mem_singleton.1 hx
      rw [hs, Option.map_some] at e
      obtain ⟨_, e⟩ := Prod.mk.inj e
      obtain ⟨es, _⟩ := Prod.mk.inj e
      have g0 := good_states (G := fixesOf R prog) accepts reads laws (source_sound accepts reads laws)
        (source_walks R prog accepts reads laws) q s hs g hf I.1
      have before_ := (list_runs accepts reads laws hf (.inl ⟨_, ht, List.mem_cons_self⟩) hs hb I.2.1 g0.1 g0.2
        (runs_states accepts reads laws q s hs g hf I.1)).all
      have done := I.2.1.done laws S g0.1 g0.2 hb
      rw [Option.some.inj es]
      exact before_.same (call_same laws done.1 done.2 hi).2
  · exact plain e
  · exact plain e

end Kernel.DescribeProof.KnownReferents
