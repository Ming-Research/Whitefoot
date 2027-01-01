module

public import Whitefoot.DescribeProof.Expressions.PlaceThrough

/-!
# A subrange of a run at the cut after its endpoints (#2272)

A run's base can be a reference that holds a run. The cut after both endpoints is then one of
that reference's own cuts (`RunActsOf.through_ends`), so that what the owner of references
says of it holds there: it may be used, and it selects one target (`ThroughCut.target`). The
acts that form the subrange name that reference as its parent (`RunActsOf.parent_named`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Form

variable {σ : StateSetting} {st : State σ} {rd : ActReads σ} {name lo hi x : String} {run : RunBorrow}
  {made : RunSource} {ty : σ.Ty} {form : List (Act σ)}

/-- A division uses its parent either at the empty path or by the
projection preceding the slice. The first act checks the parent's places. -/
theorem RunForm.parent_use {at1 : PlaceAt} {later : List (Act σ)}
    (forms : RunForm rd name run made lo hi ty form) (source : runSource rd run at1 ty = some made)
    (from_ : made.parent = some x) (formed : st.actsFormed form = true) :
    at1.InUse st (form ++ later) := by
  have through := parent_through source from_
  refine ⟨fun none_ => (Option.some_ne_none x (through.symm.trans none_)).elim, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases source
    rcases ways with ⟨_, nil, _⟩ | ⟨_, other⟩
    · exact .inl nil
    rcases other with ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, absent, path, _⟩
    · cases none_.symm.trans from_
    · cases none_.symm.trans from_
    cases forms with
    | known _ _ place => cases absent.symm.trans place
    | part _ _ _ empty => exact .inl (path.symm.trans empty)
    | below y _ _ same _ _ =>
      have eq : y = x := Option.some.inj (same.symm.trans from_)
      subst y
      refine .inr ⟨_, List.mem_cons_self, ⟨.through x, at1.path⟩, ?_, [], ?_⟩
      · unfold PlaceAt.paths
        rw [through]
        exact List.mem_append_right _ List.mem_cons_self
      · change some (ActPath.mk (.through x) made.below) = some ⟨.through x, at1.path ++ []⟩
        rw [List.append_nil, path]
  · intro _ y same
    have eq : y = x := Option.some.inj (same.symm.trans through)
    subst y
    cases forms with
    | known root steps place =>
      rw [from_] at formed
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      obtain ⟨⟨⟨_, known⟩, _⟩, _⟩ := one.2.2
      exact known
    | part _ _ eq _ | below _ _ _ eq _ _ =>
      cases Option.some.inj (eq.symm.trans from_)
      have one := (RootTypes.formed_cons formed).1
      simp only [Act.formedIn, Bool.and_eq_true] at one
      exact one.1.2

end Form

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {Q : Type} {E : Prop} {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}

/-- The cut after a run's endpoints is one of the reference its base goes through. The
endpoints are operands after the acts of the base. -/
theorem RunActsOf.through_ends (given : OperandPremises env start received m prior s f K fn rd q written)
    {name lo hi x : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (from_ : made.parent = some x) :
    ThroughCut R src m prior s f fn rd q written run.base at1 x [] (form ++ later)
      ((st.applyAll bs).applyAll (ls ++ us)) c out := by
  have through := parent_through parts.source from_
  obtain ⟨_, _, prem⟩ := given.premises
  have formed := ((onEdge_after (onEdge_after edge base) ends).formed prem.accepts prem.reads prem.laws).2
  obtain ⟨cut, empties⟩ := parts.parent_cut given is borrowed mem origin edge placed base through
  obtain ⟨recorded, row⟩ := row
  have whole : Kernel.OnEdge R src m prior s f ((bs ++ (ls ++ us)) ++ ([] ++ (form ++ later))) st b held := by
    simpa only [List.append_assoc, List.nil_append] using edge
  refine ⟨cut.is, cut.walked, through,
    ⟨name, fuel, bs, ls ++ us, [], ls ++ us, st, b, held, by rw [List.append_nil]; exact parts.base,
      (place_made parts.base).2 x through, empties, (List.append_nil _).symm, whole, placed, base.append ends,
      (State.applyAll_append _ _ _).symm⟩,
    parts.forms.parent_use parts.source from_ (RootTypes.formed_append formed).1,
    ⟨onEdge_after (onEdge_after edge base) ends, fun _ inside => (List.not_mem_nil inside).elim, c, out, recorded, .nil _ _ _, row⟩⟩

/-- Where a reference in use is of one type, it selects one target at each of its cuts, as it
does where it is given. A single place still has a non-run target. -/
theorem ThroughCut.target (given : OperandPremises env start received m prior s f K fn rd q written)
    (live : ReferencesLive R src m prior s f fn rd q written) {p : Tree} {at_ : PlaceAt} {ref : String}
    {after later : List (Act (R.setting src))} {T : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later T c out)
    {v : SValuation} (holds : out v) (covers : CoversUnder (R.setting src) T c v) {h : Held}
    {refTy ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h)
    (type : T.tyOf (T.canon ref) = some refTy) (refers : (R.setting src).referent refTy = some ty) :
    ∃ t, (T.targetsOf T.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v T)) = [t] ∧
      ∀ p ks, h = .ref p ks → t.capture.isRun = false := by
  obtain ⟨_, _, prem⟩ := given.premises
  have final := cut.placed
  obtain ⟨between, st1, c1, mid, start_, rfl, taken⟩ := cut.given
  have edge : Kernel.OnEdge R src m prior s f (between ++ (after ++ later)) st1 c1 mid := by
    rw [← List.append_assoc]
    exact start_.cut.stands.edge
  have empties : EmptiesAll rd.names between := fun act mem =>
    start_.cut.stands.empties act (List.mem_append_left _ mem)
  obtain ⟨wf, formed, _, _, _, u, hu, cu, _, kept⟩ := operands_after given edge taken empties final holds covers
  obtain ⟨before, typed⟩ := start_.cut.typed given
  have same := type_kept prem.laws wf formed (fun act mem => (empties act mem).1) typed
  cases Option.some.inj (same.symm.trans type)
  have has_ := has_of_tyOf typed
  have known : Known st1 ref := RootTypes.known_of_ty (st := st1) (x := ref) typed
  rw [kept.carried.names ref known, kept.carried.content has_] at content
  obtain ⟨⟨t, one, resolves⟩, _⟩ := live.selected start_ u hu cu h refTy ty content typed refers
  refine ⟨t, (filter_carried kept.carried known has_).trans one, ?_⟩
  rintro p0 ks rfl
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := u)
    (memo := evalAll (R.setting src) u st1) (tyOf := st1.tyOf) resolves (fun _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  exact source.ref_kind

/-- The acts that divide a run a reference holds name that reference, whatever the endpoints
have moved. -/
theorem RunActsOf.parent_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) {rb : RunBase} {es ks : List Place}
    {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v (.range rb es ks))
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) :
    ∃ x, made.parent = some x ∧ made.below = [] ∧
      ParentAt ((st.applyAll bs).applyAll (ls ++ us)) c out x rb es ks ∧
      ThroughCut R src m prior s f fn rd q written run.base at1 x [] (form ++ later)
        ((st.applyAll bs).applyAll (ls ++ us)) c out ∧
      NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out (.range rb es ks) := by
  obtain ⟨x, _, _, from_, empty, parent⟩ := parent_at_ends given targets parts is borrowed mem origin edge
    placed base says ends
    (fun cut nowhere rp known named u hu cu value => known_place given targets cut nowhere known named u hu cu rb es ks value)
    input
  exact ⟨x, from_, empty, parent,
    parts.through_ends given is borrowed mem origin edge placed base ends row from_,
    parent.named parts.forms from_ empty⟩

end Kernel.DescribeProof
