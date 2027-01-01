module

public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.KnownReferents.Typed
public import Whitefoot.DescribeProof.Others.Roots
public import Whitefoot.DescribeProof.PassedGiven

/-!
# The types of what an evaluation reads and divides (part L8, #2162)

A whole read gives its value the type of the root it reads (`read_typed`). So a
read that gives a reference is of a binding of the function's own: what a
reference refers to has no type of references (`reading_own`). And what a run is
formed of at a place the code knows has a type of references (`ranges_from`),
since it is read whole from a binding the code follows to a referent
(`known_refers`), or is a run formed before. The type is read from the source
and the formed acts, not from the places the reference selects, so that it holds
of an empty run too.
-/

@[expose] public section


namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes
open StateProof.Growing StateProof.ValueActs

section Acts

variable {σ : StateSetting}

/-- The acts of an evaluation give no root a version. -/
theorem root_before (laws : StateLaws σ) {r : String} : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → ArgumentActs acts → st.rootVer r = none → (st.applyAll acts).rootVer r = none
  | [], _, _, _, _, none_ => none_
  | act :: acts, st, w, formed, evals, none_ => by
    obtain ⟨one, rest⟩ := formed_cons formed
    refine root_before laws (st := st.perform act) (acts := acts) (RootTypes.perform_wf laws w one) rest
      (fun x mem => evals x (List.mem_cons_of_mem _ mem)) ?_
    rcases argument_act_cases (evals act List.mem_cons_self) with ⟨root, ver, rfl⟩ | ⟨quiet, _⟩
    · by_cases same : r = root
      · subst same
        show (st.write r _ _ ver).rootVer r = none
        unfold State.write
        rw [none_]
        exact none_
      · exact (move_rootVer st same).trans none_
    · exact ((perform_quiet laws w act one quiet).1.rootVer r).trans none_

/-- The value of a whole read has the root's type, and keeps it. -/
theorem read_typed (laws : StateLaws σ) {st : State σ} (w : WF st) {first rest : List (Act σ)} {name r : String}
    (formed : st.actsFormed (first ++ .read name r [] :: rest) = true) :
    ∃ t, (st.applyAll first).rootTyOf r = some t ∧
      valueTy (st.applyAll (first ++ .read name r [] :: rest)) name = some t := by
  obtain ⟨formed1, tail⟩ := formed_append formed
  obtain ⟨one, later⟩ := formed_cons tail
  have wb : WF (st.applyAll first) := applyAll_wf laws w formed1
  obtain ⟨t, u, root, reached, value⟩ := value_read laws wb one
  obtain rfl : t = u := Option.some.inj (show some t = some u from reached)
  refine ⟨t, root, ?_⟩
  rw [RootTypes.applyAll_append]
  exact (keeps_acts laws (RootTypes.perform_wf laws wb one) later).value value

/-- What a run is formed of at a known place has a type of references: it comes
from a whole read of a root that has one, or is a run formed before. -/
theorem ranges_from (laws : StateLaws σ) {st : State σ} (w : WF st) {acts : List (Act σ)} {a0 a : ArrivalAt σ}
    {inputs out : SValuation → Prop} (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a0 a inputs out)
    (some_ : ∃ v, out v) {known : String → Prop} (sourced : Sourced known acts)
    (roots : ∀ first rest name r t, acts = first ++ .read name r [] :: rest → known r →
      (st.applyAll first).rootTyOf r = some t → (σ.referent t).isSome = true) : RangeParents st acts := by
  intro first rest name len root path ty mode lo hi ref e eq _
  have here := formed
  rw [eq] at here
  obtain ⟨formed1, _⟩ := formed_append here
  rcases sourced _ _ _ _ _ _ _ _ _ _ _ _ eq with ⟨r, mem, is⟩ | ⟨len', root', path', ty', sel, e', mem⟩ |
    ⟨len', parent, mode', lo', hi', ty', e', mem⟩
  · obtain ⟨one, two, rfl⟩ := List.append_of_mem mem
    obtain ⟨t, typed, value⟩ := read_typed laws w formed1
    rw [value, Option.bind_some]
    exact roots one (two ++ .formRange name len root path ty (.interval mode lo hi (some ref)) e :: rest) ref r t
      (by simp [eq]) is typed
  · obtain ⟨one, two, rfl⟩ := List.append_of_mem mem
    obtain ⟨before, tail⟩ := formed_append formed1
    obtain ⟨act, later⟩ := formed_cons tail
    have wb : WF (st.applyAll one) := applyAll_wf laws w before
    have value := (keeps_acts laws (RootTypes.perform_wf laws wb act) later).value (value_formRange act)
    simp only [Act.formedIn, Bool.and_eq_true] at act
    have range := act.1.1.1.2
    unfold State.referenceRange at range
    obtain ⟨_, _, h⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 range).2
    obtain ⟨_, _, h⟩ := (Option.any_eq_true ..).1 h
    obtain ⟨_, h, _⟩ := (Option.any_eq_true ..).1 h
    obtain ⟨t, h, _⟩ := Option.bind_eq_some_iff.1 h
    rw [RootTypes.applyAll_append]
    refine Option.isSome_iff_exists.2 ⟨t, Option.bind_eq_some_iff.2 ⟨ty', value, h⟩⟩
  · obtain ⟨one, two, rfl⟩ := List.append_of_mem mem
    obtain ⟨before, tail⟩ := formed_append formed1
    obtain ⟨act, later⟩ := formed_cons tail
    have wb : WF (st.applyAll one) := applyAll_wf laws w before
    have value := (keeps_acts laws (RootTypes.perform_wf laws wb act) later).value (value_slice act)
    rw [eq] at taken
    obtain ⟨b, there, taken1, taken2⟩ := FormsProof.taken_split _ taken
    obtain ⟨c, mid, _, taken3⟩ := FormsProof.taken_split one taken1
    obtain ⟨d, after, step, rest'⟩ := FormsProof.taken_split [.slice ref len' parent mode' lo' hi' ty' e'] (ys := two) taken3
    obtain ⟨_, _, _, _, _, took⟩ := one_covered step (taken_from rest' (taken_from taken2 some_))
    obtain ⟨_, _, at_, _⟩ := took
    unfold sliceAt at at_
    dsimp only at at_
    split at at_
    · next target _ _ _ h _ =>
      rw [RootTypes.applyAll_append]
      exact Option.isSome_iff_exists.2 ⟨target, Option.bind_eq_some_iff.2 ⟨ty', value, h⟩⟩
    · cases at_

end Acts

/-! ## The roots of a function -/

section Source

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {rootTy : String → Option (R.setting src).Ty}
  {pageTy : (R.setting src).Ty → Option (R.setting src).Ty} {pos : SPos} {phase : Nat}
  {S : State (R.setting src)} {r : String} {t : (R.setting src).Ty}

/-- A root the code knows the place of has a type of references. -/
theorem known_refers (accepts : R.Accepts src) (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (map : MapGiven (R.params src) (R.stateParams src) (R.source src) f rootTy pageTy)
    (typed : RootsTyped (R.params src) (R.stateParams src) (R.source src) f rootTy pos phase S) {at_ : SPos}
    (known : (referentPlaceAt f at_ r).isSome = true) (root : S.rootTyOf r = some t) :
    ((R.setting src).referent t).isSome = true := by
  obtain ⟨rp, place⟩ := Option.isSome_iff_exists.1 known
  obtain ⟨ver, has, ty⟩ := rootTyOf_ver root
  have same := typed.bindings r (KnownReferents.known_bound reads hf place) ver has
  have back := KnownReferents.known_typed reads hf map
    (fun sig entry => EntryRows.entry_formed accepts reads hf entry) place
  unfold KnownReferents.Refers at back
  rw [← same, ty, Option.bind_some] at back
  exact back

/-- A root of a type of references is no reference's referent. -/
theorem reading_own (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns)
    (typed : RootsTyped (R.params src) (R.stateParams src) (R.source src) f rootTy pos phase S) {pt : SourcePt}
    (fn : pt.fn = f.name) (caller : pt.caller = none) {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st)
    (back : st.rootVer r = none → S.rootVer r = none) (root : S.rootTyOf r = some t) {u : (R.setting src).Ty}
    (refers : (R.setting src).referent t = some u) : referentBinding r = none := by
  cases is : referentBinding r with
  | none => rfl
  | some _ =>
    exfalso
    obtain ⟨ver, at_, ty⟩ := rootTyOf_ver root
    obtain ⟨ver0, has⟩ := Option.ne_none_iff_exists'.1 fun none_ => by
      rw [back none_] at at_
      cases at_
    obtain ⟨b, hb, eq⟩ : ∃ b ∈ bindingRoots f, r = referentName b := by
      have off : constantOfRoot r = none := by
        cases is' : constantOfRoot r with
        | none => rfl
        | some c =>
          have root := constantOfRoot_some is'
          subst root
          have folded := typed.folded c ver at_
          rw [ty] at folded
          obtain ⟨⟨tc, k⟩, known, same⟩ := Option.map_eq_some_iff.1 folded.symm
          have same : tc = t := same
          subst same
          rw [(reads.constants c tc k known).1] at refers
          cases refers
      rcases AtomicPoints.root_open R src accepts reads laws hf fn caller state has off
          (by rw [is]; exact Option.some_ne_none _) with ⟨x, hx, eq⟩ | ⟨q, ⟨s, x, target, stands, kind, targets, eq⟩, _⟩
      · exact ⟨x, List.mem_append_left _ hx, eq⟩
      · have own : atomicTargets s.stmt = atomicTargets s := by
          unfold atomicTargets
          dsimp only
          rw [stmt_same (s := s.stmt) (by rw [kind]; decide)]
        have atomic : KnownReferents.AtomicAt f (binderName x (q ++ [0])) q :=
          ⟨s, stands, kind, x, target, by rw [← own]; exact targets, rfl⟩
        exact ⟨_, atomic.site.bound, eq⟩
    have same := typed.referents b hb r (.inl eq) ver at_
    rw [ty] at same
    obtain ⟨u0, _, h⟩ := Option.bind_eq_some_iff.1 same.symm
    rw [laws.referent_not_reference u0 t h] at refers
    cases refers

end Source

end Kernel.DescribeProof.PassedLive
