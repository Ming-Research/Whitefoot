module

public import Whitefoot.DescribeProof.Expressions.BindingKeys
public import Whitefoot.DescribeProof.Expressions.PlaceThrough
public import Whitefoot.DescribeProof.Expressions.RunRoots

/-!
# A run of the storage a reference refers to, below a known ordinary root (#2272)

`RunActsOf.of_known` is what the walk of a run asks of the act that forms it, where the run
is taken of a place that a reference leads to and the acts know the ordinary root the
reference is to. The act then goes to the place by the root. At the base's own cut the
reference holds the root's place (`KnownRootsHeld`) and the steps after it hold of what is
there (`ref_base`). The root still has its value after the endpoints (`DividedRootsHeld`),
so the run is the one of that storage (`RunActsOf.of_storage`). The reference was selected
by no key set, as its root is no parameter's (`BindingKeys.of_binding`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The acts that form a run of a place through a reference to an ordinary root they know are
taken, and form the run the row makes. -/
theorem RunActsOf.of_known (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (runTargets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    (divided : DividedRootsHeld R src m prior s f) {h : Held}
    {name lo hi : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act (R.setting src))} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form)
    (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {st : State (R.setting src)} {b c0 c : ArrivalAt (R.setting src)} {held out0 out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0) {above : List Tree}
    (of_ : above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1))
    (says : ∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h)
    (rowBase : ∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0)
    (ends : ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out)
    (row : ∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out)
    {z u : Int} (stand : EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out)
    (input : ∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v)
    (none_ : made.parent = none) {ref root : String} (goes : at1.through = some ref) (known : at1.root = some root)
    (own : ((st.applyAll bs).applyAll (ls ++ us)).formal? root = none) :
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨basePlace, walked⟩ := base_walked given is borrowed mem origin
  have empties : EmptiesAll rd.names (ls ++ us) := fun act inside => (List.mem_append.1 inside).elim
    ((operands_empty rd fuel).atom _ _ _ parts.lower act) ((operands_empty rd fuel).atom _ _ _ parts.upper act)
  -- The binding whose reference the acts read, and the steps after it.
  obtain ⟨x, r, s0, t0, rest, kids, scope, word, as_, refers⟩ : ∃ x r s0 t0 rest,
      run.base.kids = .node "pbase" [.leaf x] :: s0 :: rest ∧ List.lookup x.text rd.names = some r ∧
        s0.kids = [.leaf t0] ∧ StepsAs rest at1.path ∧ rd.referent r = some root := by
    have found := parts.base
    cases fuel with
    | zero =>
      unfold placeActs at found
      cases found
    | succ fuel =>
      obtain ⟨x, r, steps, kids, scope, ⟨_, _, _, direct, _⟩ | ⟨t, s, rest, _, is_, one, walk, _, root', _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, root', _, _⟩⟩ := place_cases found
      · rw [goes] at direct
        cases direct
      · exact ⟨x, r, s, t, rest, by rw [kids, is_], scope, one, steps_as _ _ _ _ _ walk, root'.symm.trans known⟩
      · rw [known] at root'
        cases root'
  -- The act that forms the run.
  obtain ⟨baseTy, tc, mode, exprTy, cells, kind, isMode, ways⟩ := source_cases parts.source
  have place : made.place = some (root, at1.path) := by
    rcases ways with ⟨_, _, _, ⟨_, _, parent⟩, _⟩ | ⟨_, ⟨r', root', place, _⟩ | ⟨root', _⟩ | ⟨root', _⟩⟩
    · cases none_.symm.trans parent
    · rw [known] at root'
      cases root'
      exact place
    · rw [known] at root'
      cases root'
    · rw [known] at root'
      cases root'
  have isForm : form = [.formRange name (name ++ " length") root at1.path ty (.interval mode lo hi none)
      (.sub (.name hi) (.name lo))] := by
    have forms := parts.forms
    cases forms with
    | known root' path' place' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place'.symm.trans place))
      rw [none_, isMode]
    | part _ no _ _ => cases no.symm.trans place
    | below _ _ no _ _ _ => cases no.symm.trans place
  subst isForm
  have edge0 := onEdge_after edge base
  have edgeT := onEdge_after edge0 ends
  have rootless0 : Formed.Rootless bs := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have placedT := (placed.after base rootless0).after ends fun act mem => (empties act mem).1
  obtain ⟨tl, tu, words⟩ := ends_at_cut given is borrowed mem parts.lower parts.upper edge stand
  obtain ⟨first, steps⟩ := reached_held word as_
  replace steps : reachedSteps (run.base.kids.drop 1) = rest := by
    rw [kids]
    exact steps
  have below : belowSteps above = rest := by
    rcases of_ with rfl | rfl
    · have referent : (isReferentStep s0 || false) = true := first
      rw [Bool.or_false] at referent
      rw [kids]
      show (if isReferentStep s0 = true then rest else s0 :: rest) = rest
      exact ite_eq_left referent
    · rw [steps]
      exact below_own as_
  -- The place was found through the reference at its own cut.
  have cut : FoundCut R src m prior s f fn rd q written run.base at1 ((ls ++ us) ++
      ([.formRange name (name ++ " length") root at1.path ty (.interval mode lo hi none) (.sub (.name hi) (.name lo))] ++
        later)) (st.applyAll bs) c0 out0 :=
    ⟨basePlace, walked, ⟨name, fuel, bs, st, b, held, parts.base, edge, placed, base, rfl⟩, rowBase⟩
  have use : at1.InUse (st.applyAll bs) ((ls ++ us) ++
      ([.formRange name (name ++ " length") root at1.path ty (.interval mode lo hi none) (.sub (.name hi) (.name lo))] ++
        later)) := by
    refine ⟨fun direct => ?_, .inr ⟨_, List.mem_append_right _ List.mem_cons_self, ⟨.root root, at1.path⟩, ?_, [], ?_⟩,
      fun unknown => ?_⟩
    · rw [goes] at direct
      cases direct
    · unfold PlaceAt.paths
      rw [known]
      exact List.mem_append_left _ (List.mem_singleton_self _)
    · rw [List.append_nil]
      rfl
    · rw [known] at unknown
      cases unknown
  have thr := cut.through goes use
  have at_ : ∀ v, out v → CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v →
      ∃ p0 ver base t w part more, StorageAt p0 root at1.path ((st.applyAll bs).applyAll (ls ++ us)) c v h ver base t w
        part more := by
    intro v holds covers
    obtain ⟨_, row⟩ := row
    obtain ⟨p1, w, at_p1, here⟩ := divided row own v holds covers
    obtain ⟨_, _, _, formals, _, u, hu, cu, _, after⟩ := operands_after given edge0 ends empties placedT holds covers
    have own0 : (st.applyAll bs).formal? root = none := (formals root).symm.trans own
    -- A base with no step is the reference itself, which holds the root's place.
    obtain ⟨kp, is, reached, h1, content⟩ : ∃ kp : KeyedPlace, h = kp.borrowed ∧
        Reached (R.params src) (R.source src) f.readAct at1 (reachedSteps (run.base.kids.drop 1)) (st.applyAll bs) c0 u kp ∧
          ∃ h1, contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon ref) = some h1 := by
      rcases says u hu cu with ⟨ref', ⟨_, bare⟩, goes', empty, content⟩ | ⟨kp, is, reached⟩
      · rw [goes] at goes'
        cases goes'
        obtain ⟨refTy, type⟩ := thr.typed given
        obtain ⟨ty1, refers1⟩ := P.live.refers thr empty u hu cu h refTy content type
        obtain ⟨_, held_, _⟩ := P.known thr known u hu cu h refTy ty1 content type refers1
        obtain ⟨p0, ks, rfl, _⟩ := held_ own0
        refine ⟨⟨p0, ks⟩, rfl, .inr ⟨ref, goes, .inl ⟨p0, ks, content, ?_⟩⟩, _, content⟩
        have bare : rest = [] := below.symm.trans bare
        rw [steps, bare, empty]
        exact ⟨rfl, [], congrArg (Place.mk p0.root) (List.append_nil p0.path).symm, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
          fun _ mem => absurd mem List.not_mem_nil⟩
      · rw [below, ← steps] at reached
        refine ⟨kp, is, reached, ?_⟩
        rcases reached with ⟨_, direct, _⟩ | ⟨ref', goes', ⟨_, _, content, _⟩ | ⟨_, _, _, content, _⟩⟩
        · rw [goes] at direct
          cases direct
        all_goals
          rw [goes] at goes'
          cases goes'
          exact ⟨_, content⟩
    obtain ⟨refTy, ty1, B⟩ := ref_base given runTargets measured settles P cut goes use hu cu (fun empty w n => by
      have unknown := (number_read_of P (cut.whole goes use empty) empty hu cu n).1.1
      rw [known] at unknown
      cases unknown) reached content
    obtain ⟨rootTy, held_, _⟩ := P.known thr known u hu cu h1 refTy ty1 content B.type B.refers
    obtain ⟨p0, ks, rfl, at_p0⟩ := held_ own0
    obtain ⟨ver, version, type⟩ := Option.bind_eq_some_iff.1 rootTy
    obtain rfl : p0 = p1 := Option.some.inj (at_p0.symm.trans (by rw [← after.carried.place]; exact at_p1))
    have here0 := owned_filled after.store here
    obtain ⟨selects, holds0⟩ := B.one p0 ks w rfl here0
    have typed : (R.setting src).typed w ty1 = true := by
      obtain ⟨w', at_w, typed⟩ := B.there
      have at_w : ownedAt c0.store p0 = some w' := at_w
      obtain rfl := Option.some.inj (here0.symm.trans at_w)
      exact typedHeld_owned (show typedHeld (R.setting src) (.owned w) ty1 = true from typed)
    obtain ⟨keys, more, place_, _, rowLeads, offsets⟩ : StepsSay (R.params src) (R.source src) { place := p0, keys := ks }
        (reachedSteps (run.base.kids.drop 1)) at1.path (st.applyAll bs) c0 u kp := by
      rcases reached with ⟨_, direct, _⟩ | ⟨ref', goes', ⟨_, _, content', says'⟩ | ⟨_, _, _, content', _⟩⟩
      · rw [goes] at direct
        cases direct
      · rw [goes] at goes'
        cases goes'
        rw [content] at content'
        cases content'
        exact says'
      · rw [goes] at goes'
        cases goes'
        rw [content] at content'
        cases content'
    -- A reference to an ordinary root was selected by no key set.
    have bare : ks = [] := by
      obtain ⟨wf, formed⟩ := edge.next.formed prem.accepts prem.reads prem.laws
      have own1 : st.formal? root = none := (BindingKeys.formal_after prem.laws root wf formed rootless0).symm.trans own0
      have valid : ∀ (S : State (R.setting src)) (a : ArrivalAt (R.setting src)), S.formal? root = none →
          formalValid S a root = true := fun S a none_ => by
        unfold formalValid
        rw [none_]
        rfl
      have same := BindingKeys.of_binding given parts.base edge.next placed base hu cu (keys := ks)
        (fun ref' goes' value found => by
          rw [goes] at goes'
          cases goes'
          rw [content] at found
          cases found
          rfl)
        (by
          unfold PlaceAt.Keys
          rw [goes]
          show (contentIn (evalAll (R.setting src) u (st.applyAll bs)) ((st.applyAll bs).canon ref)).map Held.selectors = _
          rw [content]
          rfl)
        known (valid _ _ own1) (valid _ _ own0)
      refine same.symm.trans ?_
      unfold rootKeys rootSource
      rw [own0]
      cases c0.place root <;> rfl
    subst bare
    obtain ⟨t, part, A⟩ := storage_after prem.laws after (formals root) own0 at_p0 here version type typed selects B.leads
      holds0 (rowLeads w (ownedAt_get here0)) offsets
    rw [is]
    unfold KeyedPlace.borrowed
    rw [place_, keys]
    exact ⟨p0, ver, ty1, t, w, part, more, A⟩
  exact parts.of_storage given is borrowed mem origin kids (into := true) ⟨first, as_⟩ edgeT placedT
    (fun _ _ _ rooted version type => (rooted _ _ scope).2 _ refers _ (rootTyOf_some version type)) words input at_ exprTy
      cells kind

end Kernel.DescribeProof
