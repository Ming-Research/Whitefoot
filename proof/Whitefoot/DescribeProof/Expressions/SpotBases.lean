module

public import Whitefoot.DescribeProof.Expressions.RunFormalRoots
public import Whitefoot.DescribeProof.Expressions.RunKnown
public import Whitefoot.DescribeProof.Expressions.WildNames
public import Whitefoot.DescribeProof.RootKeys.Runs

/-!
# A place through a reference to one place strictly below a root (#2272)

The source can fix what a binding refers to as the end of a path below a root. The acts of a
place reached through that binding start with its read, and a later act can go to the place
from the root. `SpotAt` is what a cut then has of the referent: where the root is or what the
parameter captured, and that the path selects from there the place the reference holds.
`spot_at` gives it at the read, whose targets are the path's alone, and `SpotAt.after` after
the offsets. A binding that refers to the number of a map's selected entries has other
targets, but no run is formed from such a number and no step taken of it. So the steps after
the reference hold of the value there (`spot_holds`), and the row's path is the act's
(`spot_base`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend KnownReferents

section State

variable {σ : StateSetting}

/-- What a cut has of the place at the end of `pre` below `root`: `q0`, selected from what the
root's paths start at, `source`. -/
structure SpotAt (root : String) (pre : SPath) (S : State σ) (a : ArrivalAt σ) (v : SValuation) (p0 : Place)
    (ver : String) (base X : σ.Ty) (source : Held) (q0 : Place) : Prop where
  placed : v.place root = some p0
  version : S.rootVer root = some ver
  type : S.tyOf ver = some base
  leads : pathTy σ base pre = some X
  own : S.formal? root = none → source = .ref p0 []
  passed : ∀ d, S.formal? root = some d → a.capture d = some source
  selected : selectedPlace σ a.store (contentIndex (evalAll σ v S)) base source pre = some q0

/-- A reference whose every target is the end of that path holds the place there. -/
theorem spot_at (laws : StateLaws σ) {S : State σ} {a : ArrivalAt σ} {v : SValuation} {root ref : String} {pre : SPath}
    {h : Held} {X : σ.Ty} (covers : CoversUnder σ S a v)
    (captured : ∀ d, (S.rootVer root).isSome = true → S.formal? root = some d →
      a.capture d = contentIn (evalAll σ v S) d.capture)
    (targets : ∀ t ∈ S.targetsOf S.nodes.length ref, AtSpot root pre t) (source : SelectedSource σ S v a.store ref h X) :
    ∃ p0 ver base source q0 ks, h = .ref q0 ks ∧ SpotAt root pre S a v p0 ver base X source q0 := by
  obtain ⟨t, one, resolves⟩ := source
  have mem := (List.mem_filter.1 (show t ∈ (S.targetsOf S.nodes.length ref).filter
      (RefTarget.selected v (evalAll σ v S)) by
    rw [one]
    exact List.mem_singleton_self _)).1
  obtain ⟨rootIs, pathIs, plain⟩ := targets t mem
  subst rootIs
  subst pathIs
  obtain ⟨p0, ver, base, placed, version, _, type, way⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v S)
    (tyOf := S.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases h with
  | owned _ => exact way.elim
  | range _ _ _ =>
    have run := way.1
    rw [plain] at run
    cases run
  | ref q0 ks =>
    rcases way with ⟨_, ⟨X', leads, same⟩, parent, isParent, selected⟩ | ⟨saved, _⟩ | ⟨_, other, _⟩ |
      ⟨_, _, _, _, element, _⟩
    · have leads : pathTy σ base t.path = some X := leads.trans (congrArg some (laws.same_ty _ _ same).symm)
      cases formal : S.formal? t.root with
      | none =>
        rw [unprojected formal] at isParent
        cases Option.some.inj isParent
        exact ⟨p0, ver, base, _, q0, ks, rfl, {
          placed
          version
          type
          leads
          own := fun _ => rfl
          passed := fun d is => by
            rw [formal] at is
            cases is
          selected }⟩
      | some d =>
        obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ version)
        dsimp only at there agrees
        have same : p' = p0 := Option.some.inj (there.symm.trans (by rw [← covers.2.1]; exact placed))
        subst same
        obtain ⟨source, content, each⟩ := capture_selects (versionOf_of_agreement laws agrees) formal isParent
        exact ⟨p', ver, base, source, q0, ks, rfl, {
          placed
          version
          type
          leads
          own := fun own => by
            rw [formal] at own
            cases own
          passed := fun d' is => by
            rw [formal] at is
            rw [← Option.some.inj is]
            exact (captured d (by rw [version]; rfl) formal).trans content
          selected := (each _ _ _ _).trans selected }⟩
    · rw [plain] at saved
      cases saved
    · exact absurd plain other
    · rw [plain] at element
      cases element

/-- The acts of operands leave a root its version, where an ordinary root still has its value. -/
theorem version_after {act : ActId} {S T : State σ} {a b : Store} {u v : SValuation} (after : AfterTaken act S T a b u v)
    {root ver : String} {p0 : Place} (placed : u.place root = some p0)
    (alive : S.formal? root = none → ∃ w, ownedAt b p0 = some w) (version : S.rootVer root = some ver) :
    T.rootVer root = some ver := by
  rcases after.roots root with same | ⟨gone, own, at_⟩
  · exact same.trans version
  · obtain ⟨w, here⟩ := alive own
    obtain rfl := Option.some.inj (placed.symm.trans at_)
    have some_ := owned_root here
    rw [gone] at some_
    cases some_

/-- A place below another has a value only where that one has. -/
theorem whole_there {s : Store} {p : Place} {k : Path} {w : Owned} (here : ownedAt s ⟨p.root, p.path ++ k⟩ = some w) :
    ∃ W, ownedAt s p = some W ∧ W.at? k = some w := by
  rw [ownedAt_suffix] at here
  exact Option.bind_eq_some_iff.1 here

variable {root : String} {pre : SPath} {S : State σ} {a : ArrivalAt σ} {v : SValuation} {p0 : Place} {ver : String}
  {base X : σ.Ty} {source : Held} {q0 : Place}

/-- The offsets of a path with no subscript are any. -/
private theorem no_offset (fixed : SPath.subscripts pre = []) {P : String → Prop} : ∀ y ∈ SPath.subscripts pre, P y :=
  fun y mem => by
    rw [fixed] at mem
    cases mem

/-- Below an ordinary root the path walks the root's value. -/
theorem SpotAt.walk (A : SpotAt root pre S a v p0 ver base X source q0) (fixed : SPath.subscripts pre = [])
    (own : S.formal? root = none) {w : Owned} (here : ownedAt a.store q0 = some w) :
    ∃ W k, ownedAt a.store p0 = some W ∧ q0 = ⟨p0.root, p0.path ++ k⟩ ∧
      (∀ idx, walkPath σ idx W base pre = some (k, X)) ∧ W.at? k = some w := by
  have selected := A.selected
  rw [A.own own] at selected
  obtain ⟨W, k, t, whole, is_, walk, part⟩ := selected_ref selected here
  have same := Writes.walk_type walk
  rw [A.leads] at same
  cases same
  exact ⟨W, k, whole, is_, fun idx => (walkPath_congr W base pre (no_offset fixed)).trans walk, part⟩

/-- It is so after the acts of operands, where the place still has a value and what the
parameter captured is there. -/
theorem SpotAt.after {act : ActId} {T : State σ} {c : ArrivalAt σ} {u : SValuation}
    (A : SpotAt root pre S a u p0 ver base X source q0) (after : AfterTaken act S T a.store c.store u v)
    (fixed : SPath.subscripts pre = []) (formals : T.formal? root = S.formal? root)
    (captures : ∀ d, c.capture d = a.capture d) {w : Owned} (here : ownedAt c.store q0 = some w)
    (there : ∀ d, S.formal? root = some d → T.rootVer root = some ver → T.tyOf ver = some base →
      ReferentThere σ c.store base source) : SpotAt root pre T c v p0 ver base X source q0 := by
  have before := owned_filled after.store here
  have alive : S.formal? root = none → ∃ W, ownedAt c.store p0 = some W := fun own => by
    obtain ⟨_, k, _, is_, _, _⟩ := A.walk fixed own before
    have here := here
    rw [is_] at here
    obtain ⟨W, whole, _⟩ := whole_there here
    exact ⟨W, whole⟩
  have version := version_after after A.placed alive A.version
  have type : T.tyOf ver = some base := (after.carried.type (after.carried.version A.version)).trans A.type
  have plain : ∀ f : String → String, pre.canonical f = pre := fun f => canonical_self pre (no_offset fixed)
  refine ⟨by rw [after.carried.place]; exact A.placed, version, type, A.leads,
    fun own => A.own (formals.symm.trans own),
    fun d formal => (captures d).trans (A.passed d (formals.symm.trans formal)), ?_⟩
  cases formal : S.formal? root with
  | none =>
    obtain ⟨W, k, whole, is_, walk, _⟩ := A.walk fixed formal before
    obtain ⟨W', whole'⟩ := alive formal
    have same : W' = W := Option.some.inj ((owned_filled after.store whole').symm.trans whole)
    subst same
    rw [A.own formal, is_]
    exact selected_of_walk whole' (walk _)
  | some d =>
    have kept := selected_kept after (front := pre) (e := q0) (no_offset fixed) (there d formal version type)
      (by rw [plain]; exact A.selected)
    rw [plain] at kept
    exact kept

/-- A place that the source knows with each subscript, and that it reads no offset of, has
none. -/
theorem spot_fixed {rd : ActReads σ} (wild : WildPlaces rd) {r : String} {rp : ReferentPlace}
    (known : rd.place r = some rp) (plain : rp.path.contains (.index "*") = false) : SPath.subscripts rp.path = [] := by
  cases all : SPath.subscripts rp.path with
  | nil => rfl
  | cons n l =>
    exfalso
    have mem : n ∈ SPath.subscripts rp.path := by
      rw [all]
      exact List.mem_cons_self
    have star := wild r rp known n mem
    unfold SPath.subscripts at mem
    obtain ⟨step, listed, is⟩ := List.mem_filterMap.1 mem
    have step_ : step = .index "*" := by
      cases step with
      | index i =>
        have is : some i = some n := is
        rw [Option.some.inj is, star]
      | field => cases is
      | payload => cases is
    rw [step_] at listed
    have there : rp.path.contains (.index "*") = true := List.contains_iff_mem.2 listed
    rw [plain] at there
    cases there

/-- The places of a reference with a node of its own targets are known. -/
theorem known_of_node {st : State σ} {ref x : String} {ts : List RefTarget} {ty : σ.Ty} (canon : st.canon ref = x)
    (node : st.node? x = some ⟨x, .val (.ref ts), ty⟩) (nonempty : ts ≠ []) : st.placesKnown ref = true := by
  have mem := (node?_mem node).1
  unfold State.placesKnown
  cases e : st.nodes with
  | nil =>
    rw [e] at mem
    cases mem
  | cons a l =>
    rw [List.length_cons, State.targetsKnown, canon, node]
    cases ts with
    | nil => exact absurd rfl nonempty
    | cons => rfl

end State

/-! ## The binding alone -/

/-- The place that is what the binding `x` refers to, `s0` being the step to its referent. -/
abbrev referentTree (x : Tok) (s0 : Tree) : Tree := .node "place" [.node "pbase" [.leaf x], s0]

/-- How the acts reach it: by the read of the binding. -/
abbrev referentAcross {σ : StateSetting} (rd : ActReads σ) (name r : String) : PlaceAt :=
  { root := rd.referent r, path := [], through := some (name ++ " reference"), referent := rd.place r }

theorem referent_acts {σ : StateSetting} {rd : ActReads σ} {name r : String} {x t0 : Tok} {s0 : Tree} (fuel : Nat)
    (scope : List.lookup x.text rd.names = some r) (word : s0.kids = [.leaf t0]) :
    placeActs rd name (fuel + 2) (referentTree x s0) =
      some ([.read (name ++ " reference") r []], referentAcross rd name r) := by
  have plain : hasNode s0.kids "range_tail" = false := by
    rw [word]
    rfl
  have step : isReferentStep s0 = true := by
    unfold isReferentStep
    rw [word]
  have kids : (referentTree x s0).kids = [.node "pbase" [.leaf x], s0] := rfl
  simp [placeActs, stepsActs, kids, scope, plain, step]

section Frame

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- A place that goes on from what the binding refers to is walked from there. -/
theorem referent_walked {p : Tree} {x : Tok} {s0 : Tree} {rest : List Tree} (is : p.prod = "place")
    (walked : WalkedOn R src f fn rd q written p) (kids : p.kids = .node "pbase" [.leaf x] :: s0 :: rest) :
    WalkedOn R src f fn rd q written (referentTree x s0) := by
  obtain ⟨⟨more, onward⟩, origin⟩ := walked
  rw [is, kids] at onward
  refine ⟨⟨rest ++ more, onward⟩, .node (by decide) fun k hk => origin.kid ?_⟩
  rw [kids]
  rcases List.mem_cons.1 hk with is_ | hk
  · rw [is_]
    exact List.mem_cons_self
  · rw [List.mem_singleton.1 hk]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The cut right after the read of the binding, and the one after the acts of operands that
follow it. -/
theorem referent_cuts {name r : String} {fuel : Nat} {x t0 : Tok} {s0 : Tree} {tail later : List (Act (R.setting src))}
    (walked : WalkedOn R src f fn rd q written (referentTree x s0)) (scope : List.lookup x.text rd.names = some r)
    (word : s0.kids = [.leaf t0]) {st : State (R.setting src)} {b b1 c : ArrivalAt (R.setting src)}
    {held mid out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f ([.read (name ++ " reference") r []] ++ (tail ++ later)) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (first : ActsTaken (R.setting src) st [.read (name ++ " reference") r []] b b1 held mid)
    (second : ActsTaken (R.setting src) (st.applyAll [.read (name ++ " reference") r []]) tail b1 c mid out)
    (empties : EmptiesAll rd.names tail)
    (row : ∃ recorded, InRow R src m prior s f recorded later
      (st.applyAll ([.read (name ++ " reference") r []] ++ tail)) c out)
    (known : (st.applyAll ([.read (name ++ " reference") r []] ++ tail)).placesKnown (name ++ " reference") = true) :
    GivenCut R src m prior s f fn rd q written (referentTree x s0) (referentAcross rd name r) (name ++ " reference") tail
        later (st.applyAll [.read (name ++ " reference") r []]) b1 mid ∧
      ThroughCut R src m prior s f fn rd q written (referentTree x s0) (referentAcross rd name r) (name ++ " reference") []
        later (st.applyAll ([.read (name ++ " reference") r []] ++ tail)) c out := by
  have found := referent_acts (rd := rd) (name := name) fuel scope word
  have whole : st.applyAll ([.read (name ++ " reference") r []] ++ tail) =
      (st.applyAll [.read (name ++ " reference") r []]).applyAll tail := State.applyAll_append _ _ _
  have makes : ActsMake [(.read (name ++ " reference") r [] : Act (R.setting src))] (name ++ " reference") :=
    ⟨_, List.mem_singleton_self _, rfl⟩
  have use : (referentAcross rd name r).InUse (st.applyAll ([.read (name ++ " reference") r []] ++ tail)) later := by
    refine ⟨fun none_ => (Option.some_ne_none _ none_).elim, .inl rfl, fun _ ref goes => ?_⟩
    have same : name ++ " reference" = ref := Option.some.inj goes
    rw [← same]
    exact known
  have whole_ : placeActs rd name (fuel + 2) (referentTree x s0) =
      some ([.read (name ++ " reference") r []] ++ [], referentAcross rd name r) := by
    rw [List.append_nil]
    exact found
  obtain ⟨recorded, row⟩ := row
  refine ⟨⟨⟨rfl, walked, rfl, ?_, by rw [← whole]; exact use, ?_⟩, ?_⟩, ⟨rfl, walked, rfl, ?_, use, ?_⟩⟩
  · exact ⟨name, fuel + 2, [.read (name ++ " reference") r []], [], [], tail, st, b, held, whole_, makes, empties, rfl,
      by rw [List.append_nil]; exact edge, placed, by rw [List.append_nil]; exact first, by rw [List.append_nil]⟩
  · exact ⟨onEdge_after edge first, empties, c, out, recorded, second, by rw [← whole]; exact row⟩
  · exact ⟨name, fuel + 2, [], .read (name ++ " reference") r [], [], tail, whole_, rfl, empties, rfl, st, b, held, edge,
      placed, first, rfl⟩
  · refine ⟨name, fuel + 2, [.read (name ++ " reference") r []], tail, [], tail, st, b, held, whole_, makes, empties,
      (List.append_nil _).symm, ?_, placed, first.append second, rfl⟩
    rw [List.append_assoc]
    exact edge
  · refine ⟨?_, EmptiesAll.nil, c, out, recorded, .nil _ _ _, row⟩
    rw [whole]
    exact onEdge_after (onEdge_after edge first) second

/-- What the state before the read of such a binding says of the binding's version: its
targets are all the place the source knows, or it is of a number of selected entries. -/
theorem spot_value (given : OperandPremises env start received m prior s f K fn rd q written) {x r ref : String}
    {rp : ReferentPlace} (scope : List.lookup x rd.names = some r) (nowhere : rd.referent r = none)
    (known : rd.place r = some rp) (one : rp.run = false) (named : rp.path.contains (.index "*") = false)
    {acts : List (Act (R.setting src))} {st : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : Kernel.OnEdge R src m prior s f (.read ref r [] :: acts) st b held) :
    st.formal? r = none ∧ SpotOf ((R.params src).storage (R.source src)) fn r rp.root rp.path ∧
      ∃ ver z ty ts, st.rootVer r = some ver ∧ FixedValue st ver z ty ts ∧
        ((∀ t ∈ ts, AtSpot rp.root rp.path t) ∨ KnownReferents.Count st z) := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have own := (edge.named H.accepts H.reads H.laws given.fn_ listed scope).1
  have formed := (edge.formed H.accepts H.reads H.laws).2
  have capture : st.capturePath r [] = true := by
    have one := (RootTypes.formed_cons formed).1
    simp only [Act.formedIn, Bool.and_eq_true] at one
    exact one.1.2
  obtain ⟨ver, version⟩ := version_of_captured capture
  obtain ⟨initial, _, pre, post, _, transfer, rfl, _, _⟩ := edge
  rw [List.append_assoc] at transfer
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  obtain ⟨_, good⟩ := good_along
    (G := sourceFixes (R.params src) (R.source src) (R.stateParams src)) H.accepts H.reads H.laws
    (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
    (SPt.of f.point) initial _ pre _ transfer ident rfl
  obtain ⟨selected, unknown⟩ := part_reading listed nowhere known
  have spot : SpotOf ((R.params src).storage (R.source src)) fn r rp.root rp.path :=
    selected_spot selected one named unknown
  obtain ⟨z, ty, ts, fixed, each⟩ := (good.parts r _ _ ver spot version).2
  exact ⟨own, spot, ver, z, ty, ts, version, fixed, each⟩

/-- What acceptance settled of the steps after such a reference holds of the value it refers
to, where a later act goes to the place from the root. -/
theorem spot_holds (given : OperandPremises env start received m prior s f K fn rd q written)
    (settles : PayloadsSettled R src f rd) (P : ThroughPremises R src m prior s f fn rd q written)
    {p : Tree} {name : String} {fuel : Nat} {acts later : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) {rp : ReferentPlace} (nowhere : at_.root = none)
    (known : at_.referent = some rp) (one : rp.run = false) (fixed : SPath.subscripts rp.path = [])
    {st0 T : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (acts ++ later) st0 b held) (is : T = st0.applyAll acts)
    (taken : ActsTaken (R.setting src) st0 acts b c held out) (placed : NamesPlaced rd.names f.readAct T c out)
    (row : ∃ recorded, InRow R src m prior s f recorded later T c out)
    (use : ∃ act ∈ later, act.place? = some ⟨.root rp.root, rp.path ++ at_.path⟩) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) T c v) (offsets : ∀ y ∈ SPath.subscripts at_.path, OffsetTyped T v y)
    {p0 : Place} {ver : String} {base X : (R.setting src).Ty} {source : Held} {q0 : Place}
    (A : SpotAt rp.root rp.path T c v p0 ver base X source q0) {w : Owned} (here : ownedAt c.store q0 = some w)
    (typed : (R.setting src).typed w X = true) :
    StepsHold (R.setting src) (offsetAt (R.setting src) T v) w X at_.path := by
  obtain ⟨_, _, prem⟩ := given.premises
  intro front step tail split_ d t U walk there
  have typedU : (R.setting src).typed U t = true := prem.laws.parts _ w X front d t U typed walk there
  have use : ∃ act ∈ later, ∃ more, act.place? = some ⟨.root rp.root, (rp.path ++ at_.path) ++ more⟩ := by
    obtain ⟨act, mem, place⟩ := use
    exact ⟨act, mem, [], by rw [List.append_nil]; exact place⟩
  have judges : ∀ {S rest c1 mid}, JudgedCut R src m prior s f rd acts later st0 b held T c out (.root rp.root)
      (rp.path ++ front) S rest c1 mid →
        Judged (R.setting src) f.readAct S T c1 c v mid (.root rp.root) (rp.path ++ front) U t := by
    intro S rest c1 mid cut
    cases formal : T.formal? rp.root with
    | none =>
      obtain ⟨W, k, whole, _, walk0, part⟩ := A.walk fixed formal here
      exact own_judged given cut placed formal holds covers A.placed whole A.version A.type
        (walk_join (walk0 _) part walk) (by rw [rel_at?_append, part, Option.bind_some]; exact there)
    | some d' =>
      have got : ownedAt c.store ⟨q0.root, q0.path ++ d⟩ = some U :=
        owned_of_get (get_part (ownedAt_get here) there)
      have stands : StandCut R src m prior s f rd rest later S c1 mid := by
        obtain ⟨recorded, row⟩ := row
        exact ⟨cut.edge, cut.empties, c, out, recorded, cut.taken, by rw [← cut.is]; exact row⟩
      refine formal_judged given P cut stands placed holds covers formal A.version A.type (A.passed d' formal)
        (fun y mem => offsets y ?_) (e := ⟨q0.root, q0.path ++ d⟩) ?_ got ?_
      · rw [subscripts_append, fixed, List.nil_append] at mem
        rw [split_, subscripts_append]
        exact List.mem_append_left _ mem
      · rw [canonical_join, canonical_self rp.path (no_offset fixed)]
        exact selected_join A.selected A.leads
          (selected_of_walk (ks := []) here ((walk_renamed front w X).trans walk)) got
      · rw [RootTypes.pathTy_append, A.leads, Option.bind_some]
        exact Writes.walk_type walk
  cases step with
  | field g => trivial
  | payload u g =>
    exact step_payload given settles found (.spot nowhere known one fixed) edge is taken use split_ rfl typedU judges
  | index i =>
    exact step_index given found (.spot nowhere known one fixed) edge is taken use offsets split_ rfl typedU judges

/-- What the cut where a place was found through such a reference has of it: the place, by the
path from the root and the steps after the reference, its type, and the key sets, which are
those the root is reached with. -/
theorem spot_base (given : OperandPremises env start received m prior s f K fn rd q written)
    (measured : MeasuredSteps (R.params src) (R.source src)) (settles : PayloadsSettled R src f rd)
    (runTargets : RunTargets R src m prior s f fn rd q written) (P : ThroughPremises R src m prior s f fn rd q written)
    {p : Tree} {x t0 : Tok} {r : String} {s0 : Tree} {rest : List Tree} (isPlace : p.prod = "place")
    (walked : WalkedOn R src f fn rd q written p) (kids : p.kids = .node "pbase" [.leaf x] :: s0 :: rest)
    (scope : List.lookup x.text rd.names = some r) (word : s0.kids = [.leaf t0]) {name : String} {fuel : Nat}
    {bs tail later : List (Act (R.setting src))} {at_ : PlaceAt} (found : placeActs rd name fuel p = some (bs, at_))
    (reads : bs = .read (name ++ " reference") r [] :: tail) (goes : at_.through = some (name ++ " reference"))
    {rp : ReferentPlace} (nowhere : rd.referent r = none) (known : rd.place r = some rp) (root : at_.root = none)
    (fixes : at_.referent = some rp) (one : rp.run = false) (named : rp.path.contains (.index "*") = false)
    (steps : reachedSteps (p.kids.drop 1) = rest)
    {st : State (R.setting src)} {b c0 : ArrivalAt (R.setting src)} {held out0 : SValuation → Prop}
    (edge : Kernel.OnEdge R src m prior s f (bs ++ later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (base : ActsTaken (R.setting src) st bs b c0 held out0)
    (row : ∃ recorded, InRow R src m prior s f recorded later (st.applyAll bs) c0 out0)
    (use : ∃ act ∈ later, act.place? = some ⟨.root rp.root, rp.path ++ at_.path⟩)
    (ordinary : at_.path = [] → ∀ tr, st.rootTyOf r = some tr →
      (R.setting src).referent tr ≠ some ((R.setting src).int 64 false)) {u : SValuation} (holds : out0 u)
    (covers : CoversUnder (R.setting src) (st.applyAll bs) c0 u) {h : Held} {above : List Tree}
    (below : belowSteps above = rest)
    (says : BaseSays (R.params src) (R.source src) f.readAct at_ above (st.applyAll bs) c0 u h) :
    ∃ p0 ver ty X source q0 w more t part ks tr,
      st.rootTyOf r = some tr ∧ (R.setting src).referent tr = some X ∧
        SpotAt rp.root rp.path (st.applyAll bs) c0 u p0 ver ty X source q0 ∧ ownedAt c0.store q0 = some w ∧
          walkPath (R.setting src) (offsetAt (R.setting src) (st.applyAll bs) u) w X at_.path = some (more, t) ∧
            w.at? more = some part ∧ (R.setting src).typed part t = true ∧
              (∀ y ∈ SPath.subscripts at_.path, OffsetTyped (st.applyAll bs) u y) ∧
                h = .ref ⟨q0.root, q0.path ++ more⟩ ks ∧ ((st.applyAll bs).formal? rp.root = none → ks = []) ∧
                  ∀ d, (st.applyAll bs).formal? rp.root = some d → ks = source.selectors := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  subst reads
  have emptiesAll := (operands_empty rd fuel).place _ _ _ found
  have empties : EmptiesAll rd.names tail := fun act inside => emptiesAll act (List.mem_cons_of_mem _ inside)
  have rootless : Formed.Rootless (.read (name ++ " reference") r [] :: tail) :=
    (Formed.walks_rootless rd fuel).place _ _ _ found
  have placed1 := placed.after base rootless
  obtain ⟨wf, formedAll⟩ := edge.formed prem.accepts prem.reads prem.laws
  have formed := (RootTypes.formed_append formedAll).1
  have formedRead : st.actsFormed [.read (name ++ " reference") r []] = true :=
    (RootTypes.formed_append (xs := [.read (name ++ " reference") r []]) (ys := tail) formed).1
  have wf1 := wellFormed_iff.1 wf
  have fixed := spot_fixed (listed_wild listed) known named
  -- The binding's value, which the read gives a name to.
  obtain ⟨own, spot, ver, z, ty, ts, version, value, kind⟩ :=
    spot_value given scope nowhere known one named (acts := tail ++ later) edge
  have off : ∀ t ∈ ts, t.capture.isRun = false := by
    rcases kind with spots | ⟨_, _, node, _, _, each⟩
    · intro t mem
      rw [(spots t mem).2.2]
      rfl
    · cases Option.some.inj (value.value.symm.trans node)
      exact fun t mem => (each t mem).off
  obtain ⟨canon1, node1, _, targets1⟩ := fixed_targets prem.laws wf1 value own version formed
  obtain ⟨canonR, nodeR, _, targetsR⟩ := fixed_targets prem.laws wf1 value own version formedRead
  have type1 : (st.applyAll (.read (name ++ " reference") r [] :: tail)).tyOf
      ((st.applyAll (.read (name ++ " reference") r [] :: tail)).canon (name ++ " reference")) = some ty := by
    rw [canon1]
    exact tyOf_of_node? node1
  have typeR : (st.applyAll [.read (name ++ " reference") r []]).tyOf
      ((st.applyAll [.read (name ++ " reference") r []]).canon (name ++ " reference")) = some ty := by
    rw [canonR]
    exact tyOf_of_node? nodeR
  obtain ⟨b1, mid, first, second⟩ := taken_split [.read (name ++ " reference") r []] (ys := tail) base
  obtain ⟨gcut, thr⟩ := referent_cuts (name := name) (fuel := fuel) (tail := tail) (later := later)
    (referent_walked isPlace walked kids) scope word edge placed first second empties row (known_of_node canon1 node1 value.nonempty)
  have thr : ThroughCut R src m prior s f fn rd q written (referentTree x s0) (referentAcross rd name r)
      (name ++ " reference") [] later (st.applyAll (.read (name ++ " reference") r [] :: tail)) c0 out0 := thr
  have made : MadeCut R src m prior s f fn rd q written p at_ (name ++ " reference") [] later
      (st.applyAll (.read (name ++ " reference") r [] :: tail)) c0 out0 :=
    ⟨isPlace, walked, goes, name, fuel, _, st, b, held, by rw [List.append_nil]; exact found,
      ⟨_, List.mem_cons_self, rfl⟩, edge, placed, base, rfl⟩
  -- It holds one place, with a value of the type the binding refers to.
  have single : ∀ g, contentIn (evalAll (R.setting src) u (st.applyAll (.read (name ++ " reference") r [] :: tail)))
      ((st.applyAll (.read (name ++ " reference") r [] :: tail)).canon (name ++ " reference")) = some g →
        ∃ X q0 ks w, (R.setting src).referent ty = some X ∧ g = .ref q0 ks ∧ ownedAt c0.store q0 = some w ∧
          (R.setting src).typed w X = true := by
    intro g content
    obtain ⟨X, refers⟩ := P.live.refers thr rfl u holds covers g ty content type1
    have there := P.live.typed thr u holds covers g ty X content type1 refers
    cases g with
    | owned _ =>
      obtain ⟨_, _, no⟩ := there
      exact no.elim
    | range rb es ks =>
      exfalso
      obtain ⟨t, mem, run⟩ := runTargets made u holds covers rb es ks content
      rw [targets1] at mem
      rw [off t mem] at run
      cases run
    | ref q0 ks =>
      obtain ⟨w, here, typed⟩ := there
      exact ⟨X, q0, ks, w, refers, rfl, here,
        typedHeld_owned (show typedHeld (R.setting src) (.owned w) X = true from typed)⟩
  obtain ⟨kp, h1, isH, reached, content⟩ := base_reached goes below (fun _ content => by
    obtain ⟨_, q0, ks, _, _, is_, _⟩ := single h content
    exact ⟨q0, ks, is_⟩) says
  obtain ⟨X, q0, ks, w, refers, is1, here, typed⟩ := single h1 content
  subst is1
  obtain ⟨keys, more, place_, _, rowLeads, offsets⟩ : StepsSay (R.params src) (R.source src) { place := q0, keys := ks }
      rest at_.path (st.applyAll (.read (name ++ " reference") r [] :: tail)) c0 u kp := by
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
  have rowLeads := rowLeads w (ownedAt_get here)
  -- The source takes the steps after the reference from that type.
  have selects : StepsSelected (R.params src) (R.source src) (R.setting src) X rest := by
    obtain ⟨_, onward⟩ := walked.1
    obtain ⟨_, selects⟩ := edge.ref_selects prem.accepts prem.reads prem.laws given.fn_ listed onward walked.2 found goes
    obtain rfl := Option.some.inj (selects.type.symm.trans type1)
    rcases selects.one with each | ⟨_, ts', _, node, nonempty, all⟩
    · have each := each X refers
      rw [steps] at each
      exact ⟨_, each⟩
    · exfalso
      have same : ts = ts' := targets1.symm.trans
        (ReadKey.targetsOf_node (acts_wellFormed prem.laws wf formed) (node?_mem node).1)
      subst same
      obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
      have run := all t mem
      rw [off t mem] at run
      cases run
  -- It is no number of selected entries, so each target is the place the source knows.
  have spots : ∀ t ∈ ts, AtSpot rp.root rp.path t := by
    rcases kind with spots | ⟨_, _, node, _, number, _⟩
    · exact spots
    · exfalso
      cases Option.some.inj (value.value.symm.trans node)
      have isInt : X = (R.setting src).int 64 false := Option.some.inj (refers.symm.trans number)
      rw [isInt] at selects
      exact ordinary (selects.count prem.laws measured rowLeads) _
        (RootTypes.rootTyOf_some version (tyOf_of_node? value.version)) number
  have edgeR : Kernel.OnEdge R src m prior s f (tail ++ later) (st.applyAll [.read (name ++ " reference") r []]) b1 mid :=
    onEdge_after (xs := [.read (name ++ " reference") r []]) edge first
  obtain ⟨_, _, _, formals, captures, v, hv, cv, _, after⟩ := operands_after given edgeR second empties placed1 holds covers
  have contentR : contentIn (evalAll (R.setting src) v (st.applyAll [.read (name ++ " reference") r []]))
      ((st.applyAll [.read (name ++ " reference") r []]).canon (name ++ " reference")) = some (.ref q0 ks) := by
    rw [canonR]
    rw [canon1] at content
    exact (after.carried.content (has_of_tyOf (tyOf_of_node? nodeR))).symm.trans content
  obtain ⟨p0, verR, tyR, source, q', ks', same, atRead⟩ := spot_at prem.laws cv
    (fun d some_ formal => P.captures gcut.cut.stands v hv cv rp.root d some_ formal)
    (fun t mem => spots t (by rw [targetsR] at mem; exact mem))
    (P.live.selected gcut v hv cv (.ref q0 ks) ty X contentR typeR refers).1
  cases same
  obtain ⟨act, mem, goesTo⟩ := use
  have atBase : SpotAt rp.root rp.path (st.applyAll (.read (name ++ " reference") r [] :: tail)) c0 u p0 verR tyR X source
      q0 := atRead.after after fixed (formals rp.root) captures here fun d formal version' type' =>
    P.live.passed thr.stands mem goesTo ((formals rp.root).trans formal) u holds covers source tyR
      ((captures d).trans (atRead.passed d formal)) (Option.bind_eq_some_iff.2 ⟨_, version', type'⟩)
  have settled := spot_holds given settles P found root fixes one fixed edge rfl base placed1 row ⟨act, mem, goesTo⟩ holds
    covers offsets atBase here typed
  have leads := selects.leads prem.laws measured prem.laws.count_words.slotted typed rowLeads settled
  obtain ⟨t, part, walk, there, typedPart⟩ := selects.walk prem.laws typed rowLeads leads settled
  -- The binding holds the key sets the root is reached with, which the offsets leave as they are.
  obtain ⟨_, _, _, formals0, _, v0, hv0, cv0, _, _⟩ := operands_after given edge base emptiesAll placed1 holds covers
  have under : formalValid st b rp.root = true → ks = rootKeys st b rp.root := by
    intro valid
    obtain ⟨g, get, _, read⟩ := BindingKeys.read_before prem.laws wf formed own version
      (fun a inside => rootless a (List.mem_cons_of_mem _ inside)) (placed v0 hv0 cv0 x.text r scope) base holds covers
    have same : g = .ref q0 ks := Option.some.inj (read.symm.trans content)
    subst same
    exact RootKeys.under_keys given.covered prem.accepts prem.reads prem.laws prem.sound given.fn_ edge hv0 cv0
      (Or.inr ⟨rp.path, spot⟩) (placed v0 hv0 cv0 x.text r scope) get (by rw [version]; rfl) valid
  refine ⟨p0, verR, tyR, X, source, q0, w, more, t, part, ks, ty,
    RootTypes.rootTyOf_some version (tyOf_of_node? value.version), refers, atBase, here, walk, there, typedPart, offsets,
    ?_, fun own1 => ?_, fun d formal1 => ?_⟩
  · have place_ : kp.place = ⟨q0.root, q0.path ++ more⟩ := place_
    have keys : kp.keys = ks := keys
    rw [isH]
    show Held.ref kp.place kp.keys = _
    rw [place_, keys]
  · have own0 : st.formal? rp.root = none := (formals0 rp.root).symm.trans own1
    refine (under ?_).trans ?_
    · unfold formalValid
      rw [own0]
      rfl
    · unfold rootKeys rootSource
      rw [own0]
      cases b.place rp.root <;> rfl
  · have formal0 : st.formal? rp.root = some d := (formals0 rp.root).symm.trans formal1
    have standS : StandCut R src m prior s f rd (.read (name ++ " reference") r [] :: tail) later st b held := by
      obtain ⟨recorded, row⟩ := row
      exact ⟨edge, emptiesAll, c0, out0, recorded, base, row⟩
    have validS := (P.parameters standS mem goesTo (by rw [formal0]; rfl) v0 hv0 cv0).1
    have valid1 := (P.parameters thr.stands mem goesTo (by rw [formal1]; rfl) u holds covers).1
    refine (under validS).trans ?_
    have same := BindingKeys.keys_after prem.laws wf formed rootless base ⟨u, holds, covers⟩ validS valid1
    rw [← same]
    unfold rootKeys
    rw [BindingKeys.source_at formal1 valid1, atBase.passed d formal1]
    rfl

end Frame

end Kernel.DescribeProof
