module

public import Whitefoot.DescribeProof.Expressions.RunParent
public import Whitefoot.DescribeProof.Expressions.RunKnown
public import Whitefoot.DescribeProof.Expressions.RunBases
public import Whitefoot.DescribeProof.KnownReferents.ExactCode

/-!
# Where the run that a place goes through starts (#2272)

Where the acts of a place know the root and the path of the reference they go through, and
that reference is of a run, the run starts at a fixed place (`run_named_at`). The reference
was read of a binding, or the acts formed it of a run a smaller place goes through. A
binding of a run holds one whose start its own acts kept (`Runs`). Any other binding with a
known place refers to no run, but for a parameter that was passed one.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend KnownReferents

/-- A valuation after some acts comes from one before them that gives each value there the
same content. -/
theorem kept_back {σ : StateSetting} (laws : StateLaws σ) :
    ∀ {acts : List (Act σ)} {st : State σ} {a c : ArrivalAt σ} {held out : SValuation → Prop},
      WF st → st.actsFormed acts = true → ActsTaken σ st acts a c held out →
    ∀ v, out v → CoversUnder σ (st.applyAll acts) c v →
      ∃ u, held u ∧ CoversUnder σ st a u ∧ RootKeys.Kept st u (st.applyAll acts) v
  | [], _, _, _, _, _, _, _, taken, v, holds, covers => by
    cases taken
    exact ⟨v, holds, covers, fun _ _ => rfl⟩
  | act :: acts, st, _, _, _, _, wf, formed, taken, v, holds, covers => by
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    obtain ⟨_, _, leads, tail⟩ := FormsProof.taken_cons taken
    obtain ⟨w, from_, _, after⟩ := kept_back laws (RootTypes.perform_wf laws wf one) more tail v holds covers
    obtain ⟨u, before, first, keeps⟩ := RootKeys.kept_act laws wf one (leads w from_)
    refine ⟨u, before, first, fun x known => ?_⟩
    exact (after x (has_of_sub (perform_addsWF laws wf act one).1.nodes known)).trans (keeps x known)

/-- A division has content only where the run it divides does. -/
theorem divided_content {σ : StateSetting} {st : State σ} (well : st.WellFormed = true) {name z lo hi : String}
    {t : RefTarget} {ty : σ.Ty} {mode : RangeMode} (node : st.node? name = some ⟨name, .val (.ref [t]), ty⟩)
    (capture : t.capture = .interval mode lo hi (some z)) {v : SValuation} {h : Held}
    (content : contentIn (evalAll σ v st) name = some h) : ∃ h', contentIn (evalAll σ v st) z = some h' := by
  have got := val_content well (node?_mem node).1 rfl content
  simp only [nodeContent] at got
  split at got
  · next u found =>
    have is := List.mem_singleton.1 (List.mem_of_find?_eq_some found)
    have capture : u.capture = .interval mode lo hi (some z) := by rw [is]; exact capture
    have run : u.capture.isRun = true := by rw [capture]; rfl
    unfold RefTarget.given at got
    rw [ite_eq_left run] at got
    split at got
    · split at got
      · next fits =>
        simp only [RefTarget.fits, capture] at fits
        split at fits
        · next held _ _ => exact ⟨_, held⟩
        · next held _ _ => exact ⟨_, held⟩
        · cases fits
      · cases got
    · cases got
  · cases got

/-- The place a row's reading gives a binding is the source's, but for a binding that an
atomic guard declares. -/
theorem place_reading {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {w : Tree → Tree} {r : String}
    {rp : ReferentPlace} (listed : (tree, rd, fuel, q, w) ∈ rowReads prm sp src f pt) (place : rd.place r = some rp) :
    selectedReferent (prm.storage src) f pt.pos r = some rp ∨ RootKeys.GuardBinding f pt r := by
  cases known : rd.referent r with
  | none => exact .inl (part_reading listed known place).1
  | some root =>
    rcases RootKeys.reading listed known with _ | ⟨guard, _⟩
    · unfold rowReads at listed
      split at listed
      · cases listed
      · next s hs =>
        dsimp only at listed
        rcases List.mem_cons.1 listed with is | listed
        · cases is
          exact .inl place
        rcases List.mem_append.1 listed with listed | listed
        · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
          cases is
          exact .inl place
        split at listed
        · next enabled =>
          cases List.mem_singleton.1 listed
          change (if (boundIn s.stmt 0 (pt.pos ++ [0])).any (·.2 == r) then some { root := referentName r }
            else selectedReferent (prm.storage src) f pt.pos r) = some rp at place
          split at place
          · next member =>
            exact .inr (RootKeys.guard_member hs enabled member)
          · exact .inl place
        · cases listed
    · exact .inr guard

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The type of each root of the function `fn`. -/
abbrev rootsOf (R : Reader) (src : SourceProgram) (fn : SourceFn) : String → (R.setting src).Ty → Prop :=
  RootTyped (R.params src) (R.stateParams src) (R.source src) fn

/-- The reference `v` names is of a run that starts at a fixed place of the function `fn`,
or of a number of selected entries. -/
abbrev RunAt (R : Reader) (src : SourceProgram) (fn : SourceFn) (st : State (R.setting src)) (v : String) : Prop :=
  RunName (fixesOf R src fn) (rootsOf R src fn) st v

/-- Each state on an edge of the function has what the source fixes of its bindings. -/
theorem edge_fixed (given : OperandPremises env start received m prior s f K fn rd q written)
    {acts : List (Act (R.setting src))} {S : State (R.setting src)} {b : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : OnEdge R src m prior s f acts S b held) :
    ∀ xs ys, acts = xs ++ ys → WF (S.applyAll xs) ∧ KnownReferents.Good (fixesOf R src fn) (S.applyAll xs) ∧
      RunsIn R src fn (S.applyAll xs) ∧ RootTypes.Typed (rootsOf R src fn) (S.applyAll xs) := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨initial, _, pre, post, _, transfer, rfl, _, _⟩ := edge
  intro xs ys eq
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have ident : (SPt.of f.point).fn = fn.name := (RootTypes.named_fn given.fn_).symm
  have cut : pre ++ acts ++ post = (pre ++ xs) ++ (ys ++ post) := by rw [eq]; simp only [List.append_assoc]
  obtain ⟨wf, good⟩ := good_along (G := fixesOf R src) H.accepts H.reads H.laws
    (source_sound H.accepts H.reads H.laws) (source_walks R src H.accepts H.reads H.laws) hf
    (SPt.of f.point) initial _ (pre ++ xs) (ys ++ post) transfer ident cut
  have runs := runs_along H.accepts H.reads H.laws hf transfer ident (pre ++ xs) (ys ++ post) cut
  have formed := transfers_formed R src H.accepts H.reads _ _ _ transfer
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R src transfer
  have here := ((RootTypes.part_coded R src H.accepts H.reads H.laws hg).2 _ part).1
  have same : g = fn := Formed.same_of_nodup_map H.reads.functionKeys g hg fn hf (here.symm.trans ident)
  rw [same] at part
  have typed := list_typed H.accepts H.reads H.laws hf part rfl formed (pre ++ xs) (ys ++ post) cut
  rw [State.applyAll_append] at wf good runs typed
  exact ⟨wf, good, runs, typed⟩

/-- Where a row reads a binding whose place it knows, and what it reads has a target that is
a run, the run starts at a fixed place. -/
theorem binding_named (given : OperandPremises env start received m prior s f K fn rd q written) {x r ref : String}
    {rest later : List (Act (R.setting src))} {S : State (R.setting src)} {b c : ArrivalAt (R.setting src)}
    {held out : SValuation → Prop} {rp : ReferentPlace} (scope : List.lookup x rd.names = some r)
    (place : rd.place r = some rp) (known : rp.path.contains (.index "*") = false)
    (edge : OnEdge R src m prior s f ((.read ref r [] :: rest) ++ later) S b held)
    (placed : NamesPlaced rd.names f.readAct S b held) (roots : Formed.Rootless rest)
    (taken : ActsTaken (R.setting src) S (.read ref r [] :: rest) b c held out)
    (target : ∃ t ∈ (S.applyAll (.read ref r [] :: rest)).targetsOf
      (S.applyAll (.read ref r [] :: rest)).nodes.length ref, t.capture.isRun = true)
    (there : ∃ v h, out v ∧ CoversUnder (R.setting src) (S.applyAll (.read ref r [] :: rest)) c v ∧
      contentIn (evalAll (R.setting src) v (S.applyAll (.read ref r [] :: rest)))
        ((S.applyAll (.read ref r [] :: rest)).canon ref) = some h) :
    RunAt R src fn (S.applyAll (.read ref r [] :: rest)) ref := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨_, _, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  have sound := source_sound H.accepts H.reads H.laws fn hf
  have atStart := edge_fixed given edge [] _ rfl
  have wf : WF S := atStart.1
  have good : KnownReferents.Good (fixesOf R src fn) S := atStart.2.1
  have runs : Runs (fixesOf R src fn) (rootsOf R src fn) S := atStart.2.2.1
  have formed := (RootTypes.formed_append (edge.formed H.accepts H.reads H.laws).2).1
  obtain ⟨one, more⟩ := RootTypes.formed_cons formed
  have w1 := RootTypes.perform_wf H.laws wf one
  have keeps := RootTypes.keeps_acts H.laws w1 more
  have wt : WF (S.applyAll (.read ref r [] :: rest)) := RootTypes.applyAll_wf H.laws wf formed
  obtain ⟨t, mem, run⟩ := target
  have on : ¬ OffRuns (S.applyAll (.read ref r [] :: rest)) ref := by
    rintro ⟨_, _, ts, rfl, node, _, plain⟩
    rw [named_targets wt node] at mem
    rw [plain t mem] at run
    cases run
  rcases place_reading listed place with selected | guard
  · cases kind : rp.run with
    | true =>
      have of_ : (fixesOf R src fn).run r := by
        show RunOf _ fn r
        exact ⟨f.point.pos, rp, selected, kind, known⟩
      exact (read_exact H.laws sound wf good runs of_ one).kept keeps
    | false =>
      have from_ : (∃ R', (fixesOf R src fn).refers r R') ∨ (fixesOf R src fn).part r := by
        show (∃ R', Points fn r R') ∨ KnownReferents.PartOf _ fn r
        by_cases whole : rp.path = []
        · exact .inl ⟨rp.root, f.point.pos, selected_whole selected kind whole⟩
        · exact .inr ⟨rp.root, rp.path, f.point.pos, rp, selected, kind, whole, known, rfl, rfl⟩
      rcases read_start (types := rootsOf R src fn) H.laws sound wf good from_ one with off | exact_
      · exact absurd (off.acts H.laws w1 more) on
      · exact exact_.kept keeps
  · exfalso
    obtain ⟨v, h, admit, covers, value⟩ := there
    have own := (edge.named H.accepts H.reads H.laws given.fn_ listed scope).1
    obtain ⟨ver, version⟩ := KnownReferents.read_version one
    obtain ⟨u, holds, first⟩ := (FormsProof.acts_back taken ⟨v, admit, covers⟩).1
    obtain ⟨h', get, _, _⟩ := BindingKeys.read_before H.laws wf.wellFormed formed own version roots
      (placed u holds first x r scope) taken admit covers
    have stored := RootKeys.stored_at first own version
    rw [placed u holds first x r scope, Option.bind_some, get] at stored
    obtain ⟨_, _, _, _, t', fixed, plain⟩ := guard_read given guard edge version holds stored
    obtain ⟨_, _, _, all⟩ := fixed_targets H.laws wf fixed own version formed
    rw [all] at mem
    rw [List.mem_singleton.1 mem, plain] at run
    cases run

/-- A run that an act divides at a known place, or forms of the storage there, starts at a
fixed place where the run it divides does (`inner`). -/
theorem division_named (given : OperandPremises env start received m prior s f K fn rd q written) {ref : String}
    {fuel : Nat} {run : RunBorrow} {e : Tree} {bs ls us tail later : List (Act (R.setting src))}
    {lo hi : String} {at1 : PlaceAt} {ty : (R.setting src).Ty} {made : RunSource} {root : String} {path : SPath}
    (parts : RunActsOf rd ref fuel run e bs at1 ls lo us hi ty made
      [.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo))])
    (place : made.place = some (root, path)) (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e)
    {S : State (R.setting src)} {b c : ArrivalAt (R.setting src)} {held out : SValuation → Prop}
    (edge : OnEdge R src m prior s f ((bs ++ (ls ++ us)) ++
      ((.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo)) :: tail) ++ later)) S b held)
    (placed : NamesPlaced rd.names f.readAct S b held)
    (taken : ActsTaken (R.setting src) S ((bs ++ (ls ++ us)) ++
      (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo)) :: tail)) b c held out)
    (there : ∃ v h, out v ∧ CoversUnder (R.setting src) (S.applyAll ((bs ++ (ls ++ us)) ++
      (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo)) :: tail))) c v ∧
      contentIn (evalAll (R.setting src) v (S.applyAll ((bs ++ (ls ++ us)) ++
        (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
          (.sub (.name hi) (.name lo)) :: tail))))
        ((S.applyAll ((bs ++ (ls ++ us)) ++
          (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
            (.sub (.name hi) (.name lo)) :: tail))).canon ref) = some h)
    (inner : ∀ {y : String} {rp : ReferentPlace} (c0 : ArrivalAt (R.setting src)) (out0 : SValuation → Prop),
      ActsTaken (R.setting src) S bs b c0 held out0 → at1.through = some y → at1.referent = some rp →
      rp.path.contains (.index "*") = false →
      (∃ t ∈ (S.applyAll bs).targetsOf (S.applyAll bs).nodes.length y, t.capture.isRun = true) →
      (∃ v h, out0 v ∧ CoversUnder (R.setting src) (S.applyAll bs) c0 v ∧
        contentIn (evalAll (R.setting src) v (S.applyAll bs)) ((S.applyAll bs).canon y) = some h) →
      RunAt R src fn (S.applyAll bs) y) :
    RunAt R src fn (S.applyAll ((bs ++ (ls ++ us)) ++
      (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo)) :: tail))) ref := by
  obtain ⟨_, _, H⟩ := given.premises
  obtain ⟨wfS, formed⟩ := edge.formed H.accepts H.reads H.laws
  obtain ⟨formed1, formed2⟩ := RootTypes.formed_append formed
  obtain ⟨formedBase, formedEnds⟩ := RootTypes.formed_append formed1
  rw [State.applyAll_append] at formed2
  have formedLast := (RootTypes.formed_append formed2).1
  obtain ⟨wt, good, _, typed⟩ := edge_fixed given edge (bs ++ (ls ++ us)) _ rfl
  rw [State.applyAll_append] at wt good typed
  obtain ⟨c1, mid, first, last⟩ := FormsProof.taken_split (bs ++ (ls ++ us)) taken
  obtain ⟨c0, out0, base, ends⟩ := FormsProof.taken_split bs first
  rw [State.applyAll_append] at last
  rw [State.applyAll_append, State.applyAll_append] at there ⊢
  obtain ⟨one, more⟩ := RootTypes.formed_cons formedLast
  have keeps := RootTypes.keeps_acts H.laws (RootTypes.perform_wf H.laws wt one) more
  refine RunName.kept (divides_exact H.laws wt good typed one ?_) keeps
  intro mode lo' hi' y same
  have parent : made.parent = some y := (Capture.interval.inj same).2.2.2
  obtain ⟨_, _, _, _, _, _, _, ways⟩ := source_cases parts.source
  rcases ways with ⟨_, _, _, ⟨_, atX, from_⟩, places⟩ | ⟨_, ⟨_, _, _, none_⟩ | ⟨_, none_, _⟩ | ⟨_, none_, _⟩⟩
  rotate_left
  · cases none_.symm.trans parent
  · cases none_.symm.trans parent
  · cases none_.symm.trans place
  have through : at1.through = some y := atX.trans (from_.symm.trans parent)
  obtain ⟨rp, referent, known, _, _⟩ := places root path place
  have edge1 := edge
  rw [List.append_assoc bs (ls ++ us)] at edge1
  obtain ⟨_, empties⟩ :=
    parts.parent_cut given is borrowed mem origin (later := tail ++ later) edge1 placed base through
  have makes := (place_made parts.base).2 y through
  have quiet := (Formed.walks_rootless rd fuel).place _ _ _ parts.base
  have atEnd := (placed.after base quiet).after ends (fun act ha => (empties act ha).1)
  obtain ⟨v, h, admit, covers, value⟩ := there
  obtain ⟨u, admitU, coversU, back⟩ := kept_back H.laws wt formedLast last v admit covers
  -- The run divided has content where the division does.
  obtain ⟨_, _, source⟩ := FixedSource.interval one
  have typedRef : RootTypes.valueTy (((S.applyAll bs).applyAll (ls ++ us)).perform
      (.formRange ref (ref ++ " length") root path ty (.interval made.mode lo hi made.parent)
        (.sub (.name hi) (.name lo)))) ref = some ty := by
    unfold RootTypes.valueTy State.tyOf
    rw [source.canon, source.node]
    rfl
  have named := (keeps.names.canon (RootTypes.known_of_ty typedRef)).trans source.canon
  have value := (congrArg (contentIn (evalAll (R.setting src) v _)) named).symm.trans value
  obtain ⟨h', inside⟩ := divided_content (z := ((S.applyAll bs).applyAll (ls ++ us)).canon y)
    (lo := ((S.applyAll bs).applyAll (ls ++ us)).canon lo) (hi := ((S.applyAll bs).applyAll (ls ++ us)).canon hi)
    (mode := made.mode) (RootTypes.applyAll_wf H.laws wt formedLast).wellFormed (keeps.nodes _ _ source.node)
    (by rw [parent]; rfl) value
  -- Its name and its targets are those it has after the acts of the base.
  obtain ⟨_, _, _, _, _, before, ok, cov, _, after⟩ :=
    operands_after given (onEdge_after edge1 base) ends empties atEnd admitU coversU
  have called := makes.known H.laws wfS formedBase
  obtain ⟨_, typedY⟩ := FormsProof.made_typed H.laws wfS formedBase quiet makes
  have has_ := has_of_tyOf typedY
  have alias_ := after.carried.names y called
  have hasEnd := has_of_sub after.carried.adds.nodes has_
  rw [alias_] at inside
  have content := (after.carried.content has_).symm.trans ((back _ hasEnd).symm.trans inside)
  have target : ∃ t ∈ (S.applyAll bs).targetsOf (S.applyAll bs).nodes.length y, t.capture.isRun = true := by
    have divides := one
    rw [parent] at divides
    simp only [Act.formedIn, Bool.and_eq_true] at divides
    have some_ := divides.2.2.1.1.1
    have all := divides.2.2.2
    rw [FormsProof.targets_carried after.carried called has_] at some_ all
    obtain ⟨t, mem⟩ := List.exists_mem_of_ne_nil ((S.applyAll bs).targetsOf (S.applyAll bs).nodes.length y)
      (fun none_ => by rw [none_] at some_; cases some_)
    have each := List.all_eq_true.1 all t mem
    simp only [Bool.and_eq_true, beq_iff_eq] at each
    refine ⟨t, mem, ?_⟩
    unfold Capture.isRun
    rw [each.1.1.2]
    rfl
  exact (inner c0 out0 base through referent known target ⟨before, h', ok, cov, content⟩).kept
    (RootTypes.keeps_acts H.laws (RootTypes.applyAll_wf H.laws (wellFormed_iff.1 wfS) formedBase) formedEnds)

/-- Where the acts of a place know the root and the path of the reference they go through,
and the reference has a target that is a run, the run starts at a fixed place. A division
asks that each target of the run it divides is a run, so the same is known of that one. -/
theorem run_named_at (given : OperandPremises env start received m prior s f K fn rd q written) :
    ∀ (n : Nat) {name : String} {p : Tree} {at_ : PlaceAt} {ref : String}
      {done after later : List (Act (R.setting src))} {S : State (R.setting src)} {b c : ArrivalAt (R.setting src)}
      {held out : SValuation → Prop} {rp : ReferentPlace},
      p.prod = "place" → WalkedOn R src f fn rd q written p → at_.through = some ref →
      placeActs rd name n p = some (done ++ after, at_) → ActsMake done ref →
      OnEdge R src m prior s f (done ++ (after ++ later)) S b held → NamesPlaced rd.names f.readAct S b held →
      ActsTaken (R.setting src) S done b c held out →
      at_.referent = some rp → rp.path.contains (.index "*") = false →
      (∃ t ∈ (S.applyAll done).targetsOf (S.applyAll done).nodes.length ref, t.capture.isRun = true) →
      (∃ v h, out v ∧ CoversUnder (R.setting src) (S.applyAll done) c v ∧
        contentIn (evalAll (R.setting src) v (S.applyAll done)) ((S.applyAll done).canon ref) = some h) →
      RunAt R src fn (S.applyAll done) ref := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro name p at_ ref done after later S b c held out rp is walked through found makes edge placed taken referent
      known target there
    cases n with
    | zero => unfold placeActs at found; cases found
    | succ n =>
      have rootless : Formed.Rootless done := fun a ha => Formed.place_rootless found a (List.mem_append_left _ ha)
      obtain ⟨x, r, steps, kids, scope, ways⟩ := place_cases found
      rcases ways with ⟨_, _, _, none_, _⟩ | ⟨_, _, _, tail, _, _, _, eq, _, goes, atBinding⟩ |
        ⟨above, step, rest, run, acts, made, tail, split_, plain, range, borrowed, ran, _, eq, _, goes, atRun⟩
      · cases through.symm.trans none_
      · have named : name ++ " reference" = ref := Option.some.inj (goes.symm.trans through)
        rw [named] at eq
        cases done with
        | nil =>
          obtain ⟨_, mem, _⟩ := makes
          cases mem
        | cons act rest =>
          obtain ⟨rfl, _⟩ := List.cons.inj eq
          exact binding_named given scope (atBinding.symm.trans referent) known edge placed
            (fun a ha => rootless a (List.mem_cons_of_mem _ ha)) taken target there
      · have named : name ++ " run" = ref := Option.some.inj (goes.symm.trans through)
        rw [named] at ran
        obtain ⟨⟨root, path⟩, place, _⟩ := Option.map_eq_some_iff.1 (atRun.symm.trans referent)
        cases n with
        | zero => unfold runActs at ran; cases ran
        | succ k =>
          obtain ⟨bs, at1, ls, lo, us, hi, ty, form, parts, rfl⟩ := run_cases ran
          have forms := parts.forms
          cases forms with
          | part _ none_ _ _ => cases none_.symm.trans place
          | below _ _ none_ _ _ _ => cases none_.symm.trans place
          | known root' path' place' =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (place'.symm.trans place))
            have mem := (walkedOn_steps given is walked kids).2 above step rest split_ plain range
            have origin := origin_range walked.2 is (by rw [kids, split_]) (x := x) (above := above) (step := step)
              (rest := rest)
            obtain ⟨_, _, H⟩ := given.premises
            obtain ⟨wfS, formed⟩ := edge.formed H.accepts H.reads H.laws
            obtain ⟨last, inside, main⟩ := makes
            obtain ⟨before, more, rfl⟩ := List.append_of_mem inside
            rw [← List.append_assoc (before ++ last :: more) after later] at formed
            have formed := (RootTypes.formed_append formed).1
            rw [eq] at formed
            obtain ⟨first, final⟩ := align_producer H.laws wfS formed rfl before last (more ++ after)
              (by rw [← eq]; simp only [List.append_assoc, List.cons_append, List.nil_append]) main
            subst first final
            rw [List.append_assoc bs ls us] at taken there ⊢
            refine division_named given parts place rfl borrowed mem origin (later := after ++ later)
              (by simpa only [List.append_assoc] using edge) placed taken there ?_
            intro y rp' c0 out0 base through' referent' known' target' there'
            obtain ⟨is', walked'⟩ := base_walked given (e := borrowOf (.node p.prod ((.node "pbase" [.leaf x] :: above) ++ [step])))
                rfl borrowed mem origin
            have edge' := edge
            simp only [List.append_assoc] at edge'
            obtain ⟨left, edge'⟩ : ∃ l, OnEdge R src m prior s f (bs ++ l) S b held := ⟨_, edge'⟩
            exact ih k (by omega) (done := bs) (after := []) (later := left) is' walked' through'
              (by rw [List.append_nil]; exact parts.base) ((place_made parts.base).2 _ through') edge' placed base
              referent' known' target' there'

/-- The same of a cut among the acts of a place, or after them, where the reference holds a
run. -/
theorem MadeCut.run_named (given : OperandPremises env start received m prior s f K fn rd q written)
    (targets : RunTargets R src m prior s f fn rd q written) {p : Tree} {at_ : PlaceAt} {ref : String}
    {after later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (cut : MadeCut R src m prior s f fn rd q written p at_ ref after later st c out)
    {rp : ReferentPlace} (referent : at_.referent = some rp) (known : rp.path.contains (.index "*") = false)
    {v : SValuation} (admit : out v) (covers : CoversUnder (R.setting src) st c v) {rb : RunBase} {es ks : List Place}
    (value : contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks)) :
    RunAt R src fn st ref := by
  have target := targets cut v admit covers rb es ks value
  obtain ⟨name, fuel, done, S, b, held, found, makes, edge, placed, taken, rfl⟩ := cut.acts
  exact run_named_at given fuel cut.is cut.walked cut.through found makes edge placed taken referent known target
    ⟨v, _, admit, covers, value⟩

end Kernel.DescribeProof
