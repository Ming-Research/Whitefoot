module

public import Whitefoot.DescribeProof.KnownReferents.Transfers
public import Whitefoot.DescribeProof.RootTypes.Placed

/-!
# The bindings that hold one reference, along a function's code (part L8, #2193)

Where the acts of each edge of a function keep what `Good` says (`FnWalks`), so
do those of each entry of its code (`table_walks`): the walk of an edge past
invariant statements only parts its acts by the roots that leave. The rounds
that settle the headers of the function's loops take the places a header
summarizes from states of the code, where no reference is to a binding whose
referent the source fixes (`states_clear`), so no header summarizes one or gives
one a version (`settle_avoids`). `good_states` says then that what `Good` says
holds of the state of each point of an accepted program's function.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open RootTypes (Measured headerInfo)
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {F : Fixes}

/-! ## The entries of the code -/

/-- What the code of a function owes at a point: the lists of acts its state is
made with are walks from the function's points, a header avoids the bindings
whose referent the source fixes, and an entry fixes what the source does. -/
def IntoWalks (F : Fixes) (fn : String) : Into σ SPt → Prop
  | .entry sig => Enters F sig
  | .step q acts => q.fn = fn ∧ Walks F acts
  | .join _ _ ins => ∀ x ∈ ins, x.1.fn = fn ∧ Walks F x.2
  | .header q acts h => (q.fn = fn ∧ Walks F acts) ∧ Avoids F h
  | .continuation q before _ after => q.fn = fn ∧ Walks F before ∧ Walks F after
  | .invariant q acts _ _ => q.fn = fn ∧ Walks F acts

theorem passChain_walks {fn : String} (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt)
    (label : String) (here : base.fn = fn) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      start.1.fn = fn ∧ Walks F start.2 → (∀ x ∈ pts, IntoWalks F fn x.2) →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, IntoWalks F fn x.2) ∧
        (passChain f inv base label start passed j pts).2.1.1.fn = fn ∧
        Walks F (passChain f inv base label start passed j pts).2.1.2 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h all => ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
  | cons p rest ih =>
    intro start j pts h all
    cases p with
    | header q => exact ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts h all
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        rw [step]
        obtain ⟨later, now⟩ := h.2.parted plain
        refine ih _ _ _ ⟨here, later⟩ fun x hx => ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact all x hx
        · cases List.mem_singleton.1 hx
          exact ⟨h.1, now⟩

/-- The acts of an edge are walks: those of its row, those that follow its call,
and those that evaluate the arguments of a call it starts. -/
structure EdgeWalks (F : Fixes) (e : SymEdge σ) : Prop where
  acts : Walks F e.acts
  after : ∀ c, e.call = some c → Walks F c.after
  start : ∀ x, e.start = some x → Walks F x.1

theorem chainOf_walks {fn : String} (f : SourceFn) (inv : SPos → Option LocalInvariant) {e : SymEdge σ}
    (here : (SPt.of e.src).fn = fn) (W : EdgeWalks F e) :
    (∀ x ∈ (chainOf f inv e).2.1, IntoWalks F fn x.2) ∧ (chainOf f inv e).2.2.1.1.fn = fn ∧
      Walks F (chainOf f inv e).2.2.1.2 := by
  cases called : e.call with
  | none =>
    rw [RootTypes.chainOf_none f inv e called]
    exact passChain_walks f inv _ _ here e.passed _ 0 [] ⟨here, W.acts⟩ fun _ h => by cases h
  | some c =>
    obtain ⟨keep, plain, shape⟩ := RootTypes.chainOf_some f inv e called
    rw [shape]
    obtain ⟨later, now⟩ := (W.after c called).parted (keep := keep) fun a h => plain a (.inl h)
    refine passChain_walks f inv _ _ here e.passed _ 0 _ ⟨here, later⟩ fun x hx => ?_
    cases List.mem_singleton.1 hx
    exact ⟨here, W.acts, now⟩

/-! ## The headers -/

/-- What the source alone gives a loop's header gives these bindings no version
and rebinds none. -/
structure OpenAvoids (F : Fixes) (o : OpenHeader σ) : Prop where
  scope : ∀ r ∈ o.scope, ¬ F.Whole r
  holders : ∀ r ∈ o.holders, ¬ F.Whole r
  summaries : o.info.summaries = []
  binder : ∀ b, o.info.counted = some b → ¬ F.Whole b.root
  writes : ∀ w ∈ o.info.writes, ¬ F.Whole w.1

theorem header_avoids {o : OpenHeader σ} (A : OpenAvoids F o)
    (resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace)))
    {sums : List (String × List HeaderLoc)} (holders : ∀ x ∈ sums, ¬ F.Whole x.1)
    (targets : ∀ x ∈ sums, ∀ l ∈ x.2, ¬ F.Whole l.root) :
    Avoids F { o.header resolve with summaries := sums } := by
  refine ⟨fun w hw => ?_, holders, targets, A.binder⟩
  have hw : w ∈ (o.header resolve).writes := hw
  unfold OpenHeader.header at hw
  rcases List.mem_append.1 hw with hw | hw
  · exact A.scope _ (List.contains_iff_mem.1 (List.mem_filter.1 hw).2)
  · exact A.writes w hw

theorem header_first {o : OpenHeader σ} (A : OpenAvoids F o)
    (resolve : SPt × List (Act σ) → String → RowRegion → Option (List (String × ChangedPlace))) :
    Avoids F (o.header resolve) := by
  have none_ : (o.header resolve).summaries = [] := A.summaries
  have h := header_avoids A resolve (sums := []) (fun _ h => by cases h) fun _ h => by cases h
  refine ⟨h.writes, fun x hx => ?_, fun x hx => ?_, A.binder⟩ <;> rw [none_] at hx <;> cases hx

/-- The acts of each edge of a function are walks, its entry fixes what the
source does, and a binding whose referent the source fixes is a known reference,
no referent of another and no binder of a counted loop. -/
structure FnWalks (F : Fixes) (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : Prop where
  live : ∀ e ∈ liveEdges prm sp src f, EdgeWalks F e
  exits : ∀ e ∈ exitEdges prm sp src f, EdgeWalks F e
  entry : ∀ sig, sp.entry f = some sig → Enters F sig
  known : ∀ r, F.Whole r → knownReference f r = true
  statics : ∀ q, ∀ p ∈ staticRefs f q, ¬ F.Whole p.2
  counted : ∀ q s0 x, stmtAt f.body q = some s0 → s0.stmt.prod = "for_stmt" → bindsIn s0.stmt 0 = [x] →
    ¬ F.Whole (binderName x (q ++ [0]))

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {c : SrcCode σ}
  {derives : State σ → Obligation → Bool}

theorem headerOf_avoids (W : FnWalks F prm sp src f) {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)}
    {o : OpenHeader σ} (h : Kernel.headerOf prm sp src f q head edges = some o) : OpenAvoids F o := by
  have bound : ∀ r ∈ ((scopeAt f q).map (·.2)).filter fun r => !knownReference f r, ¬ F.Whole r := by
    intro r hr whole
    have off := (List.mem_filter.1 hr).2
    rw [W.known r whole] at off
    cases off
  have scope : ∀ r ∈ (((scopeAt f q).map (·.2)).filter fun r => !knownReference f r) ++
      ((staticRefs f q).filter fun p =>
        !f.refParams.contains p.1 || (σ.rowWrites f.name).any (·.1 == p.1)).map (·.2), ¬ F.Whole r := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact bound r hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      exact W.statics q p (List.mem_filter.1 hp).1
  have holding : ∀ (t : String → Bool), ∀ r ∈ ((((scopeAt f q).map (·.2)).filter fun r =>
      !knownReference f r).filter t).eraseDups, ¬ F.Whole r := fun t r hr =>
    bound r (List.mem_filter.1 (List.mem_eraseDups.1 hr)).1
  unfold Kernel.headerOf at h
  split at h
  · rename_i s0 at'
    dsimp only at h
    split at h
    · cases h
      exact ⟨scope, holding _, rfl, (fun b hb => by cases hb), fun w hw => by cases hw⟩
    · split at h
      · rename_i kind
        split at h
        · rename_i x binds
          cases h
          have own := W.counted q s0 x at' (by simpa using kind) binds
          refine ⟨scope, holding _, rfl, fun b hb => ?_, fun w hw => ?_⟩
          · cases hb
            exact own
          · dsimp only at hw
            split at hw
            · cases List.mem_singleton.1 hw
              exact own
            · cases hw
        · cases h
      · cases h
  · cases h

/-- Every header in a list avoids these bindings. -/
def AllAvoid (F : Fixes) (hs : List (SPt × HeaderInfo)) : Prop := ∀ x ∈ hs, Avoids F x.2

theorem headerInfo_avoids (W : FnWalks F prm sp src f) (all : AllAvoid F settled) {q : SPos} {head : SourcePt}
    {edges : List (SymEdge σ)} {o : OpenHeader σ} (h : Kernel.headerOf prm sp src f q head edges = some o) :
    Avoids F (headerInfo f settled q o) := by
  unfold headerInfo
  cases found : settled.lookup { fn := f.name, pos := q, tag := "header" } with
  | none => exact header_first (headerOf_avoids W h) _
  | some info => exact all _ (RootTypes.lookup_mem found)

/-! ## The table -/

theorem exit_at {e : SymEdge σ} (h : e ∈ exitEdges prm sp src f) : e.src.fn = f.name ∧ e.src.caller = none := by
  have here := (List.mem_filter.1 h).1
  rw [fnEdges_eq] at here
  obtain ⟨_, fn, caller, _⟩ := edge_at prm sp src f (List.mem_filter.1 here).1
  exact ⟨fn, caller⟩

theorem of_fn {p : SourcePt} (fn : p.fn = f.name) (caller : p.caller = none) : (SPt.of p).fn = f.name := by
  rw [SPt.of_plain caller]
  exact fn

/-- Each entry of the code `buildFn` makes under headers that avoid these
bindings is as `IntoWalks` says, and so are the ends of the chains that go back
to a header and the acts that evaluate a started call's arguments. -/
theorem table_walks (W : FnWalks F prm sp src f) (entry : sp.entry f = some sig) (all : AllAvoid F settled) :
    (∀ t ∈ (buildFn prm sp src f settled).table, IntoWalks F f.name t.2) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, x.1.fn = f.name ∧ Walks F x.2) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, s.1.fn = f.name ∧ Walks F s.2.1 := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) =>
    have at_ := live_at prm sp src f he
    chainOf_walks (F := F) f (sp.localInvariant f) (of_fn at_.2.1 at_.2.2) (W.live e he)
  have retained : ∀ e ∈ liveEdges prm sp src f,
      (edgeEnd prm sp src f e).1.fn = f.name ∧ Walks F (edgeEnd prm sp src f e).2 := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2
  have staged : ∀ a ∈ fnReads prm sp src f,
      let x := EdgeLayout.readInput (fnReads prm sp src f) a
      x.1.fn = f.name ∧ Walks F x.2 := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [raw]
    exact (chain e he).1 _ row
  refine ⟨fun t ht => ?_, fun n hn x hx => ?_, fun s hs => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · have walked := passChain_walks (σ := σ) (F := F) (fn := f.name) f (sp.localInvariant f)
        { fn := f.name, pos := [], tag := "entry" } "entry" rfl (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] ⟨rfl, .nil⟩ fun _ h => by cases h
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact W.entry sig entry
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact (chain e he).1 t raw
      obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
      · rw [direct] at row
        rw [List.mem_singleton.mp row]
        exact staged a ha
      obtain ⟨p, j, fk, ins, _, shape, _, _, inputs⟩ := joined
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · rw [eq]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [List.mem_singleton.mp row]
        have mem : (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f :=
          stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
            (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩)
        obtain ⟨e, he, tag, eq, _⟩ := point_slot prm sp src f mem
        change p = _ at eq
        have at_ := live_at prm sp src f he
        exact ⟨by rw [eq]; exact of_fn at_.2.1 at_.2.2, .nil⟩
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, _, rest, o, opened, shape, _⟩ := RootTypes.headerPart_shape prm sp src f settled found
      have walked := passChain_walks (σ := σ) (F := F) (fn := f.name) f (sp.localInvariant f)
        { fn := f.name, pos := q, tag := "header" } "header" rfl rest
        ({ fn := f.name, pos := q, tag := "header" }, []) 0 [] ⟨rfl, .nil⟩ fun _ h => by cases h
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact ⟨(chain e he).2, headerInfo_avoids W all opened⟩
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, is⟩ := List.mem_filterMap.1 hr
      subst eq
      rcases RootTypes.joined_shape prm sp src f is with ⟨e, he, _, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
      · rw [one]
        exact retained e he
      · rw [one]
        intro x hx
        obtain ⟨e, he, _, _, rfl⟩ := each x hx
        exact retained e he
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      obtain ⟨efn, caller⟩ := exit_at he
      have E := W.exits e he
      have own := of_fn efn caller
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton] at ht
          subst ht
          exact ⟨own, E.acts⟩
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨own, E.acts, .nil⟩
          · exact ⟨own, E.after call called⟩
  · rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := RootTypes.headerPart_shape prm sp src f settled found
    obtain ⟨y, hy, eq⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    obtain ⟨e, he, rfl⟩ := each y hy
    rw [eq]
    exact retained e he
  · have starts : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [starts] at hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 eq
    have at_ := live_at prm sp src f he
    exact ⟨of_fn at_.2.1 at_.2.2, (W.live e he).start x hx⟩

/-! ## The states that settle the headers -/

/-- No state of a code whose acts form no reference to these bindings has one,
whatever the code forms. -/
theorem states_clear {fn : String}
    (each : ∀ p ∈ SymCode.order c, IntoWalks F fn (SymCode.into c p) ∨ SymCode.into c p = .step p []) :
    ∀ x ∈ statesOf c derives, Clear (fun r => ¬ F.Whole r) x.2 := by
  have acts : ∀ {st : State σ} {as : List (Act σ)}, Clear (fun r => ¬ F.Whole r) st → Walks F as →
      Clear (fun r => ¬ F.Whole r) (st.applyAll as) := fun h w => clear_acts h w.forms
  unfold statesOf
  refine fold_keeps (P := fun acc : List (SPt × State σ) => ∀ x ∈ acc, Clear (fun r => ¬ F.Whole r) x.2) _ _
    (fun _ h => by cases h) fun acc old p hp => ?_
  have look : ∀ q st, acc.lookup q = some st → Clear (fun r => ¬ F.Whole r) st := fun q st h =>
    old _ (RootTypes.lookup_mem h)
  split
  · next st made =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold transfer at made
      obtain ⟨s, rule, rfl⟩ := Option.map_eq_some_iff.1 made
      refine (stores_readMeasures s).clear ?_
      rcases (each p hp).symm with none_ | W
      · rw [none_] at rule
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact look p t ht
      cases into : SymCode.into c p with
      | entry sig =>
        rw [into] at rule W
        cases rule
        exact clear_entry sig (show Enters F sig from W).apart
      | step q as =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact acts (look q t ht) W.2
      | join j fk ins =>
        rw [into] at rule W
        dsimp only [transferRule] at rule
        split at rule
        · next fs sts hf hs =>
          cases rule
          refine clear_join j (look fk fs hf) fun s hs' => ?_
          obtain ⟨y, hy, made⟩ := StateProof.Extend.mapM_mem _ hs s hs'
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 made
          exact acts (look y.1 t ht) (W y hy).2
        · cases rule
      | header q as h =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact (stores_header derives _ h W.2.targets).clear (acts (look q t ht) W.1.2)
      | continuation q before info after =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact acts ((stores_call _ info).clear (acts (look q t ht) W.2.1)) W.2.2
      | invariant q as inv site =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact (stores_invariant derives _ inv site).clear (acts (look q t ht) W.2)
    · exact old x hx
  · exact old

/-- Locations and those of the values read on the way, each below a root `A` has. -/
def LocsIn (A : String → Prop) (r : List HeaderLoc × List (String × List HeaderLoc)) : Prop :=
  (∀ l ∈ r.1, A l.root) ∧ ∀ e ∈ r.2, ∀ l ∈ e.2, A l.root

/-- The locations of a reference lie below roots no binding of these is, where
its state refers to none and the headers so far summarize none. -/
theorem locations_clear {A : String → Prop} {st : State σ} (c : Clear A st) {known : String → Option HeaderLoc}
    (saved : ∀ choice l, known choice = some l → A l.root) : ∀ (n : Nat) (x : String)
      (seen : List (String × List HeaderLoc)), (∀ e ∈ seen, ∀ l ∈ e.2, A l.root) →
      LocsIn A (st.locationsIn (fun _ => true) (fun t _ => t.choice.bind known) n x seen) := by
  intro n
  induction n with
  | zero => exact fun _ _ h => ⟨fun _ h => (by cases h), h⟩
  | succ n ih =>
    intro x seen old
    unfold State.locationsIn
    split
    · next ls found => exact ⟨old _ (lookup_some_mem found), old⟩
    · split
      next ls' seen' made =>
      have all : LocsIn A (ls', seen') := by
        rw [← made]
        refine fold_keeps (P := LocsIn A) _ _ ⟨fun _ h => (by cases h), old⟩ fun acc held t ht => ?_
        obtain ⟨ls, seen'⟩ := acc
        obtain ⟨h1, h2⟩ := held
        have here : A t.root := targetsOf_clear c _ (List.mem_filter.1 ht).1
        have more : ∀ (ms : List HeaderLoc), (∀ l ∈ ms, A l.root) → ∀ l ∈ ls ++ ms, A l.root :=
          fun ms hm l hl => (List.mem_append.1 hl).elim (h1 l) (hm l)
        have mapped : ∀ (g : HeaderLoc → HeaderLoc) (ps : List HeaderLoc), (∀ l, (g l).root = l.root) →
            ∀ l ∈ (ps.filter (·.root == t.root)).map g, A l.root := by
          intro g ps same l hl
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
          rw [same, eq_of_beq (List.mem_filter.1 hm).2]
          exact here
        dsimp only
        split
        · refine ⟨more _ fun l hl => ?_, h2⟩
          obtain ⟨choice, _, hk⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hl)
          exact saved choice l hk
        · refine ⟨more _ (mapped _ _ ?_), (ih _ seen' h2).2⟩
          intro l
          split <;> rfl
        · refine ⟨more _ (mapped _ _ ?_), (ih _ seen' h2).2⟩
          intro l
          split <;> rfl
        · refine ⟨more _ fun l hl => ?_, h2⟩
          rw [List.mem_singleton.1 hl]
          split <;> exact here
      refine ⟨fun l hl => all.1 l (List.mem_eraseDups.1 hl), fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact fun l hl => all.1 l (List.mem_eraseDups.1 hl)
      · exact all.2 e he

theorem joinLoc_clear {A : String → Prop} {ls : List HeaderLoc} {l : HeaderLoc} (h : ∀ d ∈ ls, A d.root)
    (hl : A l.root) : ∀ d ∈ joinLoc ls l, A d.root := by
  intro d hd
  unfold joinLoc at hd
  split at hd
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
    split <;> exact h m hm
  · rcases List.mem_append.1 hd with hd | hd
    · exact h d hd
    · rw [List.mem_singleton.1 hd]
      exact hl

/-- What the rounds that settle a function's headers take their locations from
walks as `table_walks` says. -/
structure CodeWalks (F : Fixes) (fn : String) (c : FnCode σ) : Prop where
  table : ∀ t ∈ c.table, IntoWalks F fn t.2
  nexts : ∀ n ∈ c.nexts, ∀ x ∈ n.2, x.1.fn = fn ∧ Walks F x.2
  headers : ∀ x ∈ c.headers, OpenAvoids F x.2

theorem statesWith_clear {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) {hs : List (SPt × HeaderInfo)}
    (all : AllAvoid F hs) : ∀ x ∈ c.statesWith hs, Clear (fun r => ¬ F.Whole r) x.2 := by
  unfold FnCode.statesWith
  dsimp only
  refine states_clear (fn := fn) fun p _ => ?_
  let table := c.table.map fun (q, i) => (q, match i with
    | .header e acts h => Into.header e acts ((hs.lookup q).getD h)
    | i => i)
  show IntoWalks F fn (((table.find? (·.1 == p)).map (·.2)).getD (.step p [])) ∨
    ((table.find? (·.1 == p)).map (·.2)).getD (.step p []) = .step p []
  cases found : table.find? (·.1 == p) with
  | none => exact .inr rfl
  | some t =>
    refine .inl ?_
    have mem := List.mem_of_find?_eq_some found
    unfold table at mem
    obtain ⟨⟨q, i⟩, hy, rfl⟩ := List.mem_map.1 mem
    have walked := W.table _ hy
    cases i with
    | header e acts h =>
      refine ⟨walked.1, ?_⟩
      show Avoids F ((hs.lookup q).getD h)
      cases at_ : hs.lookup q with
      | none => exact walked.2
      | some h' => exact all _ (RootTypes.lookup_mem at_)
    | _ => exact walked

theorem inputs_clear {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) {hs : List (SPt × HeaderInfo)}
    (all : AllAvoid F hs) (H : SPt) :
    ∀ st ∈ c.headerInputs (c.statesWith hs) H, Clear (fun r => ¬ F.Whole r) st := by
  have input : ∀ (x : SPt × List (Act σ)) st, Walks F x.2 →
      ((c.statesWith hs).lookup x.1).map (·.applyAll x.2) = some st → Clear (fun r => ¬ F.Whole r) st := by
    intro x st w h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact clear_acts (statesWith_clear W all _ (RootTypes.lookup_mem hs)) w.forms
  intro st hst
  unfold FnCode.headerInputs at hst
  dsimp only at hst
  rcases List.mem_append.1 hst with h | h
  · split at h
    · next e acts h0 found =>
      exact input (e, acts) st (W.table _ (RootTypes.lookup_mem found)).1.2 (Option.mem_toList.1 h)
    · cases h
  · obtain ⟨x, hx, made⟩ := List.mem_filterMap.1 h
    cases found : c.nexts.lookup H with
    | none => rw [found] at hx; cases hx
    | some l =>
      rw [found] at hx
      exact input x st (W.nexts _ (RootTypes.lookup_mem found) x hx).2 made

theorem round_avoids {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) (gone : List (SPt × String))
    {hs : List (SPt × HeaderInfo)} (all : AllAvoid F hs) : AllAvoid F (c.joinRound gone hs) := by
  intro x hx
  unfold FnCode.joinRound at hx
  dsimp only at hx
  obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.1 hx
  have A := all _ mem
  have saved : ∀ choice l, (hs.findSome? fun (_, h) => h.locOf choice) = some l → ¬ F.Whole l.root := by
    intro choice l found
    obtain ⟨y, hy, found⟩ := List.exists_of_findSome?_eq_some found
    unfold HeaderInfo.locOf at found
    obtain ⟨z, hz, found⟩ := List.exists_of_findSome?_eq_some found
    exact (all y hy).targets z hz l (List.mem_of_find?_eq_some found)
  have each : ∀ y ∈ (((((c.headers.lookup H).map (·.holders)).getD []).filter fun r => !gone.contains (H, r)).filterMap
      fun r =>
        let ls := (c.headerInputs (c.statesWith hs) H).foldl (fun ls st =>
          ((st.rootVer r).toList.flatMap (FnCode.locations hs st)).foldl joinLoc ls) ((h.summaries.lookup r).getD [])
        if ls.isEmpty then none else some (r, ls)), ¬ F.Whole y.1 ∧ ∀ l ∈ y.2, ¬ F.Whole l.root := by
    intro y hy
    obtain ⟨r, hr, made⟩ := List.mem_filterMap.1 hy
    dsimp only at made
    split at made
    · cases made
    · cases made
      constructor
      · have hr := (List.mem_filter.1 hr).1
        cases found : c.headers.lookup H with
        | none => rw [found] at hr; cases hr
        | some o =>
          rw [found] at hr
          exact (W.headers _ (RootTypes.lookup_mem found)).holders r hr
      · refine fold_keeps (P := fun ls : List HeaderLoc => ∀ l ∈ ls, ¬ F.Whole l.root) _ _ ?_ fun ls old st hst => ?_
        · cases found : h.summaries.lookup r with
          | none => exact fun _ h => by cases h
          | some ls => exact A.targets _ (lookup_some_mem found)
        · refine fold_keeps (P := fun ls : List HeaderLoc => ∀ l ∈ ls, ¬ F.Whole l.root) _ _ old fun ls old l hl => ?_
          obtain ⟨v, _, hl⟩ := List.mem_flatMap.1 hl
          have clear := locations_clear (inputs_clear W all H st hst) saved (st.nodes.length + 1) v []
            fun _ h => by cases h
          exact joinLoc_clear (A := fun r => ¬ F.Whole r) (l := l) old (clear.1 l hl)
  exact ⟨A.writes, fun y hy => (each y hy).1, fun y hy => (each y hy).2, A.binder⟩

theorem rounds_avoid {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) (gone : List (SPt × String)) :
    ∀ (n : Nat) (hs hs' : List (SPt × HeaderInfo)), AllAvoid F hs → c.rounds gone n hs = some hs' → AllAvoid F hs'
  | 0, _, _, _, h => by cases h
  | n + 1, hs, hs', all, h => by
    unfold FnCode.rounds at h
    dsimp only at h
    split at h
    · cases h
      exact all
    · exact rounds_avoid W gone n _ hs' (round_avoids W gone all) h

theorem settle_go_avoid {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) (start : List (SPt × HeaderInfo))
    (enough : Nat) (all : AllAvoid F start) : ∀ (n : Nat) (gone : List (SPt × String)) (hs : List (SPt × HeaderInfo)),
      FnCode.settle.go c start enough n gone = some hs → AllAvoid F hs
  | 0, _, _, h => by cases h
  | n + 1, gone, hs, h => by
    unfold FnCode.settle.go at h
    obtain ⟨hs1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      exact rounds_avoid W gone _ _ _ all h1
    · exact settle_go_avoid W start enough all n _ hs h

/-- The headers the rounds settle avoid the bindings whose referent the source
fixes. -/
theorem settle_avoids {fn : String} {c : FnCode σ} (W : CodeWalks F fn c) {s : Nat} {hs : List (SPt × HeaderInfo)}
    (h : c.settle s = some hs) : AllAvoid F hs := by
  have start : AllAvoid F (c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)) := by
    intro x hx
    obtain ⟨⟨H, o⟩, hy, rfl⟩ := List.mem_map.1 hx
    exact header_first (W.headers _ hy) _
  unfold FnCode.settle at h
  dsimp only at h
  split at h
  · cases h
    exact start
  · obtain ⟨hs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have all := settle_go_avoid W _ _ start _ _ _ h1
    intro x hx
    obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split
    · rename_i o found
      exact header_avoids (W.headers (H, o) (RootTypes.lookup_mem found)) _ (all _ hy).holders (all _ hy).targets
    · exact all _ hy

/-- The headers of a function's code are as the source alone gives them. -/
theorem headers_avoid (W : FnWalks F prm sp src f) :
    ∀ x ∈ (buildFn prm sp src f settled).headers, OpenAvoids F x.2 := by
  intro x hx
  cases entry : sp.entry f with
  | none =>
    unfold buildFn at hx
    rw [entry] at hx
    cases hx
  | some sig =>
    have headers : (buildFn prm sp src f settled).headers =
        ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map (·.2.2.2.2) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [headers] at hx
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, _, h⟩ := List.mem_filterMap.1 hp
    unfold fnHeaderPart headerPartOf at h
    dsimp only at h
    split at h
    · rename_i e0 vs0 entering header0 rest found
      cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
      | none => rw [o] at h; cases h
      | some opened =>
        rw [o] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        exact headerOf_avoids W o
    · cases h

/-- A function's settled code is made under headers that avoid these bindings, which
give its table the entries `table_walks` speaks of. -/
theorem settled_walks (W : FnWalks F prm sp src f) (entry : sp.entry f = some sig) (steps : Nat) :
    ∃ settled, AllAvoid F settled ∧
      (settledFn prm sp src steps f).table = (buildFn prm sp src f settled).table ∧
      (settledFn prm sp src steps f).nexts = (buildFn prm sp src f settled).nexts ∧
      (settledFn prm sp src steps f).starts = (buildFn prm sp src f settled).starts := by
  have none' : AllAvoid F [] := fun _ h => by cases h
  have first := table_walks (settled := []) W entry none'
  unfold settledFn
  dsimp only
  split
  · exact ⟨[], none', rfl, rfl, rfl⟩
  · split
    · rename_i hs found
      have code : CodeWalks F f.name (buildFn prm sp src f) := ⟨first.1, first.2.1, headers_avoid W⟩
      exact ⟨hs, settle_avoids code found, rfl, rfl, rfl⟩
    · exact ⟨[], none', rfl, rfl, rfl⟩

/-! ## A table of states over the code of a function -/

theorem Avoids.lighter {h h' : HeaderInfo} (A : Avoids F h) (less : RootTypes.Lighter h' h) : Avoids F h' :=
  ⟨fun w mem => A.writes w (less.writes w mem), fun x mem => A.holders x (less.summaries x mem),
    fun x mem => A.targets x (less.summaries x mem), fun b counted => A.binder b (less.counted.symm.trans counted)⟩

/-- What `Good` says reads no fact. -/
theorem good_apart {st T : State σ} (apart : RootTypes.FactsApart st T) (w : WF st) (g : Good F st) :
    WF T ∧ Good F T := by
  have w' := apart.wf w
  obtain ⟨⟨facts, rfl⟩, _⟩ := apart
  exact ⟨w', g.known, g.clear, g.held, g.passed⟩

/-- What `Good` says holds of every state such a table has at the function's points. -/
theorem table_good (laws : StateLaws σ) (S : F.Sound) {T : SPt → Option (State σ)} {jump : SPos → SPos → Prop}
    (P : RootTypes.StateTable prm sp src f settled derives T jump)
    (inTable : ∀ t ∈ (buildFn prm sp src f settled).table, IntoWalks F f.name t.2) :
    ∀ p st, T p = some st → p.fn = f.name → WF st ∧ Good F st := by
  refine P.induct (fun p st => p.fn = f.name → WF st ∧ Good F st) ?_
  intro p st _ _ _ _ came fn
  have done := fun {s : State σ} (g : WF s ∧ Good F s) (m : RootTypes.Measured s st) =>
    good_measured laws S m g.1 g.2
  rcases came fn with ⟨i, mem, came⟩ | ⟨a, b, _, here, _, _, s, _, g, m⟩
  · have I := inTable _ mem
    cases i with
    | entry sig => exact done (good_entry laws came.1 I) came.2
    | step q acts =>
      obtain ⟨s, u, _, hP, formed, apart, m⟩ := came
      have g := hP I.1
      have g := I.2.done laws S g.1 g.2 formed
      exact done (good_apart apart g.1 g.2) m
    | join j fk ins =>
      obtain ⟨fs, sts, hj, each, m⟩ := came
      refine done (good_join laws S hj fun s hs => ?_) m
      obtain ⟨x, hx, t, _, hP, formed, apart⟩ := each s hs
      have g := hP (I x hx).1
      have g := (I x hx).2.done laws S g.1 g.2 formed
      exact good_apart apart g.1 g.2
    | header q acts hd =>
      obtain ⟨n, s, u, h', _, hP, formed, apart, less, hh, m⟩ := came
      have g := hP I.1.1
      have g := I.1.2.done laws S g.1 g.2 formed
      have g := good_apart apart g.1 g.2
      exact done (good_header laws S _ g.1 g.2 (I.2.lighter less) hh) m
    | continuation q before info after =>
      obtain ⟨s, u, t, _, hP, h1, apart, h2, h3, apart', m⟩ := came
      have g := hP I.1
      have g := I.2.1.done laws S g.1 g.2 h1
      have g := good_apart apart g.1 g.2
      have g := good_call laws S g.1 g.2 h2
      have g := I.2.2.done laws S g.1 g.2 h3
      exact done (good_apart apart' g.1 g.2) m
    | invariant q acts inv site =>
      obtain ⟨s, u, _, hP, formed, apart, m⟩ := came
      have g := hP I.1
      have g := I.2.done laws S g.1 g.2 formed
      have g := good_apart apart g.1 g.2
      exact done (good_invariant laws S _ g.1 g.2 inv site) m
  · exact done (g (of_fn here.1 here.2.1)) m

/-! ## The code of a program -/

/-- The part of a program's code a function has is as `table_walks` says. -/
theorem part_walks (R : Reader) (src : SourceProgram) {f : SourceFn}
    (W : FnWalks F (R.params src) (R.stateParams src) (R.source src) f) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) :
    (∀ t ∈ (partOf R src f).table, IntoWalks F f.name t.2) ∧
    (∀ n ∈ (partOf R src f).nexts, ∀ x ∈ n.2, x.1.fn = f.name ∧ Walks F x.2) ∧
    ∀ s ∈ (partOf R src f).starts, s.1.fn = f.name ∧ Walks F s.2.1 := by
  obtain ⟨settled, all, table, nexts, starts⟩ := settled_walks W entry (stepBound f)
  have h := table_walks W entry all
  rw [← table, ← nexts, ← starts] at h
  exact h

variable {R : Reader} {prog : SourceProgram} {G : SourceFn → Fixes}

/-- What `Good` says holds of the state of each point of an accepted program. -/
theorem good_states (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (S : ∀ f ∈ (R.source prog).fns, (G f).Sound)
    (W : ∀ f ∈ (R.source prog).fns, FnWalks (G f) (R.params prog) (R.stateParams prog) (R.source prog) f) :
    ∀ p st, stateAt (R.symbolic prog) (R.derives prog) p = some st →
      ∀ f ∈ (R.source prog).fns, p.fn = f.name → WF st ∧ Good (G f) st := by
  intro p st h
  refine (RootTypes.code_induction (acceptedCodeFormed R prog accepts reads)
    (fun p st => ∀ f ∈ (R.source prog).fns, p.fn = f.name → WF st ∧ Good (G f) st) (fun p _ st h came f hf fn => ?_)
    p st h).2.2
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨i, mem⟩ := stated_entry reads h
  have I := (part_walks R prog (W f hf) entry).1 _ (in_part reads hf mem fn)
  rw [into_entry (table_nodup R prog reads) mem] at came
  have done := fun {s : State (R.setting prog)} (g : WF s ∧ Good (G f) s) (m : Measured s st) =>
    good_measured laws (S f hf) m g.1 g.2
  cases i with
  | entry sig => exact done (good_entry laws came.1 I) came.2
  | step q acts =>
    obtain ⟨s, _, hP, hf', m⟩ := came
    have g := hP f hf I.1
    exact done (I.2.done laws (S f hf) g.1 g.2 hf') m
  | join j fk ins =>
    obtain ⟨fs, sts, hj, each, m⟩ := came
    refine done (good_join laws (S f hf) hj fun s hs => ?_) m
    obtain ⟨x, hx, t, _, hP, hf', rfl⟩ := each s hs
    have g := hP f hf (I x hx).1
    exact (I x hx).2.done laws (S f hf) g.1 g.2 hf'
  | header q acts hd =>
    obtain ⟨n, s, _, hP, hf', hh, m⟩ := came
    have g := hP f hf I.1.1
    have g := I.1.2.done laws (S f hf) g.1 g.2 hf'
    exact done (good_header laws (S f hf) _ g.1 g.2 I.2 hh) m
  | continuation q before info after =>
    obtain ⟨s, _, hP, h1, h2, h3, m⟩ := came
    have g := hP f hf I.1
    have g := I.2.1.done laws (S f hf) g.1 g.2 h1
    have g := good_call laws (S f hf) g.1 g.2 h2
    exact done (I.2.2.done laws (S f hf) g.1 g.2 h3) m
  | invariant q acts inv site =>
    obtain ⟨s, _, hP, hf', m⟩ := came
    have g := hP f hf I.1
    have g := I.2.done laws (S f hf) g.1 g.2 hf'
    exact done (good_invariant laws (S f hf) _ g.1 g.2 inv site) m

/-- It holds as well in each state on the way through a list of acts. -/
theorem walked_along (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (S : ∀ f ∈ (R.source prog).fns, (G f).Sound)
    (W : ∀ f ∈ (R.source prog).fns, FnWalks (G f) (R.params prog) (R.stateParams prog) (R.source prog) f)
    {f : SourceFn} (hf : f ∈ (R.source prog).fns) : ∀ p st acts pre post,
      (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog) → p.fn = f.name → acts = pre ++ post →
        (WF (st.applyAll pre) ∧ Good (G f) (st.applyAll pre)) ∧ Walks (G f) acts := by
  intro p st acts pre post mem fn eq
  have formed := transfers_formed R prog accepts reads p st acts mem
  have states := good_states accepts reads laws S W
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨inTable, inNexts, inStarts⟩ := part_walks R prog (W g hg) entry
  have same : ∀ {q : SPt}, q.fn = g.name → p = q → g = f := fun here e =>
    same_of_nodup_map reads.functionKeys g hg f hf (here.symm.trans ((congrArg SPt.fn e.symm).trans fn))
  -- The lists that start in the state of their point.
  have plain : ∀ {q : SPt} {as : List (Act (R.setting prog))}, q.fn = g.name → Walks (G g) as →
      (p, some st, acts) = (q, stateAt (R.symbolic prog) (R.derives prog) q, as) →
      (WF (st.applyAll pre) ∧ Good (G f) (st.applyAll pre)) ∧ Walks (G f) acts := by
    intro q as here w e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    obtain ⟨h, ea⟩ := Prod.mk.inj e
    rw [same here ep, ← ea] at w
    have start := states q st h.symm f hf ((congrArg SPt.fn ep.symm).trans fn)
    exact ⟨w.good laws (S f hf) start.1 start.2 formed pre post eq, w⟩
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := inTable t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact plain I.1 I.2 (List.mem_singleton.1 hx)
    | header q as h => exact plain I.1.1 I.1.2 (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain (I y hy).1 (I y hy).2 e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain I.1 I.2.1 e
      -- The second list starts in the continuation, after the argument acts and the call.
      obtain ⟨_, _, _, _, placed, table, _⟩ := RootTypes.part_placed R prog accepts reads laws hg
      rw [table] at ht
      obtain ⟨last, hl⟩ := placed.stated _ ht
      obtain ⟨s, hs, _, hb, hi, _⟩ := placed.came ht hl
      have e : (p, some st, acts) = (q, (stateAt (R.symbolic prog) (R.derives prog) q).map
          (fun t => callContinuation _ (t.applyAll before) info), after) := List.mem_singleton.1 hx
      rw [hs, Option.map_some] at e
      obtain ⟨ep, e⟩ := Prod.mk.inj e
      obtain ⟨es, ea⟩ := Prod.mk.inj e
      have start := states q s hs g hg I.1
      have args := I.2.1.done laws (S g hg) start.1 start.2 hb
      have call := good_call laws (S g hg) args.1 args.2 hi
      rw [Option.some.inj es] at formed ⊢
      rw [ea] at formed eq ⊢
      rw [← same I.1 ep]
      exact ⟨I.2.2.good laws (S g hg) call.1 call.2 formed pre post eq, I.2.2⟩
  · exact plain (inNexts n hn y hy).1 (inNexts n hn y hy).2 e
  · exact plain (inStarts s hs).1 (inStarts s hs).2 e

theorem good_along (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (S : ∀ f ∈ (R.source prog).fns, (G f).Sound)
    (W : ∀ f ∈ (R.source prog).fns, FnWalks (G f) (R.params prog) (R.stateParams prog) (R.source prog) f)
    {f : SourceFn} (hf : f ∈ (R.source prog).fns) : ∀ p st acts pre post,
      (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog) → p.fn = f.name → acts = pre ++ post →
        WF (st.applyAll pre) ∧ Good (G f) (st.applyAll pre) := by
  intro p st acts pre post mem fn eq
  exact (walked_along accepts reads laws S W hf p st acts pre post mem fn eq).1

/-- The acts of each transfer of a function walk as those of its table do. -/
theorem transfer_walks (reads : R.Reads prog)
    (W : ∀ f ∈ (R.source prog).fns, FnWalks (G f) (R.params prog) (R.stateParams prog) (R.source prog) f)
    {f : SourceFn} (hf : f ∈ (R.source prog).fns) {p : SPt} {st : State (R.setting prog)}
    {acts : List (Act (R.setting prog))}
    (mem : (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) (fn : p.fn = f.name) :
    Walks (G f) acts := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨inTable, inNexts, inStarts⟩ := part_walks R prog (W g hg) entry
  have plain : ∀ {q : SPt} {S : Option (State (R.setting prog))} {as : List (Act (R.setting prog))}, q.fn = g.name →
      Walks (G g) as → (p, some st, acts) = (q, S, as) → Walks (G f) acts := by
    intro q S as here w e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    obtain ⟨_, ea⟩ := Prod.mk.inj e
    have same : g = f :=
      same_of_nodup_map reads.functionKeys g hg f hf (here.symm.trans ((congrArg SPt.fn ep.symm).trans fn))
    rw [ea, ← same]
    exact w
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := inTable t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact plain I.1 I.2 (List.mem_singleton.1 hx)
    | header q as h => exact plain I.1.1 I.1.2 (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain (I y hy).1 (I y hy).2 e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain I.1 I.2.1 e
      · exact plain I.1 I.2.2 (List.mem_singleton.1 hx)
  · exact plain (inNexts n hn y hy).1 (inNexts n hn y hy).2 e
  · exact plain (inStarts s hs).1 (inStarts s hs).2 e

end Kernel.DescribeProof.KnownReferents
