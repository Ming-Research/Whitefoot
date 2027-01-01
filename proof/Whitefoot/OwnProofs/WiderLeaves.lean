module

public import Whitefoot.OwnProofs.WiderControl

/-!
# What a row leaves, from a store with more references

The references a row's events capture, the length reads they need and the
values its writes leave are those of the smaller store, where that store gives
them all.
-/

@[expose] public section


namespace Kernel.WiderStore

open RowOperands (startSel)

variable {Ty : Type} [DecidableEq Ty] {F : Root → Prop} {s t e₀ e₁ : Store} {tc : TypeCells Ty} {val : Valuation}
  {act : ActId} {c : Ctx Ty} {p : RPlace Ty} {before before' : Nat → Option Store}

/-! ## Length reads -/

omit [DecidableEq Ty] in
theorem written_sub {a : StepR Ty} (mem : a ∈ (writtenSteps c p).2) : a ∈ p.steps := by
  cases through : holderOf c p with
  | none =>
    rw [written_none through] at mem
    exact mem
  | some r =>
    obtain ⟨rest, rfl, written⟩ := holder_shape through
    rw [written] at mem
    exact List.mem_cons_of_mem _ mem

omit [DecidableEq Ty] in
/-- A prefix that keeps the reference variable a plain place starts at is plain. -/
theorem plain_take (plain : Plain c p) (i : Nat) : Plain c (p.take ((writtenSteps c p).1 + i)) := by
  unfold Plain at plain ⊢
  cases through : holderOf c p with
  | none =>
    rw [written_none through] at plain ⊢
    intro mem
    exact plain (List.mem_of_mem_take (written_sub mem))
  | some r =>
    obtain ⟨rest, rfl, written⟩ := holder_shape through
    rw [written] at plain ⊢
    have ref : c.body.isRef r = true := by
      cases ref : c.body.isRef r with
      | true => rfl
      | false => simp [holderOf, ref] at through
    have shape : (⟨.binding r, .deref :: rest⟩ : RPlace Ty).take (1 + i) = ⟨.binding r, .deref :: rest.take i⟩ := by
      rw [Nat.add_comm]
      rfl
    have steps : writtenSteps c ⟨.binding r, .deref :: rest.take i⟩ = (1, rest.take i) := by
      simp [writtenSteps, holderOf, ref]
    change .deref ∉ (writtenSteps c ((⟨.binding r, .deref :: rest⟩ : RPlace Ty).take (1 + i))).2
    rw [shape, steps]
    exact fun mem => plain (List.mem_of_mem_take mem)

theorem forIn_up {α β : Type} {f g : α → β → Option (ForInStep β)}
    (up : ∀ a b x, f a b = some x → g a b = some x) : ∀ (l : List α) {b r : β},
      forIn l b f = some r → forIn l b g = some r
  | [], _, _, e => e
  | a :: l, b, r, e => by
    rw [List.forIn_cons] at e ⊢
    cases step : f a b with
    | none =>
      rw [step] at e
      cases e
    | some x =>
      rw [step] at e
      rw [up a b x step]
      cases x with
      | done z => exact e
      | yield z => exact forIn_up up l (b := z) e

theorem range_up {β : Type} {f g : Nat → β → Option (ForInStep β)} (up : ∀ a b x, f a b = some x → g a b = some x)
    (n : Nat) {b r : β} (e : forIn [0:n] b f = some r) : forIn [0:n] b g = some r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at e ⊢
  exact forIn_up up _ e

omit [DecidableEq Ty] in
/-- The length reads a place needs are the same where the smaller store gives
them. -/
theorem runLen_up (h : Wider F s t) (plain : Plain c p) {a : AState Ty} {n : Nat} {reads : List (Nat × Place)}
    (e : runLenReads c val s act a n p = some reads) : runLenReads c val t act a n p = some reads := by
  have up : ∀ i sel, resolvePlace c.tc c.body val s act (p.take ((writtenSteps c p).1 + i)) = some sel →
      resolvePlace c.tc c.body val t act (p.take ((writtenSteps c p).1 + i)) = some sel :=
    fun i _ => resolvePlace_up h (plain_take plain i)
  unfold runLenReads at e ⊢
  generalize writtenSteps c p = pair at e up ⊢
  obtain ⟨d, written⟩ := pair
  dsimp only at e up ⊢
  obtain ⟨all, run, e⟩ := Option.bind_eq_some_iff.mp e
  refine Option.bind_eq_some_iff.mpr ⟨all, range_up (fun i acc x => ?_) _ run, e⟩
  cases step : written[i]? with
  | none => exact id
  | some b =>
    cases b with
    | segment ty k =>
      cases last : i + 1 == written.length with
      | false => exact id
      | true =>
        intro made
        cases res : resolvePlace c.tc c.body val s act (p.take (d + i)) with
        | none =>
          simp [res] at made
        | some sel =>
          cases sel with
          | elems b es => simp [res] at made
          | one q =>
            simp only [res] at made
            simp only [up i _ res]
            exact made
    | segAll ty =>
      cases last : i + 1 == written.length with
      | false => exact id
      | true =>
        intro made
        cases res : resolvePlace c.tc c.body val s act (p.take (d + i)) with
        | none =>
          simp [res] at made
        | some sel =>
          cases sel with
          | elems b es => simp [res] at made
          | one q =>
            simp only [res] at made
            simp only [up i _ res]
            exact made
    | page ty k =>
      intro made
      cases res : resolvePlace c.tc c.body val s act (p.take (d + i)) with
      | none =>
        simp [res] at made
      | some sel =>
        cases sel with
        | elems b es => simp [res] at made
        | one q =>
          simp only [res] at made
          simp only [up i _ res]
          exact made
    | _ => exact id

/-- The length reads of a list of arguments, each from the access it starts at. -/
def argReads (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId) (accs : List Access) (a : AState Ty) :
    Nat → List (Arg Ty) → Bool
  | _, [] => true
  | n, .own (.lit _) :: as => argReads c val store act accs a n as
  | n, .own (.use p _) :: as => (runLenReads c val store act a n p).any (runReadsMatch accs) &&
      argReads c val store act accs a (n + (resolveAccesses (keyWidths val) c a p).length + 1) as
  | n, .ref p :: as => (runLenReads c val store act a n p).any (runReadsMatch accs) &&
      argReads c val store act accs a (n + (resolveAccesses (keyWidths val) c a p).length + 0) as

omit [DecidableEq Ty] in
theorem argReads_eq {accs : List Access} {a : AState Ty} : ∀ (as : List (Arg Ty)) (n : Nat),
    argRunReadsMatch c val s act accs a n as = argReads c val s act accs a n as
  | [], _ => rfl
  | arg :: as, n => by
    have rest := argReads_eq (accs := accs) (a := a) as
    cases arg with
    | own l =>
      cases l with
      | lit v =>
        rw [argReads, ← rest]
        unfold argRunReadsMatch
        simp only [List.forIn_cons]
        rfl
      | use p m =>
        rw [argReads, ← rest]
        unfold argRunReadsMatch
        cases test : (runLenReads c val s act a n p).any (runReadsMatch accs) <;>
          simp only [List.forIn_cons, test] <;> rfl
    | ref p =>
      rw [argReads, ← rest]
      unfold argRunReadsMatch
      cases test : (runLenReads c val s act a n p).any (runReadsMatch accs) <;>
        simp only [List.forIn_cons, test] <;> rfl

omit [DecidableEq Ty] in
theorem argReads_up (h : Wider F s t) {accs : List Access} {a : AState Ty} : ∀ (as : List (Arg Ty)) (n : Nat),
    (∀ x ∈ as, PlainArg c x) → argReads c val s act accs a n as = true → argReads c val t act accs a n as = true
  | [], _, _, _ => rfl
  | .own (.lit _) :: as, n, plain, ok => argReads_up h as n (fun x mem => plain x (List.mem_cons_of_mem _ mem)) ok
  | .own (.use p m) :: as, n, plain, ok => by
    unfold argReads at ok ⊢
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨reads, found, here⟩ := any_witness one
    rw [runLen_up h (plain _ List.mem_cons_self) found]
    exact Bool.and_eq_true_iff.mpr ⟨here, argReads_up h as _ (fun x mem => plain x (List.mem_cons_of_mem _ mem)) rest⟩
  | .ref p :: as, n, plain, ok => by
    unfold argReads at ok ⊢
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨reads, found, here⟩ := any_witness one
    rw [runLen_up h (plain _ List.mem_cons_self) found]
    exact Bool.and_eq_true_iff.mpr ⟨here, argReads_up h as _ (fun x mem => plain x (List.mem_cons_of_mem _ mem)) rest⟩

omit [DecidableEq Ty] in
theorem argRun_up (h : Wider F s t) {accs : List Access} {a : AState Ty} {n : Nat} {as : List (Arg Ty)}
    (plain : ∀ x ∈ as, PlainArg c x) (ok : argRunReadsMatch c val s act accs a n as = true) :
    argRunReadsMatch c val t act accs a n as = true := by
  rw [argReads_eq] at ok ⊢
  exact argReads_up h as n plain ok

theorem callRun_up (h : Wider F s t) {accs : List Access} : ∀ (es : List (Ev Ty)) (a : AState Ty) (k n : Nat),
    (∀ e ∈ es, PlainEv c e) → callRunReadsMatch c val s act accs a k n es = true →
      callRunReadsMatch c val t act accs a k n es = true
  | [], _, _, _, _, _ => by
    unfold callRunReadsMatch
    rfl
  | e :: es, a, k, n, plain, ok => by
    unfold callRunReadsMatch at ok ⊢
    dsimp only at ok ⊢
    rw [Bool.and_eq_true] at ok ⊢
    refine ⟨?_, ?_⟩
    · have here := ok.1
      have each := plain e List.mem_cons_self
      cases e with
      | call f as ws ds tail => exact argRun_up h each here
      | update p f as ws =>
        refine argRun_up h (fun x mem => ?_) here
        rcases List.mem_cons.mp mem with rfl | mem
        · exact each.1
        · exact each.2 x mem
      | _ => rfl
    · rcases Bool.or_eq_true_iff.mp ok.2 with empty | rest
      · exact Bool.or_eq_true_iff.mpr (.inl empty)
      · exact Bool.or_eq_true_iff.mpr
          (.inr (callRun_up h es _ _ _ (fun e mem => plain e (List.mem_cons_of_mem _ mem)) rest))

/-! ## Captures -/

/-- Two captures of one binding, from a store and one with more references. -/
structure Alike (F : Root → Prop) (b b' : RefCapture Ty) : Prop where
  name : b'.name = b.name
  targets : b'.targets = b.targets
  selectors : b'.selectors = b.selectors
  formed : ∃ now now' sel reads, b.formed = some (now, sel, reads) ∧ b'.formed = some (now', sel, reads) ∧
    Wider F now now'

/-- Lists that pair captures of the same bindings. -/
def Both (F : Root → Prop) (bs bs' : List (RefCapture Ty)) : Prop :=
  ∃ pairs : List (RefCapture Ty × RefCapture Ty), bs = pairs.map Prod.fst ∧ bs' = pairs.map Prod.snd ∧
    ∀ x ∈ pairs, Alike F x.1 x.2

structure StateAlike (F : Root → Prop) (u v : CaptureState Ty) : Prop where
  input : v.input = u.input
  index : v.index = u.index
  accesses : v.accesses = u.accesses
  rev : Both F u.rev v.rev

omit [DecidableEq Ty] in
theorem Both.refs {bs bs' : List (RefCapture Ty)} (both : Both F bs bs') :
    bs'.map (fun b => (b.name, b.formed.map fun (_, sel, _) => sel)) =
      bs.map (fun b => (b.name, b.formed.map fun (_, sel, _) => sel)) := by
  obtain ⟨pairs, rfl, rfl, each⟩ := both
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x mem => ?_
  obtain ⟨now, now', sel, reads, one, two, _⟩ := (each x mem).formed
  simp only [Function.comp, (each x mem).name, one, two, Option.map_some]

omit [DecidableEq Ty] in
theorem Both.keys {bs bs' : List (RefCapture Ty)} (both : Both F bs bs') (r : String) :
    (bs'.find? (·.name == r)).map (·.selectors) = (bs.find? (·.name == r)).map (·.selectors) := by
  obtain ⟨pairs, rfl, rfl, each⟩ := both
  induction pairs with
  | nil => rfl
  | cons x pairs ih =>
    have head := each x List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.find?_cons, List.find?_cons, head.name]
    cases x.1.name == r with
    | true => exact congrArg some head.selectors
    | false => exact ih fun y mem => each y (List.mem_cons_of_mem _ mem)

omit [DecidableEq Ty] in
theorem StateAlike.refs {u v : CaptureState Ty} (same : StateAlike F u v) : v.refs = u.refs := same.rev.refs

omit [DecidableEq Ty] in
/-- A name the captures resolve has key sets there. -/
theorem refs_named (u : CaptureState Ty) (r : String) (sel : Option Sel) (found : u.refs.lookup r = some sel) :
    ((u.rev.find? (·.name == r)).map (·.selectors)).isSome = true := by
  unfold CaptureState.refs at found
  generalize u.rev = bs at found ⊢
  induction bs with
  | nil => cases found
  | cons b bs ih =>
    rw [List.map_cons, List.lookup_cons] at found
    rw [List.find?_cons]
    cases same : r == b.name with
    | true =>
      have flip : (b.name == r) = true := by
        rw [beq_iff_eq] at same ⊢
        exact same.symm
      rw [flip]
      rfl
    | false =>
      have flip : (b.name == r) = false := by
        rw [beq_eq_false_iff_ne] at same ⊢
        exact fun e => same e.symm
      rw [same] at found
      rw [flip]
      exact ih found

omit [DecidableEq Ty] in
theorem reads_up {u v : CaptureState Ty} (same : StateAlike F u v) {now now' : Store} (h : Wider F now now')
    {e : Ev Ty} (plain : Plain c p) (keys : ∀ r m ks i, e = .formEntries r m ks i → Plain c ks)
    {reads : List (Nat × Place)} (ok : formationReads c val act u now e p = some reads) :
    formationReads c val act v now' e p = some reads := by
  unfold formationReads at ok ⊢
  rw [same.input, same.accesses, same.refs]
  obtain ⟨first, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  refine Option.bind_eq_some_iff.mpr ⟨first, runLen_up h plain run, ?_⟩
  cases e with
  | formEntries r m ks i =>
    have keyed := keys r m ks i rfl
    obtain ⟨z, resolved, ok⟩ := Option.bind_eq_some_iff.mp ok
    refine Option.bind_eq_some_iff.mpr ⟨z, resolveFormation_up h keyed resolved, ?_⟩
    cases z with
    | elems b es => cases ok
    | one q =>
      obtain ⟨w, held, ok⟩ := Option.bind_eq_some_iff.mp ok
      refine Option.bind_eq_some_iff.mpr ⟨w, h.get held, ?_⟩
      cases w with
      | owned w =>
        obtain ⟨set, made, ok⟩ := Option.bind_eq_some_iff.mp ok
        refine Option.bind_eq_some_iff.mpr ⟨set, made, ?_⟩
        obtain ⟨checked, test, ok⟩ := Option.bind_eq_some_iff.mp ok
        refine Option.bind_eq_some_iff.mpr ⟨checked, test, ?_⟩
        obtain ⟨extra, run', ok⟩ := Option.bind_eq_some_iff.mp ok
        exact Option.bind_eq_some_iff.mpr ⟨extra, runLen_up h keyed run', ok⟩
      | _ => cases ok
  | _ => exact ok

omit [DecidableEq Ty] in
theorem capture_up {u v : CaptureState Ty} (same : StateAlike F u v) {now now' : Store} (h : Wider F now now')
    {e : Ev Ty} (plain : PlainEv c e) {x : String} (bound : x ∈ e.boundRefs)
    {got : Store × Sel × List (Nat × Place)} (ok : captureSelection c val act u (some now) e x = some got) :
    ∃ sel reads, got = (now, sel, reads) ∧ captureSelection c val act v (some now') e x = some (now', sel, reads) ∧
      captureSelectors c val act v (some now') e x = captureSelectors c val act u (some now) e x := by
  have written : ∀ q, e.formedPlace c x = some q → Plain c q := by
    intro q at_
    cases e with
    | formEntries r m ks i =>
      simp only [Ev.formedPlace] at at_
      split at at_
      · cases at_
        exact plain.1
      · cases at_
    | call | update => cases bound
    | _ => exact plain x q at_
  have keys : ∀ r m ks i, e = .formEntries r m ks i → Plain c ks := by
    intro r m ks i eq
    subst eq
    exact plain.2
  unfold captureSelection at ok
  obtain ⟨now₀, eq, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  obtain ⟨q, at_, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sel, resolved, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨reads, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have here := written q at_
  refine ⟨sel, reads, rfl, ?_, ?_⟩
  · unfold captureSelection
    refine Option.bind_eq_some_iff.mpr ⟨now', rfl, Option.bind_eq_some_iff.mpr ⟨q, at_,
      Option.bind_eq_some_iff.mpr ⟨sel, ?_, Option.bind_eq_some_iff.mpr ⟨reads, reads_up same h here keys run, rfl⟩⟩⟩⟩
    rw [same.refs]
    exact resolveFormation_up h here resolved
  · have prior : (fun r => (v.rev.find? (·.name == r)).map (·.selectors)) =
        fun r => (u.rev.find? (·.name == r)).map (·.selectors) := funext same.rev.keys
    have inherited : ∀ {y : RPlace Ty} {z : Sel}, Plain c y → resolveFormation c val now act u.refs y = some z →
        pathSelectors now' act (fun r => (u.rev.find? (·.name == r)).map (·.selectors)) y =
          pathSelectors now act (fun r => (u.rev.find? (·.name == r)).map (·.selectors)) y := by
      intro y z plain' found
      obtain ⟨i, start⟩ := start_of found
      exact paths_eq h plain' (refs_named u) start
    unfold captureSelectors
    simp only [at_, prior, inherited here resolved]
    cases e with
    | formEntries r m ks i =>
      dsimp only
      have keyed := keys r m ks i rfl
      unfold formationReads at run
      obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨z, found, _⟩ := Option.bind_eq_some_iff.mp run
      rw [same.refs, found, resolveFormation_up h keyed found, inherited keyed found]
    | _ => rfl

/-- The stores before a row's accesses give the same captures of an event whose
captures the smaller stores all give. -/
theorem event_alike (stores : Befores F before before') {u v : CaptureState Ty} (same : StateAlike F u v)
    {e : Ev Ty} (plain : PlainEv c e)
    (all : ∀ b ∈ (captureEvent c val act before u e).rev, b.formed.isSome = true) :
    StateAlike F (captureEvent c val act before u e) (captureEvent c val act before' v e) := by
  obtain ⟨old, left, right, each⟩ := same.rev
  have snap : ∀ x ∈ e.boundRefs, (if e.boundRefs.isEmpty then none else before u.accesses) = before u.accesses ∧
      (if e.boundRefs.isEmpty then none else before' v.accesses) = before' v.accesses := by
    intro x mem
    cases list : e.boundRefs with
    | nil =>
      rw [list] at mem
      cases mem
    | cons y ys => exact ⟨rfl, rfl⟩
  let made := fun (w : CaptureState Ty) (stores : Nat → Option Store) (x : String) =>
    (⟨x, (((evStep c w.input e).1.holders.find? (·.name == x)).map (·.targets)).getD [],
      captureSelection c val act w (if e.boundRefs.isEmpty then none else stores w.accesses) e x,
      captureSelectors c val act w (if e.boundRefs.isEmpty then none else stores w.accesses) e x⟩ : RefCapture Ty)
  have alike : ∀ x ∈ e.boundRefs, Alike F (made u before x) (made v before' x) := by
    intro x mem
    have some_ : (made u before x).formed.isSome = true :=
      all _ (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨x, mem, rfl⟩)))
    obtain ⟨one, two⟩ := snap x mem
    change (captureSelection c val act u (if e.boundRefs.isEmpty then none else before u.accesses) e x).isSome =
      true at some_
    rw [one] at some_
    obtain ⟨got, found⟩ := Option.isSome_iff_exists.mp some_
    have there := found
    unfold captureSelection at there
    obtain ⟨now, at_, _⟩ := Option.bind_eq_some_iff.mp there
    obtain ⟨now', at', wider⟩ := stores _ now at_
    rw [at_] at found
    obtain ⟨sel, reads, rfl, up, keys⟩ := capture_up same wider plain mem found
    refine ⟨rfl, ?_, ?_, now, now', sel, reads, ?_, ?_, wider⟩
    · change (((evStep c v.input e).1.holders.find? (·.name == x)).map (·.targets)).getD [] = _
      rw [same.input]
    · change captureSelectors c val act v (if e.boundRefs.isEmpty then none else before' v.accesses) e x =
        captureSelectors c val act u (if e.boundRefs.isEmpty then none else before u.accesses) e x
      rw [one, two, same.accesses, at_, at']
      exact keys
    · change captureSelection c val act u (if e.boundRefs.isEmpty then none else before u.accesses) e x = _
      rw [one, at_]
      exact found
    · change captureSelection c val act v (if e.boundRefs.isEmpty then none else before' v.accesses) e x = _
      rw [two, same.accesses, at']
      exact up
  refine ⟨?_, ?_, ?_, (e.boundRefs.map fun x => (made u before x, made v before' x)).reverse ++ old, ?_, ?_, ?_⟩
  · change (evStep c v.input e).1 = (evStep c u.input e).1
    rw [same.input]
  · change v.index + 1 = u.index + 1
    rw [same.index]
  · change v.accesses + (evAccesses (keyWidths val) c v.input v.index e).length =
      u.accesses + (evAccesses (keyWidths val) c u.input u.index e).length
    rw [same.input, same.index, same.accesses]
  · change (e.boundRefs.map (made u before)).reverse ++ u.rev = _
    rw [left, List.map_append, List.map_reverse, List.map_map]
    rfl
  · change (e.boundRefs.map (made v before')).reverse ++ v.rev = _
    rw [right, List.map_append, List.map_reverse, List.map_map]
    rfl
  · intro x mem
    rcases List.mem_append.mp mem with new | kept
    · obtain ⟨y, bound, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp new)
      exact alike y bound
    · exact each x kept

theorem rev_mem (stores : Nat → Option Store) : ∀ (es : List (Ev Ty)) (u : CaptureState Ty) {b : RefCapture Ty},
    b ∈ u.rev → b ∈ (es.foldl (captureEvent c val act stores) u).rev
  | [], _, _, mem => mem
  | e :: es, u, _, mem => rev_mem stores es (captureEvent c val act stores u e) (List.mem_append_right _ mem)

theorem captures_alike (stores : Befores F before before') : ∀ (es : List (Ev Ty)) {u v : CaptureState Ty},
    StateAlike F u v → (∀ e ∈ es, PlainEv c e) →
      (∀ b ∈ (es.foldl (captureEvent c val act before) u).rev, b.formed.isSome = true) →
        StateAlike F (es.foldl (captureEvent c val act before) u) (es.foldl (captureEvent c val act before') v)
  | [], _, _, same, _, _ => same
  | e :: es, _, _, same, plain, all =>
    captures_alike stores es
      (event_alike stores same (plain e List.mem_cons_self) fun _ mem => all _ (rev_mem before es _ mem))
      (fun e mem => plain e (List.mem_cons_of_mem _ mem)) all

theorem through_alike (stores : Befores F before before') {a : AState Ty} {es : List (Ev Ty)}
    (plain : ∀ e ∈ es, PlainEv c e) (all : ∀ b ∈ nodeCaptures c val act before a es, b.formed.isSome = true) :
    StateAlike F (capturesThrough c val act before a es) (capturesThrough c val act before' a es) :=
  captures_alike stores es ⟨rfl, rfl, rfl, [], rfl, rfl, fun _ mem => nomatch mem⟩ plain
    fun b mem => all b (List.mem_reverse.mpr mem)

omit [DecidableEq Ty] in
theorem Both.reverse {bs bs' : List (RefCapture Ty)} (both : Both F bs bs') : Both F bs.reverse bs'.reverse := by
  obtain ⟨pairs, rfl, rfl, each⟩ := both
  exact ⟨pairs.reverse, List.map_reverse.symm, List.map_reverse.symm, fun x mem => each x (List.mem_reverse.mp mem)⟩

theorem node_alike (stores : Befores F before before') {a : AState Ty} {es : List (Ev Ty)}
    (plain : ∀ e ∈ es, PlainEv c e) (all : ∀ b ∈ nodeCaptures c val act before a es, b.formed.isSome = true) :
    Both F (nodeCaptures c val act before a es) (nodeCaptures c val act before' a es) :=
  (through_alike stores plain all).rev.reverse

/-! ## Records of the captures -/

theorem record_up (e : Wider F e₀ e₁) {b b' : RefCapture Ty} (same : Alike F b b') {ts : List Place}
    {support : RefSupport} (apart : (∀ q ∈ ts, ¬ F q.root) ∧ ∀ r : RunBase, support.base = some r → ¬ F r.root)
    (ok : b.matchesRecord tc val e₀ act ts support = true) : b'.matchesRecord tc val e₁ act ts support = true := by
  obtain ⟨now, now', sel, reads, one, two, wider⟩ := same.formed
  unfold RefCapture.matchesRecord at ok ⊢
  rw [one] at ok
  rw [two]
  dsimp only at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨some_, keys⟩, selected⟩ := ok
  refine ⟨⟨?_, by rw [same.selectors]; exact keys⟩, selected⟩
  rw [same.targets]
  have some' : ts ≠ [] ∨ support.base ≠ none := by
    cases sel with
    | one q =>
      have eq := (Bool.and_eq_true_iff.mp selected).1
      rw [beq_iff_eq.mp eq]
      exact .inl (by simp)
    | elems q es =>
      have eq := (Bool.and_eq_true_iff.mp selected).2
      rw [beq_iff_eq.mp eq]
      exact .inr (by simp)
  refine any_up (fun l _ => ?_) some_
  have w := e.formed wider (act := act) l.known.root
  exact w.locHolds some' (fun q mem => w.sure (apart.1 q mem)) fun r eq => w.sure (apart.2 r eq)

theorem records_up (e : Wider F e₀ e₁) {begun : Root → List Place → RefSupport → Bool} :
    ∀ (rows : List RowEvent) (pairs : List (RefCapture Ty × RefCapture Ty)), (∀ x ∈ pairs, Alike F x.1 x.2) →
      BindsApart F rows → matchRefRecords tc val e₀ act begun (pairs.map Prod.fst) rows = true →
        matchRefRecords tc val e₁ act begun (pairs.map Prod.snd) rows = true
  | [], pairs, _, _, ok => by
    cases pairs with
    | nil => exact ok
    | cons x pairs => simp [matchRefRecords] at ok
  | .access a v :: rows, pairs, each, binds, ok => by
    unfold matchRefRecords at ok ⊢
    exact records_up e rows pairs each (fun r ts base mem => binds r ts base (List.mem_cons_of_mem _ mem)) ok
  | .refBind r ts base :: rows, [], each, binds, ok => by
    unfold matchRefRecords at ok ⊢
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨one,
      records_up e rows [] each (fun r ts base mem => binds r ts base (List.mem_cons_of_mem _ mem)) rest⟩
  | .refBind r ts base :: rows, x :: pairs, each, binds, ok => by
    have later : BindsApart F rows := fun r ts base mem => binds r ts base (List.mem_cons_of_mem _ mem)
    have head := each x List.mem_cons_self
    rw [List.map_cons] at ok ⊢
    unfold matchRefRecords at ok ⊢
    rw [head.name]
    split at ok
    · rename_i own
      rw [ite_eq_left own]
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨record_up e head (binds r ts base List.mem_cons_self) one,
        records_up e rows pairs (fun y mem => each y (List.mem_cons_of_mem _ mem)) later rest⟩
    · rename_i other
      rw [ite_eq_right other]
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨one, records_up e rows (x :: pairs) each later rest⟩

omit [DecidableEq Ty] in
theorem records_begun {begun : Root → List Place → RefSupport → Bool} : ∀ (rows : List RowEvent),
    matchRefRecords tc val e₀ act begun [] rows = true → ∀ r ts base, .refBind r ts base ∈ rows →
      begun r ts base = true
  | [], _, _, _, _, mem => nomatch mem
  | .access a v :: rows, ok, r, ts, base, mem => by
    unfold matchRefRecords at ok
    refine records_begun rows ok r ts base ?_
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    · exact mem
  | .refBind r' ts' base' :: rows, ok, r, ts, base, mem => by
    unfold matchRefRecords at ok
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact one
    · exact records_begun rows rest r ts base mem

theorem recorded_up (h : Wider F s t) {es : List (Ev Ty)} {rows : List RowEvent} {a : AState Ty}
    (begun : matchRefRecords tc val e₀ act (atomicBindMatches act es) (nodeCaptures c val act before a es) rows = true)
    (ok : atomicBindingRecorded act es s rows = true) : atomicBindingRecorded act es t rows = true := by
  unfold atomicBindingRecorded at ok ⊢
  split at ok
  · rename_i x p g
    rw [Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, all_up (fun row mem one => ?_) ok.2⟩
    cases row with
    | access a v => rfl
    | refBind r ts base =>
      have bound := records_begun rows begun r ts base mem
      unfold atomicBindMatches at bound
      have state := (Bool.and_eq_true_iff.mp bound).2
      cases ts with
      | nil => cases state
      | cons q ts => exact beq_iff_eq.mpr (h.held _ _ (beq_iff_eq.mp one))
  · exact ok

theorem refBinds_up (e : Wider F e₀ e₁) (h : Wider F s t) {es : List (Ev Ty)} {rows : List RowEvent} {a : AState Ty}
    (plain : ∀ e ∈ es, PlainEv c e) (binds : BindsApart F rows)
    (both : Both F (nodeCaptures c val act before a es) (nodeCaptures c val act before' a es))
    (ok : refBindsMatch c val e₀ s act a es rows (nodeCaptures c val act before a es) = true) :
    refBindsMatch c val e₁ t act a es rows (nodeCaptures c val act before' a es) = true := by
  unfold refBindsMatch at ok ⊢
  dsimp only at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨recorded, reads⟩, calls⟩, records⟩ := ok
  refine ⟨⟨⟨recorded_up h records recorded, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨pairs, left, right, each⟩ := both
    rw [left] at reads
    rw [right]
    refine List.all_eq_true.mpr fun b mem => ?_
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨now, now', sel, rs, one, two, _⟩ := (each x inside).formed
    have here := List.all_eq_true.mp reads x.1 (List.mem_map.mpr ⟨x, inside, rfl⟩)
    rw [one] at here
    rw [two]
    exact here
  · rcases Bool.or_eq_true_iff.mp calls with none_ | calls
    · exact Bool.or_eq_true_iff.mpr (.inl none_)
    · exact Bool.or_eq_true_iff.mpr (.inr (callRun_up h es a 0 0 plain calls))
  · obtain ⟨pairs, left, right, each⟩ := both
    rw [left] at records
    rw [right]
    exact records_up e rows pairs each binds records

theorem boundRefs_up (e : Wider F e₀ e₁) (h : Wider F s t) : ∀ (pairs : List (RefCapture Ty × RefCapture Ty)),
    (∀ x ∈ pairs, Alike F x.1 x.2) → boundRefsHeld tc val e₀ act s (pairs.map Prod.fst) = true →
      boundRefsHeld tc val e₁ act t (pairs.map Prod.snd) = true
  | [], _, _ => rfl
  | x :: pairs, each, ok => by
    have head := each x List.mem_cons_self
    obtain ⟨now, now', sel, reads, one, two, wider⟩ := head.formed
    rw [List.map_cons] at ok ⊢
    unfold boundRefsHeld at ok ⊢
    rw [one] at ok
    rw [two, head.name]
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨?_, boundRefs_up e h pairs (fun y mem => each y (List.mem_cons_of_mem _ mem)) rest⟩
    dsimp only at here ⊢
    rcases Bool.or_eq_true_iff.mp here with again | held
    · refine Bool.or_eq_true_iff.mpr (.inl ?_)
      obtain ⟨b, mem, same⟩ := List.any_eq_true.mp again
      obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      refine List.any_eq_true.mpr ⟨y.2, List.mem_map.mpr ⟨y, inside, rfl⟩, ?_⟩
      rw [(each y (List.mem_cons_of_mem _ inside)).name]
      exact same
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      cases root : s.root? (.binding act x.1.name) with
      | none =>
        rw [root] at held
        cases held
      | some v =>
        rw [root] at held
        rw [h.held _ v root]
        dsimp only at held ⊢
        simp only [Bool.and_eq_true] at held ⊢
        obtain ⟨selects, keys, some_⟩ := held
        refine ⟨selects, by rw [head.selectors]; exact keys, ?_⟩
        rw [head.targets]
        have inside := h.apart _ v root
        have w := fun l : Loc Ty => e.formed wider (act := act) l.known.root
        cases v with
        | owned v => cases some_
        | ref q ks =>
          refine any_up (fun l _ => (w l).locHolds (.inl (by simp)) (fun y mem => (w l).sure ?_)
            fun _ eq => nomatch eq) some_
          rw [List.mem_singleton.mp mem]
          exact inside.1
        | range b es ks =>
          refine any_up (fun l _ => (w l).locHolds (.inr (by simp [Held.base]))
            (fun y mem => (w l).sure (inside.1.2 y mem)) fun r eq => (w l).sure ?_) some_
          cases eq
          exact inside.1.1

theorem heldSelectors_up (e : Wider F e₀ e₁) (h : Wider F s t) {d : Holder Ty} {ks : List Place}
    (ok : heldSelectorsCovered tc val e₀ s act d ks = true) : heldSelectorsCovered tc val e₁ t act d ks = true := by
  unfold heldSelectorsCovered at ok ⊢
  refine all_up (fun q _ one => ?_) ok
  rcases Bool.or_eq_true_iff.mp one with own | dep
  · exact Bool.or_eq_true_iff.mpr (.inl (any_up (fun l _ => inherited_up e) own))
  · refine Bool.or_eq_true_iff.mpr (.inr (any_up (fun d _ here => ?_) dep))
    rcases Bool.or_eq_true_iff.mp here with own | at_
    · exact Bool.or_eq_true_iff.mpr (.inl (inherited_up e own))
    · exact Bool.or_eq_true_iff.mpr (.inr ((e.formed h _).argLocHolds (.inl (by simp)) at_))

theorem boundSelectors_up (e : Wider F e₀ e₁) (h : Wider F s t) {out : AState Ty} :
    ∀ (pairs : List (RefCapture Ty × RefCapture Ty)), (∀ x ∈ pairs, Alike F x.1 x.2) →
      boundRefsHeld tc val e₀ act s (pairs.map Prod.fst) = true →
        boundSelectorsCovered tc val e₀ s act out (pairs.map Prod.fst) = true →
          boundSelectorsCovered tc val e₁ t act out (pairs.map Prod.snd) = true
  | [], _, _, _ => rfl
  | x :: pairs, each, held, ok => by
    have head := each x List.mem_cons_self
    obtain ⟨now, now', sel, reads, one, two, wider⟩ := head.formed
    rw [List.map_cons] at held ok ⊢
    unfold boundRefsHeld at held
    unfold boundSelectorsCovered at ok ⊢
    rw [one] at held ok
    rw [two, head.name]
    obtain ⟨has, held⟩ := Bool.and_eq_true_iff.mp held
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr
      ⟨?_, boundSelectors_up e h pairs (fun y mem => each y (List.mem_cons_of_mem _ mem)) held rest⟩
    have again : (pairs.map Prod.fst).any (·.name == x.1.name) = true →
        (pairs.map Prod.snd).any (·.name == x.1.name) = true := by
      intro again
      obtain ⟨b, mem, same⟩ := List.any_eq_true.mp again
      obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      refine List.any_eq_true.mpr ⟨y.2, List.mem_map.mpr ⟨y, inside, rfl⟩, ?_⟩
      rw [(each y (List.mem_cons_of_mem _ inside)).name]
      exact same
    dsimp only at has here ⊢
    rcases Bool.or_eq_true_iff.mp has with twice | has
    · exact Bool.or_eq_true_iff.mpr (.inl (again twice))
    · rcases Bool.or_eq_true_iff.mp here with twice | here
      · exact Bool.or_eq_true_iff.mpr (.inl (again twice))
      · refine Bool.or_eq_true_iff.mpr (.inr ?_)
        cases root : s.root? (.binding act x.1.name) with
        | none =>
          rw [root] at has
          cases has
        | some v =>
          rw [root] at here
          rw [h.held _ v root]
          cases known : out.holders.find? (·.name == x.1.name) with
          | none => rfl
          | some d =>
            rw [known] at here
            exact heldSelectors_up e wider here

/-! ## Values -/

/-- What the one gives the other gives. -/
def Up {α : Type} (o o' : Option α) : Prop := ∀ x, o = some x → o' = some x

theorem Up.same {α : Type} (o : Option α) : Up o o := fun _ => id

/-- Lists related entry by entry. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a b as bs} : R a b → Pairs R as bs → Pairs R (a :: as) (b :: bs)

theorem Pairs.append {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} {as' : List α} {bs' : List β}
    (one : Pairs R as bs) (two : Pairs R as' bs') : Pairs R (as ++ as') (bs ++ bs') := by
  induction one with
  | nil => exact two
  | cons here _ ih => exact .cons here ih

theorem Pairs.maps {α β γ : Type} {R : α → β → Prop} {f : γ → α} {g : γ → β} (each : ∀ x, R (f x) (g x)) :
    ∀ l : List γ, Pairs R (l.map f) (l.map g)
  | [] => .nil
  | x :: l => .cons (each x) (.maps each l)

theorem found_up (stores : Befores F before before') (accs : List Access) (n : Nat) :
    Up (foundAt before accs n) (foundAt before' accs n) := by
  intro x e
  unfold foundAt at e ⊢
  obtain ⟨a, at_, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨u, here, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨v, there, wider⟩ := stores n u here
  exact Option.bind_eq_some_iff.mpr ⟨a, at_, Option.bind_eq_some_iff.mpr ⟨v, there, wider.get e⟩⟩

theorem left_up (stores : Befores F before before') (accs : List Access) (n : Nat) :
    Up (leftAt before accs n) (leftAt before' accs n) := by
  intro x e
  unfold leftAt at e ⊢
  obtain ⟨a, at_, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨u, here, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨v, there, wider⟩ := stores (n + 1) u here
  exact Option.bind_eq_some_iff.mpr ⟨a, at_, Option.bind_eq_some_iff.mpr ⟨v, there, wider.get e⟩⟩

theorem given_up (b : Bool) {o o' : Option Held} (up : Up o o') : Up (givenBy b o) (givenBy b o') := by
  cases b with
  | false => exact up
  | true =>
    intro x e
    obtain ⟨v, here, e⟩ := Option.bind_eq_some_iff.mp e
    exact Option.bind_eq_some_iff.mpr ⟨v, up v here, e⟩

section
variable {kw : ReadWidths} {a : AState Ty} {accs : List Access}

omit [DecidableEq Ty] in
theorem leaf_up (stores : Befores F before before') (n : Nat) (l : Leaf Ty) :
    Up (leafValue kw c a before accs n l) (leafValue kw c a before' accs n l) := by
  cases l with
  | lit v => exact Up.same _
  | use p m => exact given_up _ (found_up stores accs _)

omit [DecidableEq Ty] in
theorem leaves_up (stores : Befores F before before') : ∀ (ls : List (Leaf Ty)) (n : Nat),
    Pairs Up (leafValues kw c a before accs n ls) (leafValues kw c a before' accs n ls)
  | [], _ => .nil
  | l :: ls, n => .cons (leaf_up stores n l) (leaves_up stores ls _)

theorem mapM_up {f : Option Held → Option Owned} (keep : ∀ o o' v, Up o o' → f o = some v → f o' = some v)
    {os os' : List (Option Held)} (pairs : Pairs Up os os') : ∀ {vs : List Owned},
      os.mapM f = some vs → os'.mapM f = some vs := by
  induction pairs with
  | nil => exact fun e => e
  | cons here _ ih =>
    intro vs e
    rw [List.mapM_cons] at e ⊢
    obtain ⟨v, one, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨more, rest, e⟩ := Option.bind_eq_some_iff.mp e
    exact Option.bind_eq_some_iff.mpr ⟨v, keep _ _ v here one, Option.bind_eq_some_iff.mpr ⟨more, ih rest, e⟩⟩

omit [DecidableEq Ty] in
theorem gives_up {src : Src Ty} {vs vs' : List (Option Held)} (pairs : Pairs Up vs vs') {w : Held}
    (ok : srcGives tc src vs w = true) : srcGives tc src vs' w = true := by
  cases src with
  | leaf l =>
    unfold srcGives at ok ⊢
    have eq := beq_iff_eq.mp ok
    subst eq
    cases pairs with
    | cons here rest =>
      cases rest
      rw [here w rfl]
      exact beq_self_eq_true _
  | agg heap tag ls =>
    unfold srcGives at ok ⊢
    dsimp only at ok ⊢
    split at ok
    · rename_i os made
      rw [mapM_up (fun o o' v up e => by
        cases o with
        | none => cases e
        | some x =>
          rw [up x rfl]
          exact e) pairs made]
      exact ok
    · cases ok
  | op ty ls => exact ok

/-- What two rows say a write leaves, the other giving all the one gives. -/
inductive WrittenUp : Written Ty → Written Ty → Prop
  | source (src : Src Ty) {vs vs' : List (Option Held)} : Pairs Up vs vs' → WrittenUp (.source src vs) (.source src vs')
  | value {o o' : Option Held} : Up o o' → WrittenUp (.value o) (.value o')
  | reference : WrittenUp .reference .reference
  | word (ty : Option Ty) : WrittenUp (.word ty) (.word ty)

omit [DecidableEq Ty] in
theorem written_up {w w' : Written Ty} (up : WrittenUp w w') {o o' : Option Held} (left : Up o o')
    (ok : w.leaves tc o = true) : w'.leaves tc o' = true := by
  cases up with
  | source src pairs =>
    obtain ⟨v, here, gives⟩ := any_witness ok
    rw [left v here]
    exact gives_up pairs gives
  | @value x x' value =>
    unfold Written.leaves at ok ⊢
    obtain ⟨some_, same⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.mp some_
    rw [value v rfl, left v (beq_iff_eq.mp same)]
    exact Bool.and_eq_true_iff.mpr ⟨rfl, beq_self_eq_true _⟩
  | reference => rfl
  | word ty =>
    cases o with
    | none => cases ok
    | some v =>
      rw [left v rfl]
      exact ok

theorem part_up (i : Nat) {o o' : Option Held} (up : Up o o') : Up (heldPart o i) (heldPart o' i) := by
  intro x e
  cases o with
  | none => cases e
  | some v =>
    rw [up v rfl]
    exact e

theorem pred_up {o o' : Option Held} (up : Up o o') : Up (heldPred o) (heldPred o') := by
  intro x e
  cases o with
  | none => cases e
  | some v =>
    rw [up v rfl]
    exact e

theorem writes_up (stores : Befores F before before') (k n : Nat) (e : Ev Ty) :
    Pairs WrittenUp (evWrites kw c a before accs k n e) (evWrites kw c a before' accs k n e) := by
  have parts : ∀ (l : Leaf Ty) (bs : List (String × Nat)) (cov : List Nat), Pairs (WrittenUp (Ty := Ty))
      (bs.map (fun (_, i) => Written.value (heldPart (leafValue kw c a before accs n l) i)) ++
        (if l.consumes then cov.map (fun i => Written.value (heldPart (leafValue kw c a before accs n l) i)) else []))
      (bs.map (fun (_, i) => Written.value (heldPart (leafValue kw c a before' accs n l) i)) ++
        (if l.consumes then cov.map (fun i => Written.value (heldPart (leafValue kw c a before' accs n l) i)) else []))
      := by
    intro l bs cov
    refine .append (.maps (fun x => .value (part_up _ (leaf_up stores n l))) bs) ?_
    cases l.consumes with
    | true => exact .maps (fun i => .value (part_up _ (leaf_up stores n l))) cov
    | false => exact .nil
  cases e with
  | init x src => exact .cons (.source src (leaves_up stores _ n)) .nil
  | assign p src =>
    unfold evWrites
    dsimp only
    refine .append ?_ (.cons (.source src (leaves_up stores _ n)) .nil)
    cases targetJudgment c (useLeaves c a src.leaves).1 p with
    | displaces => exact .cons (.value (found_up stores accs _)) .nil
    | _ => exact .nil
  | swap p q => exact .cons (.value (found_up stores accs _)) (.cons (.value (found_up stores accs _)) .nil)
  | pop b x => exact .cons (.value (pred_up (found_up stores accs _))) (.cons (.value (found_up stores accs _)) .nil)
  | select l v bs cov => exact parts l bs cov
  | destructure l bs cov => exact parts l bs cov
  | formRef r p => exact .cons .reference .nil
  | formEntries r m ks i => exact .cons .reference .nil
  | formRange r b lo hi =>
    unfold evWrites
    dsimp only
    cases (c.body.placeTy c.tc b).isSome with
    | true => exact .cons .reference .nil
    | false => exact .nil
  | selectRef p v bs => exact .maps (fun _ => .reference) bs
  | atomicBegin x h g => exact .maps (fun _ => .reference) (g.named x h)
  | decide h claim =>
    cases claim with
    | true => exact .cons (.word _) .nil
    | false => exact .nil
  | close x y => exact .cons (.value (Up.same _)) .nil
  | _ => exact .nil

omit [DecidableEq Ty] in
theorem writesHeld_up (stores : Befores F before before') : ∀ (sas : List (SAccess Ty)) (n : Nat)
    {ws ws' : List (Written Ty)}, Pairs WrittenUp ws ws' → writesHeld tc before accs n sas ws = true →
      writesHeld tc before' accs n sas ws' = true
  | [], _, _, _, pairs, ok => by
    cases pairs with
    | nil => exact ok
    | cons _ _ => cases ok
  | sa :: sas, n, ws, ws', pairs, ok => by
    unfold writesHeld at ok ⊢
    split at ok
    · rename_i write
      rw [ite_eq_left write]
      cases pairs with
      | nil => cases ok
      | cons here rest =>
        obtain ⟨one, more⟩ := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr
          ⟨written_up here (left_up stores accs n) one, writesHeld_up stores sas (n + 1) rest more⟩
    · rename_i other
      rw [ite_eq_right other]
      exact writesHeld_up stores sas (n + 1) pairs ok

omit [DecidableEq Ty] in
theorem variantHeld_up (stores : Befores F before before') (n : Nat) (e : Ev Ty)
    (ok : variantHeld kw c a before accs n e = true) : variantHeld kw c a before' accs n e = true := by
  cases e with
  | select l v bs cov =>
    unfold variantHeld at ok ⊢
    dsimp only at ok ⊢
    cases given : leafValue kw c a before accs n l with
    | none =>
      rw [given] at ok
      cases ok
    | some x =>
      rw [given] at ok
      rw [leaf_up stores n l x given]
      exact ok
  | _ => exact ok

end

theorem writesMatch_up {P : Type} {kw : ReadWidths} {accs : List Access} {ctl : Control P}
    (stores : Befores F before before') : ∀ (es : List (Ev Ty)) (k n : Nat) (a : AState Ty),
      writesMatchSourcesFrom kw c before accs ctl k n a es = true →
        writesMatchSourcesFrom kw c before' accs ctl k n a es = true
  | [], _, _, _, _ => by
    unfold writesMatchSourcesFrom
    rfl
  | e :: es, k, n, a, ok => by
    unfold writesMatchSourcesFrom at ok ⊢
    dsimp only at ok ⊢
    simp only [Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨⟨created, variant⟩, writes⟩, rest⟩ := ok
    refine ⟨⟨⟨?_, variantHeld_up stores n e variant⟩, writesHeld_up stores _ n (writes_up stores k n e) writes⟩,
      writesMatch_up stores es _ _ _ rest⟩
    cases e with
    | share x src ty =>
      cases ctl with
      | create o w v dest next => exact gives_up (leaves_up stores _ n) created
      | _ => cases created
    | _ => exact created

omit [DecidableEq Ty] in
theorem tailOperands_up {kw : ReadWidths} {accs : List Access} {a : AState Ty} (stores : Befores F before before') :
    ∀ (as : List (Arg Ty)) (n : Nat) (xs : List (String × Held)),
      tailOperandsMatch kw c a before accs n as xs = true → tailOperandsMatch kw c a before' accs n as xs = true
  | [], _, _, _ => by
    unfold tailOperandsMatch
    rfl
  | _ :: _, _, [], ok => by simp [tailOperandsMatch] at ok
  | .own l :: as, n, (x, v) :: xs, ok => by
    unfold tailOperandsMatch at ok ⊢
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (leaf_up stores n l v (beq_iff_eq.mp one)),
      tailOperands_up stores as _ xs rest⟩
  | .ref p :: as, n, x :: xs, ok => by
    unfold tailOperandsMatch at ok ⊢
    exact tailOperands_up stores as _ xs ok

theorem tailValues_up {P : Type} {kw : ReadWidths} {accs : List Access} {a : AState Ty} {es : List (Ev Ty)}
    {ctl : Control P} (stores : Befores F before before')
    (ok : tailValuesMatch kw c before accs a es ctl = true) : tailValuesMatch kw c before' accs a es ctl = true := by
  cases ctl with
  | tail entry args rel =>
    unfold tailValuesMatch at ok ⊢
    dsimp only at ok ⊢
    obtain ⟨⟨b, as⟩, found, ok⟩ := any_witness ok
    rw [found]
    exact tailOperands_up stores as _ args ok
  | _ => exact ok

end Kernel.WiderStore
