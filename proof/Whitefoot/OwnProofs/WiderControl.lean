module

public import Whitefoot.OwnProofs.WiderRow
public import Whitefoot.OwnProofs.ExitScopeOwn

/-!
# The control of a row from a store with more references

What a row's control passes and releases agrees with its node from a store
with more references where it does from the smaller one. A place the node
writes reads at most the reference variable it starts at, and a start that
selects in the smaller store selects the same in the other
(`Wider.along_written`).
-/

@[expose] public section


namespace Kernel.WiderStore

open RowOperands (startSel resolve_split foldl_none)
open StrandLocal (selWalk selWalk_cons concretize_selWalk selRoot)

variable {Ty : Type} [DecidableEq Ty] {F : Root → Prop} {s t : Store} {tc : TypeCells Ty} {val : Valuation}
  {act : ActId} {rt : Root → Option Ty} {c : Ctx Ty} {p : RPlace Ty} {refs : List (String × Option Sel)}

/-! ## Written places -/

/-- The place takes no referent step past the reference variable it starts at. -/
def Plain (c : Ctx Ty) (p : RPlace Ty) : Prop := .deref ∉ (writtenSteps c p).2

omit [DecidableEq Ty] in
theorem holder_shape {r : String} (through : holderOf c p = some r) :
    ∃ rest, p = ⟨.binding r, .deref :: rest⟩ ∧ writtenSteps c p = (1, rest) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding x =>
    cases steps with
    | nil => simp [holderOf] at through
    | cons a rest =>
      cases a with
      | deref =>
        cases ref : c.body.isRef x with
        | false => simp [holderOf, ref] at through
        | true =>
          have e : x = r := by simpa [holderOf, ref] using through
          subst e
          exact ⟨rest, rfl, by simp [writtenSteps, holderOf, ref]⟩
      | _ => simp [holderOf] at through
  | _ => simp [holderOf] at through

omit [DecidableEq Ty] in
theorem written_none (through : holderOf c p = none) : writtenSteps c p = (0, p.steps) := by
  unfold writtenSteps
  rw [through]

omit [DecidableEq Ty] in
theorem start_of {step : Sel → StepR Ty → Option Sel} {u : Store} {sel : Sel}
    (e : resolvePlaceWith step c.body u act refs p = some sel) : ∃ i, startSel c u act refs p = some i := by
  rw [resolve_split] at e
  cases start : startSel c u act refs p with
  | none =>
    rw [start, foldl_none] at e
    cases e
  | some i => exact ⟨i, rfl⟩

omit [DecidableEq Ty] in
/-- A written place whose start selects in the smaller store has the same walk
in both. -/
theorem Wider.along_written (h : Wider F s t) (plain : Plain c p) {i : Sel}
    (start : startSel c s act [] p = some i) : Along tc val act s t p := by
  unfold Plain at plain
  cases through : holderOf c p with
  | none =>
    rw [written_none through] at plain
    unfold startSel at start
    rw [through] at start
    exact h.along_plain plain start
  | some r =>
    obtain ⟨rest, rfl, written⟩ := holder_shape through
    rw [written] at plain
    unfold startSel at start
    rw [through] at start
    cases held : s.root? (.binding act r) with
    | none =>
      have start : (s.root? (.binding act r)).bind Held.sel? = some i := start
      rw [held] at start
      cases start
    | some v =>
      intro n
      rw [concretize_selWalk, concretize_selWalk]
      cases n with
      | zero => rfl
      | succ n =>
        have same : Kernel.selStep tc val t (.one ⟨.binding act r, []⟩) .deref =
            Kernel.selStep tc val s (.one ⟨.binding act r, []⟩) .deref := by
          have values : t.get? ⟨.binding act r, []⟩ = s.get? ⟨.binding act r, []⟩ := by
            change t.root? _ = s.root? _
            rw [held]
            exact h.held _ v held
          simp only [Kernel.selStep, values]
        change selWalk tc val t (.deref :: rest.take n) (some (.one ⟨.binding act r, []⟩)) =
          selWalk tc val s (.deref :: rest.take n) (some (.one ⟨.binding act r, []⟩))
        rw [selWalk_cons, selWalk_cons]
        simp only [Option.bind_some, same]
        exact h.walk_plain _ _ fun mem => plain (List.mem_of_mem_take mem)

omit [DecidableEq Ty] in
theorem resolvePlace_up (h : Wider F s t) (plain : Plain c p) {sel : Sel}
    (e : resolvePlace tc c.body val s act p = some sel) : resolvePlace tc c.body val t act p = some sel :=
  resolve_up h (fun _ mem z => h.selStep z fun through => plain (through ▸ mem)) e

omit [DecidableEq Ty] in
theorem resolveFormation_up (h : Wider F s t) (plain : Plain c p) {sel : Sel}
    (e : resolveFormation c val s act refs p = some sel) : resolveFormation c val t act refs p = some sel :=
  formation_up h h plain e

omit [DecidableEq Ty] in
/-- The key sets a place brings are the same where its start selects. -/
theorem paths_eq (h : Wider F s t) (plain : Plain c p) {prior : String → Option (List Place)}
    (named : ∀ r sel, refs.lookup r = some sel → (prior r).isSome = true) {i : Sel}
    (start : startSel c s act refs p = some i) : pathSelectors t act prior p = pathSelectors s act prior p := by
  unfold Plain at plain
  cases through : holderOf c p with
  | some r =>
    obtain ⟨rest, rfl, _⟩ := holder_shape through
    unfold pathSelectors
    dsimp only
    cases known : prior r with
    | some ks => rfl
    | none =>
      have fresh : refs.lookup r = none := by
        cases found : refs.lookup r with
        | none => rfl
        | some sel =>
          have some_ := named r sel found
          rw [known] at some_
          cases some_
      unfold startSel at start
      rw [through] at start
      dsimp only at start
      rw [fresh] at start
      dsimp only at start
      cases held : s.root? (.binding act r) with
      | none =>
        rw [held] at start
        cases start
      | some v => rw [h.held _ v held]
  | none =>
    rw [written_none through] at plain
    unfold startSel at start
    rw [through] at start
    rcases p with ⟨root, steps⟩
    cases root with
    | binding r =>
      cases steps with
      | nil => rfl
      | cons a rest =>
        cases a with
        | deref => exact (plain List.mem_cons_self).elim
        | _ => rfl
    | refParam r =>
      have start : rootSel s act (.refParam r) = some i := start
      rw [StrandLocal.rootSel_refParam] at start
      cases held : s.root? (.binding act (entryName r)) with
      | none =>
        rw [held] at start
        cases start
      | some v => simp only [pathSelectors, held, h.held _ v held]
    | _ => rfl

theorem any_up {α : Type} {l : List α} {f g : α → Bool} (up : ∀ a ∈ l, f a = true → g a = true)
    (ok : l.any f = true) : l.any g = true := by
  obtain ⟨a, mem, yes⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨a, mem, up a mem yes⟩

theorem all_up {α : Type} {l : List α} {f g : α → Bool} (up : ∀ a ∈ l, f a = true → g a = true)
    (ok : l.all f = true) : l.all g = true :=
  List.all_eq_true.mpr fun a mem => up a mem (List.all_eq_true.mp ok a mem)

/-! ## Answers on a written place -/

omit [DecidableEq Ty] in
theorem Wider.variant (h : Wider F s t) {v : Nat} (e : concretize tc val t act p = concretize tc val s act p) :
    (Query.variant p v).holds tc val t act = (Query.variant p v).holds tc val s act := by
  simp only [Query.holds, e]
  cases concretize tc val s act p with
  | none => rfl
  | some sel =>
    cases sel with
    | elems b es => rfl
    | one q =>
      dsimp only
      rcases h.at_ q with same | ⟨_, _, none_, ⟨x, ks, e'⟩ | ⟨b, es, ks, e'⟩⟩
      · rw [same]
      · rw [none_, e']
      · rw [none_, e']

omit [DecidableEq Ty] in
theorem variants_eq (h : Wider F s t) (along : Along tc val act s t p) :
    variantsProved (fun q => q.holds tc val t act) p = variantsProved (fun q => q.holds tc val s act) p := by
  unfold variantsProved
  apply own_all_congr
  intro n _
  try dsimp only
  cases p.steps[n]? with
  | none => rfl
  | some a =>
    cases a with
    | payload v i => exact h.variant (along n)
    | _ => rfl

omit [DecidableEq Ty] in
theorem inherited_up (h : Wider F s t) {q : Place} {r : SRoot} (ok : inheritedSelector s act q r = true) :
    inheritedSelector t act q r = true := by
  cases r with
  | refParam x =>
    simp only [inheritedSelector] at ok ⊢
    obtain ⟨v, held, yes⟩ := any_witness ok
    rw [h.held _ v held]
    exact yes
  | _ => exact ok

theorem argSelectors_up {e₀ e₁ : Store} (e : Wider F e₀ e₁) (h : Wider F s t) {sa : AState Ty} {ks : List Place}
    (ok : argSelectorsMatch tc val e₀ s act sa p ks = true) : argSelectorsMatch tc val e₁ t act sa p ks = true := by
  unfold argSelectorsMatch at ok ⊢
  refine all_up (fun q _ one => ?_) ok
  rcases Bool.or_eq_true_iff.mp one with own | dep
  · exact Bool.or_eq_true_iff.mpr (.inl (any_up (fun l _ => inherited_up e) own))
  · refine Bool.or_eq_true_iff.mpr (.inr (any_up (fun d _ here => ?_) dep))
    rcases Bool.or_eq_true_iff.mp here with own | at_
    · exact Bool.or_eq_true_iff.mpr (.inl (inherited_up e own))
    · exact Bool.or_eq_true_iff.mpr (.inr ((e.formed h _).argLocHolds (.inl (by simp)) at_))

/-! ## Arguments -/

/-- The places an argument names are written plainly. -/
def PlainArg (c : Ctx Ty) : Arg Ty → Prop
  | .own (.lit _) => True
  | .own (.use p _) => Plain c p
  | .ref p => Plain c p

/-- The reference arguments of a list are written plainly. -/
def PlainRefs (c : Ctx Ty) (as : List (Arg Ty)) : Prop := ∀ p, .ref p ∈ as → Plain c p

omit [DecidableEq Ty] in
theorem plain_refs {as : List (Arg Ty)} (each : ∀ a ∈ as, PlainArg c a) : PlainRefs c as := fun _ mem => each _ mem

theorem args_up (h : Wider F s t) {sa : AState Ty} : ∀ (ts : List Ty) (as : List (Arg Ty)) (hs : List Held),
    PlainRefs c as → argsMatch c val s act sa ts as hs = true → argsMatch c val t act sa ts as hs = true
  | [], [], [], _, _ => by simp [argsMatch]
  | [], [], _ :: _, _, ok => by simp [argsMatch] at ok
  | [], _ :: _, _, _, ok => by simp [argsMatch] at ok
  | _ :: _, [], _, _, ok => by simp [argsMatch] at ok
  | _ :: _, .own _ :: _, [], _, ok => by simp [argsMatch] at ok
  | _ :: _, .ref _ :: _, [], _, ok => by simp [argsMatch] at ok
  | ty :: ts, .own l :: as, v :: hs, plain, ok => by
    unfold argsMatch at ok ⊢
    rw [Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, args_up h ts as hs (fun p mem => plain p (List.mem_cons_of_mem _ mem)) ok.2⟩
  | ty :: ts, .ref p :: as, v :: hs, plain, ok => by
    unfold argsMatch at ok ⊢
    simp only [Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨⟨⟨⟨range, targets⟩, bounded⟩, variants⟩, sel, keys, covered⟩, rest⟩ := ok
    have here : Plain c p := plain p List.mem_cons_self
    obtain ⟨z, formed, selects⟩ := any_witness sel
    obtain ⟨i, start⟩ := start_of formed
    have along : Along c.tc val act s t p := h.along_written here start
    refine ⟨⟨⟨⟨⟨range, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, argSelectors_up h h covered⟩,
      args_up h ts as hs (fun p mem => plain p (List.mem_cons_of_mem _ mem)) rest⟩
    · cases v with
      | owned v => cases targets
      | ref q ks => exact any_up (fun l _ => h.argLocHolds (.inl (by simp))) targets
      | range b es ks => exact any_up (fun l _ => h.argLocHolds (.inr (by simp [Held.base]))) targets
    · rw [h.boundedIn along]
      exact bounded
    · rw [variants_eq h along]
      exact variants
    · rw [resolveFormation_up h here formed]
      exact selects
    · rw [paths_eq (refs := []) h here (fun _ _ found => nomatch found) start]
      exact keys

omit [DecidableEq Ty] in
theorem hostArgs_up (h : Wider F s t) : ∀ (as : List (Arg Ty)) (vs : List Owned) {hs : List Held},
    PlainRefs c as → hostArgs c val s act as vs = some hs → hostArgs c val t act as vs = some hs
  | [], [], _, _, e => e
  | [], _ :: _, _, _, e => by simp [hostArgs] at e
  | .own _ :: _, [], _, _, e => by simp [hostArgs] at e
  | .own l :: as, v :: vs, hs, plain, e => by
    unfold hostArgs at e ⊢
    obtain ⟨rest, found, made⟩ := Option.map_eq_some_iff.mp e
    rw [hostArgs_up h as vs (fun p mem => plain p (List.mem_cons_of_mem _ mem)) found]
    exact congrArg some made
  | .ref p :: as, vs, hs, plain, e => by
    have here : Plain c p := plain p List.mem_cons_self
    unfold hostArgs at e ⊢
    cases formed : resolveFormation c val s act [] p with
    | none =>
      rw [formed] at e
      cases e
    | some z =>
      cases found : hostArgs c val s act as vs with
      | none =>
        rw [formed, found] at e
        cases e
      | some rest =>
        obtain ⟨i, start⟩ := start_of formed
        rw [formed, found] at e
        rw [resolveFormation_up h here formed,
          hostArgs_up h as vs (fun p mem => plain p (List.mem_cons_of_mem _ mem)) found]
        dsimp only at e ⊢
        rw [paths_eq (refs := []) h here (fun _ _ found => nomatch found) start]
        exact e

theorem hostWrites_up (h : Wider F s t) {prog : OwnProgram Ty} {f : Nat} {passed : List Held} {ws : List Place}
    (ok : hostWritesMatch tc prog s f passed ws = true) : hostWritesMatch tc prog t f passed ws = true := by
  unfold hostWritesMatch at ok ⊢
  cases callee : prog[f]? with
  | none =>
    rw [callee] at ok
    cases ok
  | some cb =>
    rw [callee] at ok
    dsimp only at ok ⊢
    simp only [Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨⟨listed, fit⟩, apart⟩, typed⟩ := ok
    refine ⟨⟨⟨listed, all_up (fun pair _ one => ?_) fit⟩, apart⟩, ?_⟩
    · obtain ⟨q, o⟩ := pair
      change (o.any fun ty => (t.get? q).any (ownedFits tc ty)) = true
      have one : (o.any fun ty => (s.get? q).any (ownedFits tc ty)) = true := one
      obtain ⟨ty, known, one⟩ := any_witness one
      obtain ⟨v, held, one⟩ := any_witness one
      rw [known, Option.any_some, h.get held]
      exact one
    · unfold hostWritesTyped at typed ⊢
      simpa only [route_eq h] using typed

theorem update_up (h : Wider F s t) (plain : Plain c p) {st0 sa : AState Ty} {evs : List (Ev Ty)}
    {rows : List RowEvent} {dests : List Place} {v : Owned}
    (ok : updateMatches c val s act st0 sa evs rows p dests v = true) :
    updateMatches c val t act st0 sa evs rows p dests v = true := by
  unfold updateMatches at ok ⊢
  cases e : resolvePlace c.tc c.body val s act p with
  | none =>
    rw [e] at ok
    cases ok
  | some sel =>
    rw [e] at ok
    rw [resolvePlace_up h plain e]
    cases sel with
    | elems b es => cases ok
    | one q =>
      dsimp only at ok ⊢
      rw [Bool.and_eq_true] at ok ⊢
      refine ⟨ok.1, ?_⟩
      have rest := ok.2
      cases taken : targetConsumed c p with
      | true =>
        rw [taken] at rest
        exact rest
      | false =>
        simp only [taken, Bool.false_eq_true, ↓reduceIte] at rest ⊢
        split at rest
        · rename_i a old at_ held
          rw [at_, h.get held]
          exact rest
        · cases rest

/-- The places an event names are written plainly: those it passes, those it
forms references at, and the key set it forms entries with. -/
def PlainEv (c : Ctx Ty) (e : Ev Ty) : Prop :=
  match e with
  | .call _ as _ _ _ => ∀ a ∈ as, PlainArg c a
  | .update p _ as _ => Plain c p ∧ ∀ a ∈ as, PlainArg c a
  | .formEntries _ m keys i => Plain c (m.extend [.keys i]) ∧ Plain c keys
  | e => ∀ x p, e.formedPlace c x = some p → Plain c p

theorem tail_mem : ∀ (evs : List (Ev Ty)) (a : AState Ty) {b : AState Ty} {as : List (Arg Ty)},
    tailCallArgs c a evs = some (b, as) → ∃ f ws ds, .call f as ws ds true ∈ evs
  | [], _, _, _, e => by simp [tailCallArgs] at e
  | ev :: evs, a, b, as, e => by
    have later : tailCallArgs c (evStep c a ev).1 evs = some (b, as) → ∃ f ws ds, .call f as ws ds true ∈ ev :: evs :=
      fun e => by
        obtain ⟨f, ws, ds, mem⟩ := tail_mem evs _ e
        exact ⟨f, ws, ds, List.mem_cons_of_mem _ mem⟩
    cases ev with
    | call f xs ws ds tail =>
      cases tail with
      | true =>
        simp only [tailCallArgs, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        exact ⟨f, ws, ds, List.mem_cons_self⟩
      | false => exact later e
    | _ => exact later e

theorem callArgs_up {P : Type} {prog : OwnProgram Ty} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent}
    {ctl : Control P} (h : Wider F s t) (plain : ∀ e ∈ evs, PlainEv c e)
    (ok : callArgsMatch c prog val s act st0 evs rows ctl = true) :
    callArgsMatch c prog val t act st0 evs rows ctl = true := by
  have last : ∀ e, evs.getLast? = some e → PlainEv c e := fun e at_ => plain e (List.mem_of_getLast? at_)
  unfold callArgsMatch at ok ⊢
  generalize evs.getLast? = o at ok last ⊢
  have host : ∀ {ts : List Ty} {xs : List (Arg Ty)} {vs : List Owned} {more : List Held → Bool}
      {more' : List Held → Bool} {sa : AState Ty}, PlainRefs c xs →
      (∀ hs, more hs = true → more' hs = true) →
      (hostArgs c val s act xs vs).any (fun hs => argsMatch c val s act sa ts xs hs && more hs) = true →
      (hostArgs c val t act xs vs).any (fun hs => argsMatch c val t act sa ts xs hs && more' hs) = true := by
    intro ts xs vs more more' sa each up found
    obtain ⟨hs, made, both⟩ := any_witness found
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
    rw [hostArgs_up h xs vs each made, Option.any_some]
    exact Bool.and_eq_true_iff.mpr ⟨args_up h ts xs hs each one, up hs two⟩
  cases ctl with
  | call entry args dests resume =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | call f xs ws ds tail =>
        cases tail with
        | true => exact ok
        | false =>
          have each : PlainRefs c xs := plain_refs (last _ rfl)
          dsimp only at ok ⊢
          rw [Bool.and_eq_true] at ok ⊢
          exact ⟨args_up h _ xs _ each ok.1, ok.2⟩
      | update p f xs ws =>
        obtain ⟨target, all⟩ : Plain c p ∧ ∀ a ∈ xs, PlainArg c a := last _ rfl
        have each := plain_refs all
        dsimp only at ok ⊢
        simp only [Bool.and_eq_true] at ok ⊢
        obtain ⟨⟨first, variants⟩, entries⟩ := ok
        refine ⟨⟨?_, ?_⟩, entries⟩
        · split at first
          · rename_i ty ts x v rest types given
            simp only [Bool.and_eq_true] at first ⊢
            exact ⟨⟨first.1.1, update_up h target first.1.2⟩, args_up h ts xs _ each first.2⟩
          · cases first
        · split at first
          · simp only [Bool.and_eq_true] at first
            have moved := first.1.2
            unfold updateMatches at moved
            cases e : resolvePlace c.tc c.body val s act p with
            | none =>
              rw [e] at moved
              cases moved
            | some sel =>
              obtain ⟨i, start⟩ := start_of e
              rw [variants_eq h (h.along_written target start)]
              exact variants
          · cases first
      | _ => exact ok
  | tail entry args rel =>
    dsimp only at ok ⊢
    obtain ⟨⟨a, xs⟩, found, both⟩ := any_witness ok
    obtain ⟨f, ws, ds, mem⟩ := tail_mem evs st0 found
    rw [found, Option.any_some]
    dsimp only at both ⊢
    rw [Bool.and_eq_true] at both ⊢
    exact ⟨args_up h _ xs _ (plain_refs (plain _ mem)) both.1, both.2⟩
  | start entry args dest next walk =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | start f xs d =>
        refine args_up h _ _ _ (fun a mem => ?_) ok
        obtain ⟨l, _, same⟩ := List.mem_map.mp mem
        cases same
      | _ => exact ok
  | endExecution name args status dest =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | call f xs ws ds tail =>
        cases tail with
        | true => exact ok
        | false =>
          have each : PlainRefs c xs := plain_refs (last _ rfl)
          dsimp only at ok ⊢
          obtain ⟨hs, made, both⟩ := any_witness ok
          rw [hostArgs_up h xs args each made, Option.any_some]
          exact args_up h _ xs hs each both
      | _ => exact ok
  | host name args waits dest writes next =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | call f xs ws ds tail =>
        cases tail with
        | true => exact ok
        | false => exact host (plain_refs (last _ rfl)) (fun hs => hostWrites_up h) ok
      | update p f xs ws =>
        obtain ⟨target, all⟩ : Plain c p ∧ ∀ a ∈ xs, PlainArg c a := last _ rfl
        have each := plain_refs all
        dsimp only at ok ⊢
        simp only [Bool.and_eq_true] at ok ⊢
        obtain ⟨first, variants, own⟩ := ok
        refine ⟨?_, ?_, own⟩
        · split at first
          · rename_i ty ts v args types
            simp only [Bool.and_eq_true] at first ⊢
            exact ⟨⟨first.1.1, update_up h target first.1.2⟩, host each (fun hs => hostWrites_up h) first.2⟩
          · cases first
        · split at first
          · simp only [Bool.and_eq_true] at first
            have moved := first.1.2
            unfold updateMatches at moved
            cases e : resolvePlace c.tc c.body val s act p with
            | none =>
              rw [e] at moved
              cases moved
            | some sel =>
              obtain ⟨i, start⟩ := start_of e
              rw [variants_eq h (h.along_written target start)]
              exact variants
          · cases first
      | _ => exact ok
  | _ => exact ok

/-! ## Releases, destinations and the next point -/

omit [DecidableEq Ty] in
theorem releases_up (h : Wider F s t) : ∀ (ls : List (Loc Ty × Ty)) (rs : List (Place × (Owned → List ObjId))),
    (∀ l ty, (l, ty) ∈ ls → ∃ x, ReleaseOwners.Under x l) → releasesMatch tc val s act ls rs = true →
      releasesMatch tc val t act ls rs = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, ok => by cases ok
  | _ :: _, [], _, ok => by cases ok
  | (l, ty) :: ls, (q, w) :: rs, under, ok => by
    unfold releasesMatch at ok ⊢
    simp only [Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨selects, walk⟩, rest⟩ := ok
    obtain ⟨x, ss, rfl, plain⟩ := under l ty List.mem_cons_self
    have along : Along tc val act s t (Loc.path (Ty := Ty) ⟨.binding x, ss⟩).known :=
      h.along_plain (p := ⟨.binding x, ss⟩) plain (i := .one (Place.binding act x)) rfl
    refine ⟨⟨?_, ?_⟩, releases_up h ls rs (fun l ty mem => under l ty (List.mem_cons_of_mem _ mem)) rest⟩
    · rw [concretizesB_along along]
      exact selects
    · rcases h.at_ q with same | ⟨_, _, none_, ⟨y, ks, e⟩ | ⟨b, es, ks, e⟩⟩
      · rw [same]
        exact walk
      · rw [e]
      · rw [e]

theorem node_under (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :
    ∀ l ty, (l, ty) ∈ (nodeReleases c a es).1 → ∃ x, ReleaseOwners.Under x l := by
  intro l ty mem
  obtain ⟨x, _, under, _⟩ := ScopeOwn.ordered_node c 0 a es 0 l ty mem
  exact ⟨x, under⟩

theorem handle_up (h : Wider F s t) {l : Loc Ty} {o : ObjId}
    (ok : (match concretize tc val s act l.known with
      | some (.one q) => s.get? q == some (.owned (.handle o))
      | _ => false) = true) :
    (match concretize tc val t act l.known with
      | some (.one q) => t.get? q == some (.owned (.handle o))
      | _ => false) = true := by
  cases e : concretize tc val s act l.known with
  | none =>
    rw [e] at ok
    cases ok
  | some sel =>
    rw [e] at ok
    cases sel with
    | elems b es => cases ok
    | one q =>
      have held : s.get? q = some (.owned (.handle o)) := beq_iff_eq.mp ok
      have sure : Sure s t q.root := by
        cases root : s.root? q.root with
        | none =>
          rw [get_none root] at held
          cases held
        | some v => exact sure_of_held root
      rw [(h.along_of_end e sure).whole, e]
      exact beq_iff_eq.mpr (h.get held)

/-- No destination a control leaves to a later step is under a name `F` holds
of. -/
def DestsApart {P : Type} (F : Root → Prop) (ctl : Control P) : Prop := ∀ q ∈ ctl.pendingDest, ¬ F q.root

theorem target_up (h : Wider F s t) {ls : List (Loc Ty)} {q : Place} (apart : ¬ F q.root)
    (ok : (ls.any fun l => concretizesB tc val s act l q && l.stored tc val s act q) = true) :
    (ls.any fun l => concretizesB tc val t act l q && l.stored tc val t act q) = true := by
  refine any_up (fun l _ both => ?_) ok
  have along := h.along_of_place (Bool.and_eq_true_iff.mp both).1 (h.sure apart)
  rw [concretizesB_along along, stored_along along]
  exact both

theorem control_up {P : Type} {fn : Nat} {prog : OwnProgram Ty} {nodes : NodeMap P Ty} {st0 : AState Ty}
    {evs : List (Ev Ty)} {ctl : Control P} (h : Wider F s t) (apart : DestsApart F ctl)
    (ok : controlMatches c fn prog nodes val st0 evs s act ctl = true) :
    controlMatches c fn prog nodes val st0 evs t act ctl = true := by
  have under := node_under c st0 evs
  unfold controlMatches at ok ⊢
  generalize nodeReleases c st0 evs = pair at ok under ⊢
  obtain ⟨rels, ends⟩ := pair
  generalize evs.getLast? = o at ok ⊢
  cases ctl with
  | scopeExit es rs n =>
    simp only [Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨same, released, last⟩, next⟩ := ok
    exact ⟨⟨same, releases_up h rels rs under released, last⟩, next⟩
  | call entry args dests resume =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | update p f xs ws =>
        cases dests with
        | nil => exact ok
        | cons q more =>
          cases more with
          | cons _ _ => exact ok
          | nil =>
            simp only [Bool.and_eq_true] at ok ⊢
            obtain ⟨none_, entered, target⟩ := ok
            exact ⟨none_, entered, target_up h (apart q (List.mem_singleton_self q)) target⟩
      | call _ _ _ _ tail => cases tail <;> exact ok
      | _ => exact ok
  | share obj dest n =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | handle x p =>
        simp only [Bool.and_eq_true] at ok ⊢
        obtain ⟨none_, ⟨at_, named⟩, next⟩ := ok
        exact ⟨none_, ⟨at_, any_up (fun l _ => handle_up h) named⟩, next⟩
      | _ => exact ok
  | atomicBegin obj hd n =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | atomicBegin x p g =>
        simp only [Bool.and_eq_true] at ok ⊢
        obtain ⟨none_, ⟨⟨bound, named⟩, count, beside⟩, next⟩ := ok
        refine ⟨none_, ⟨⟨?_, any_up (fun l _ => handle_up h) named⟩, count,
          all_up (fun ⟨⟨y, q⟩, i⟩ _ one => ?_) beside⟩, next⟩
        · exact beq_iff_eq.mpr (h.held _ _ (beq_iff_eq.mp bound))
        · have one := Bool.and_eq_true_iff.mp one
          exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h.held _ _ (beq_iff_eq.mp one.1)),
            any_up (fun l _ => handle_up h) one.2⟩
      | _ => exact ok
  | host name args waits dest writes n =>
    cases o with
    | none => exact ok
    | some e =>
      cases e with
      | update p f xs ws =>
        simp only [Bool.and_eq_true] at ok ⊢
        obtain ⟨none_, entered, target⟩ := ok
        exact ⟨none_, entered, target_up h (apart dest (List.mem_singleton_self dest)) target⟩
      | call _ _ _ ds tail =>
        cases ds with
        | nil => exact ok
        | cons _ more => cases more <;> cases tail <;> exact ok
      | _ => exact ok
  | tail entry args rel =>
    simp only [Bool.and_eq_true] at ok ⊢
    exact ⟨releases_up h rels rel under ok.1, ok.2⟩
  | _ => exact ok

/-! ## The control a member's row shows its starter -/

section
variable {P : Type} [PointReading P] {b : Body Ty} {fn : Nat} {nodes : NodeMap P Ty}

omit [DecidableEq Ty] in
theorem arguments_up (h : Wider F s t) {starter : ActId} {args : List (String × Held)}
    (ok : MemberControl.arguments s b starter args = true) : MemberControl.arguments t b starter args = true := by
  unfold MemberControl.arguments at ok ⊢
  rw [Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, all_up (fun ⟨x, v⟩ _ one => ?_) ok.2⟩
  cases ref : b.isRef x with
  | false =>
    simp only [ref, Bool.false_eq_true, ↓reduceIte] at one ⊢
    exact one
  | true =>
    simp only [ref, ↓reduceIte, Bool.and_eq_true] at one ⊢
    obtain ⟨old, held, same⟩ := any_witness one.2
    refine ⟨one.1, ?_⟩
    rw [h.held _ old held]
    exact same

omit [DecidableEq Ty] in
theorem chain_up (h : Wider F s t) {starter : Frame P} {next : P} :
    ∀ (ms : List (P × List (String × Held))) (prev : Node Ty) (k : Nat),
      MemberControl.chain s b fn nodes starter next prev k ms = true →
        MemberControl.chain t b fn nodes starter next prev k ms = true
  | [], _, _, ok => ok
  | (pt, args) :: rest, prev, k, ok => by
    unfold MemberControl.chain at ok ⊢
    dsimp only at ok ⊢
    rw [Bool.and_eq_true] at ok ⊢
    obtain ⟨first, after⟩ := ok
    rw [Bool.and_eq_true] at first ⊢
    refine ⟨⟨first.1, arguments_up h first.2⟩, ?_⟩
    split at after
    · rename_i node at_
      rw [Bool.and_eq_true] at after
      exact Bool.and_eq_true_iff.mpr ⟨after.1, chain_up h rest node (k + 1) after.2⟩
    · cases after

omit [DecidableEq Ty] in
theorem launch_up (h : Wider F s t) {starter : Frame P} {started : Nat} {node : Node Ty}
    {ms : List (P × List (String × Held))} {next : P}
    (ok : MemberControl.launch s b fn nodes starter started node ms next = true) :
    MemberControl.launch t b fn nodes starter started node ms next = true := by
  unfold MemberControl.launch at ok ⊢
  rw [Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1, chain_up h ms node started ok.2⟩

omit [DecidableEq Ty] in
theorem read_up (h : Wider F s t) {f : Frame P} {rest : List (Frame P)} {started : Nat} {node : Node Ty}
    {ctl seen : Control P} (e : MemberControl.read s b fn nodes f rest started node ctl = some seen) :
    MemberControl.read t b fn nodes f rest started node ctl = some seen := by
  cases ctl with
  | overlap ms cells next =>
    cases ms with
    | nil => exact e
    | cons m ms =>
      obtain ⟨pt, as⟩ := m
      unfold MemberControl.read at e ⊢
      dsimp only at e ⊢
      split at e
      · rename_i ok
        rw [launch_up h ok]
        exact e
      · cases e
  | _ => exact e

end

/-! ## Shapes of the values -/

omit [DecidableEq Ty] in
theorem holdsFit_up (h : Wider F s t) {ty : Ty} {q : Place} {holes : List Place}
    (ok : holdsFitExcept tc s ty q holes = true) : holdsFitExcept tc t ty q holes = true := by
  unfold holdsFitExcept at ok ⊢
  dsimp only at ok ⊢
  rcases Bool.or_eq_true_iff.mp ok with exempt | fits
  · exact Bool.or_eq_true_iff.mpr (.inl exempt)
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases held : s.get? q with
    | none =>
      rw [held] at fits
      cases fits
    | some v =>
      rw [held] at fits
      rw [h.get held]
      exact fits

omit [DecidableEq Ty] in
theorem fitsIn_up (h : Wider F s t) {b : Body Ty} {holes : List Place} {a : AState Ty}
    (ok : fitsIn tc s b act holes a = true) : fitsIn tc t b act holes a = true := by
  unfold fitsIn at ok ⊢
  rw [Bool.and_eq_true] at ok ⊢
  refine ⟨?_, ?_⟩
  · have live := ok.1
    unfold liveFit at live ⊢
    refine all_up (fun x _ one => ?_) live
    cases decl : b.decl? x with
    | none => rfl
    | some d =>
      obtain ⟨ty, m⟩ := d
      rw [decl] at one
      cases m with
      | own => exact holdsFit_up h one
      | _ => rfl
  · have entries := ok.2
    unfold entryTargetsFit at entries ⊢
    refine all_up (fun ⟨x, ty, m⟩ _ one => ?_) entries
    dsimp only at one ⊢
    rcases Bool.or_eq_true_iff.mp one with skip | fits
    · exact Bool.or_eq_true_iff.mpr (.inl skip)
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      cases start : rootSel s act (.refParam x) with
      | none =>
        rw [start] at fits
        cases fits
      | some sel =>
        rw [start] at fits
        rw [(h.start _ start).2]
        cases sel with
        | one q => exact holdsFit_up h fits
        | elems b es =>
          simp only [selFitsExcept] at fits ⊢
          split at fits
          · rename_i e elem
            exact all_up (fun q _ => holdsFit_up h) fits
          · cases fits

theorem root_fit (h : Wider F s t) {q : Place} (apart : ¬ F q.root) : t.get? q = s.get? q := by
  rcases h.at_ q with same | ⟨_, none_, _, other⟩
  · exact same
  · have empty := h.sure apart none_
    rw [get_none empty] at other
    rcases other with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e

theorem pendingFit_up (h : Wider F s t) {a : AState Ty} {es : List (Ev Ty)} {dests : List Place}
    (apart : ∀ q ∈ dests, ¬ F q.root) (ok : pendingFit c s a es dests = true) : pendingFit c t a es dests = true := by
  have same : ∀ q ∈ dests, t.get? q = s.get? q := fun q mem => root_fit h (apart q mem)
  have fit : ∀ {ds : List Place} {ty : Ty}, (∀ q ∈ ds, q ∈ dests) →
      (!c.tc.primitive ty || ds.all fun q => match s.get? q with
        | none => true
        | some (.owned v) => fitsTy c.tc ty v
        | _ => false) = true →
      (!c.tc.primitive ty || ds.all fun q => match t.get? q with
        | none => true
        | some (.owned v) => fitsTy c.tc ty v
        | _ => false) = true := by
    intro ds ty sub one
    rcases Bool.or_eq_true_iff.mp one with no | each
    · exact Bool.or_eq_true_iff.mpr (.inl no)
    · refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun q mem => ?_))
      rw [same q (sub q mem)]
      exact List.all_eq_true.mp each q mem
  have bound : ∀ {ds : List Place} {x : String} {live : List String}, (∀ q ∈ ds, q ∈ dests) →
      (!live.contains x || (c.body.decl? x).any fun d => !c.tc.primitive d.1 || ds.all fun q => match s.get? q with
        | none => true
        | some (.owned v) => fitsTy c.tc d.1 v
        | _ => false) = true →
      (!live.contains x || (c.body.decl? x).any fun d => !c.tc.primitive d.1 || ds.all fun q => match t.get? q with
        | none => true
        | some (.owned v) => fitsTy c.tc d.1 v
        | _ => false) = true := by
    intro ds x live sub one
    rcases Bool.or_eq_true_iff.mp one with no | some_
    · exact Bool.or_eq_true_iff.mpr (.inl no)
    · obtain ⟨d, decl, one⟩ := any_witness some_
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      rw [decl]
      exact fit sub one
  unfold pendingFit at ok ⊢
  dsimp only at ok ⊢
  generalize es.getLast? = o at ok ⊢
  cases o with
  | none => exact ok
  | some e =>
    cases e with
    | call f as ws xs tail =>
      cases tail with
      | true => exact ok
      | false =>
        refine all_up (fun ⟨x, q⟩ mem one => bound (fun q' mem' => ?_) one) ok
        rw [List.mem_singleton.mp mem']
        exact (List.of_mem_zip mem).2
    | share x _ _ => exact bound (fun _ mem => mem) ok
    | handle x _ => exact bound (fun _ mem => mem) ok
    | joinOne x => exact bound (fun _ mem => mem) ok
    | input x _ => exact bound (fun _ mem => mem) ok
    | update p f as ws =>
      rcases Bool.or_eq_true_iff.mp ok with taken | some_
      · exact Bool.or_eq_true_iff.mpr (.inl taken)
      · obtain ⟨ty, known, each⟩ := any_witness some_
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        rw [known]
        refine List.all_eq_true.mpr fun q mem => ?_
        rw [same q mem]
        exact List.all_eq_true.mp each q mem
    | _ => exact ok

end Kernel.WiderStore
