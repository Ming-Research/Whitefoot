module

public import Whitefoot.DescribeProof.WaysKept.SelectedLength
public import Whitefoot.DescribeProof.HeldReferences.Alive
public import Whitefoot.DescribeProof.WaysKept.HostTargets

/-!
# Host outcomes and ancestors of a surviving reference [HOST-2]

The declaration lists whole parameters. A surviving reference rules
out production at a strict ancestor. Every other produced place is
apart from that parameter, so even the words below it stay unchanged.
-/

@[expose] public section


namespace Kernel.WaysKept

open SerialMemberCalls DescribeProof Others ReadyArrivalsProof

/-- A listed place is either unchanged or holds a value actually
produced there. No assumption about the length of the answer is needed. -/
theorem puts_outcome {pairs : List (Place × Held)} {a b : Store} {p : Place}
    (puts : Puts a pairs b) (off : ∀ x ∈ pairs, x.1 ≠ p → x.1.overlaps p = false) :
    b.get? p = a.get? p ∨ ∃ v, (p, v) ∈ pairs ∧ b.get? p = some v := by
  induction pairs generalizing a with
  | nil =>
    obtain rfl := puts
    exact .inl rfl
  | cons x xs ih =>
    obtain ⟨u, _, put, rest⟩ := puts
    rcases ih rest (fun y hy => off y (List.mem_cons_of_mem _ hy)) with same | ⟨v, mem, got⟩
    · by_cases eq : x.1 = p
      · subst p
        exact .inr ⟨x.2, List.mem_cons_self, same.trans (StateProof.get?_put_self put)⟩
      · exact .inl (same.trans (StateProof.get?_put_apart put (off x List.mem_cons_self eq)))
    · exact .inr ⟨v, List.mem_cons_of_mem _ mem, got⟩

private theorem listed_apart {ps : List Place} {p q : Place}
    (apart : ps.Pairwise fun a b => a.overlaps b = false)
    (hp : p ∈ ps) (hq : q ∈ ps) (ne : p ≠ q) : p.overlaps q = false := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp hp with rfl | pTail
    · exact first q ((List.mem_cons.mp hq).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp hq with rfl | qTail
    · unfold Place.overlaps
      rw [Bool.or_comm]
      exact first p pTail
    exact ih rest pTail qTail

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

private theorem host_reached (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms) (sub : prior <:+ ms)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt} {writes : List Place}
    (row : CallRow R src prior s act made earlier g strand store events c) : writes.map strand.reached = writes := by
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨owned, _⟩ := (h.runsAt free reach).owned
  have red : strand.redirect = [] :=
    ((reached_strands owned.1 owned.2.2.1).2.2 strand (List.mem_of_find?_eq_some row.running)).redirect
  rw [show strand.reached = id from funext (Strand.reached_nil red), List.map_id]

/-- A declared target of a host call is left as it was, or holds the value the host
gave for it. -/
theorem host_put (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {p : Place} (listed : p ∈ writes) :
    last.store.get? p = store.get? p ∨ ∃ v, (p, v) ∈ writes.zip values ∧ last.store.get? p = some v := by
  obtain ⟨before, same, wrote, _⟩ := host_produced h free ex within row ok
  have sub := (List.suffix_cons now prior).trans within
  have apart := host_apart h free (newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))) row
  rw [host_reached h free ex sub row] at wrote
  exact (puts_outcome (p := p) wrote.puts
    (fun x hx ne => listed_apart apart (List.of_mem_zip hx).1 listed ne)).imp_left (·.trans (same p listed))

theorem host_outcome (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (given : HostGives R src made g strand store fn args writes params v values)
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {x : String} {held : Held} (root : made.store.root? (.binding act x) = some held)
    (valid : refValid last.trace (.binding act x) = true)
    (targets : held.targets = some (heldPlaces held)) {p : Place} (listed : p ∈ writes) :
    last.store.get? p = store.get? p ∨
      (∃ v, (p, v) ∈ writes.zip values ∧ last.store.get? p = some v) ∧
      ∀ q, LiesAlong held q → p.covers q = true → p = q := by
  rcases host_put h free ex within row ok listed with kept | ⟨v, mem, got⟩
  · exact .inl kept
  obtain ⟨_, _, _, spares⟩ := host_production h free ex within row given ok root valid targets
  rw [host_reached h free ex ((List.suffix_cons now prior).trans within) row] at spares
  refine .inr ⟨⟨v, mem, got⟩, fun q along above => ?_⟩
  rcases along with ⟨z, hz, over⟩ | ⟨b, es, ks, rfl, over⟩
  · by_cases eq : p = z
    · subst z
      exact covers_antisymm above over
    · exact False.elim (spares z p (ov_covers_trans above over) (.inl ⟨hz, eq⟩) _ mem (ov_covers_refl p))
  · exact False.elim (spares b.toPlace p (ov_covers_trans above over)
      (.inr (List.mem_append_left _ List.mem_cons_self)) _ mem (ov_covers_refl p))

open DescribeProof.Formed StateProof.Extend

private theorem listed_once {α : Type} {xs : List (Place × α)}
    (apart : (xs.map (·.1)).Pairwise fun a b => a.overlaps b = false) {d : Place} {x y : α}
    (hx : (d, x) ∈ xs) (hy : (d, y) ∈ xs) : x = y := by
  have self : d.overlaps d = true := by simp [Place.overlaps, ov_covers_refl]
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.map_cons] at apart
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
    have away : ∀ u, (d, u) ∈ zs → z.1 ≠ d := by
      intro u hu eq
      have no := first d (List.mem_map.mpr ⟨_, hu, rfl⟩)
      rw [eq, self] at no
      cases no
    rcases List.mem_cons.mp hx with eq | tail
    · rcases List.mem_cons.mp hy with eq' | tail'
      · exact congrArg Prod.snd (eq.trans eq'.symm)
      · exact absurd (congrArg Prod.fst eq).symm (away _ tail')
    · rcases List.mem_cons.mp hy with eq' | tail'
      · exact absurd (congrArg Prod.fst eq').symm (away _ tail)
      · exact ih rest tail tail'

/-- **What a host call does at a place it writes.** An argument names the place,
at a type of its own, and it held a value before the call. The call leaves it, or
puts a value of that type there. In the second case no reference that is still valid
is to a place strictly below. -/
theorem host_write (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    {label : String} {d : Place}
    (written : (label, d) ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) :
    ∃ arg t rty td, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d ∧
      (R.setting src).referent t = some rty ∧ (d, td) ∈ arg.typedPlaces rty ∧ (ownedAt a1.store d).isSome = true ∧
      (a2.store.get? d = a1.store.get? d ∨
        ∃ b, a2.store.get? d = some (.owned b) ∧ (R.setting src).typed b td = true) ∧
      ∀ root ver held, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
        a1.store.get? (.binding act root) = some held →
        (R.setting src).refValid a1.history (.binding act root) = true →
        (R.setting src).refValid a2.history (.binding act root) = true →
        ∀ z, LiesAlong held z → a2.store.get? d = a1.store.get? d ∨ (d.covers z = true → d = z) := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, fn, actual, waits, dest, writes, next,
    sent, value, values, last, within, row, rfl, rfl, given, wrote, arguments, leaves, same, name⟩ := host
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨_, acts, well, _⟩ := call_continues know h.accepts into state
  obtain ⟨sig, _, _, targets, declared, passed, fit, _⟩ := id given
  obtain ⟨sigName, whole⟩ := host_signature h free reach row state declared
  rw [name] at whole
  obtain ⟨e, he, region, inRow, writing, _, exactPlace⟩ := written_region (wellFormed_iff.mp well)
    (ClauseReads.continuation_formed know.formed into state) arguments written
  have target := exactPlace (whole _ inRow)
  have key : e.name ∈ ((R.setting src).rowWrites sig.fn).map (·.1) := by
    rw [sigName, name]
    exact List.mem_map.mpr ⟨_, inRow, rfl⟩
  have distinct := (List.nodup_cons.mp arguments.2.1).2
  have listed : d ∈ writes := host_listed passed distinct he key target
  obtain ⟨rty, td, refers, typedAt, among⟩ := host_listed_typed passed.2.2.2.1 distinct he key target
  have before_ := same d (host_off_hole h free reach row listed)
  have copied : a2.store.get? d = last.store.get? d := leaves.2 _ _ _ _ into state v admits covers _ written
  refine ⟨e.held, e.ty, rty, td, writing, refers, typedAt, ?_, ?_, ?_⟩
  · obtain ⟨u, filled⟩ := host_filled h free reach row listed
    unfold ownedAt
    rw [before_, filled]
    rfl
  · rcases host_put h free ex within row wrote listed with kept | ⟨u, hu, got⟩
    · exact .inl (copied.trans (kept.trans before_.symm))
    rw [← passed.2.2.2.2] at hu
    have pair : (d, u) ∈ ((targets.map Prod.fst).map id).zip values := by rw [List.map_id]; exact hu
    obtain ⟨p', ty, b, hit, equal, typed⟩ := host_pair_typed fit pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    have apart := host_apart h free reach row
    rw [← passed.2.2.2.2] at apart
    obtain rfl := listed_once apart among (List.of_mem_zip hit).1
    exact .inr ⟨b, copied.trans got, typed⟩
  intro root ver held mem place holds valid1 valid2 z along
  have targeted : held.targets = some (heldPlaces held) := by
    rcases along with ⟨z, hz, _⟩ | ⟨base, es, ks, rfl, _⟩
    · exact held_targets (h := held) (List.mem_append_left _ hz)
    · rfl
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) acts
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds
      targeted valid1).1
  have still : refValid last.trace (.binding act root) = true := by
    rw [← (h.validity last.trace _).1, ← leaves.1]
    exact valid2
  exact (host_outcome h free ex within row given wrote atRoot still targeted listed).imp
    (fun kept => copied.trans (kept.trans before_.symm)) (fun put => put.2 z along)

/-- The same beside one reference of the caller that is valid before and after the call. -/
theorem host_written_place (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    {label : String} {d : Place}
    (written : (label, d) ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) :
    ∃ arg t rty td, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d ∧
      (R.setting src).referent t = some rty ∧ (d, td) ∈ arg.typedPlaces rty ∧ (ownedAt a1.store d).isSome = true ∧
      ∀ z, LiesAlong held z → a2.store.get? d = a1.store.get? d ∨
        (d.covers z = true → d = z) ∧ ∃ b, a2.store.get? d = some (.owned b) ∧ (R.setting src).typed b td = true := by
  obtain ⟨arg, t, rty, td, writing, refers, typed, there, puts, safe⟩ :=
    host_write h know free ex into state taken admits covers host written
  refine ⟨arg, t, rty, td, writing, refers, typed, there, fun z along => ?_⟩
  rcases puts with kept | put
  · exact .inl kept
  exact (safe root ver held mem place holds valid1 valid2 z along).imp_right fun off => ⟨off, put⟩

open DescribeProof.ReferencesSelect

/-- A write below a container by a step of its type misses every
layout word of that container. -/
theorem led_beside_word {σ : StateSetting} (laws : StateLaws σ) {s : Store}
    {p d : Place} {ty el : σ.Ty} {a : Owned} {z : Int} {word : Path}
    (element : (σ.element ty).isSome = true) (hw : word ∈ layoutPaths σ ty a (.slot z))
    (ne : d ≠ p) (led : LedFrom σ s p ty d el) : d.overlaps (p.below word) = false := by
  obtain ⟨r, rfl, steps⟩ := led
  rcases leads_first steps with ⟨rfl, _⟩ | ⟨t, u, mid, rfl, first, _⟩
  · exact absurd (by simp [Place.below]) ne
  have apart := StateProof.Writes.pathsApart_iff.mp (apart_below u (typeStep_word laws first element hw))
  apply ov_overlaps_false
  intro _
  exact ⟨fun pre => apart.1 ((List.prefix_append_right_inj p.path).mp pre),
    fun pre => apart.2 ((List.prefix_append_right_inj p.path).mp pre)⟩

/-- Separate an enclosing write, whose value the history protects,
from writes to proper parts, whose paths avoid the layout. -/
theorem returned_word {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (returned : CallReturned σ st info v a b params result)
    {p : Place} {ty : σ.Ty} {c d : Owned} {z : Int} {word : Path}
    (left : ownedAt a.store p = some c) (right : ownedAt b.store p = some d)
    (element : (σ.element ty).isSome = true) (hw : word ∈ layoutPaths σ ty c (.slot z))
    (kept : ∀ x ∈ callPlaces σ st info v a.store, x.2.covers p = true → b.store.get? x.2 = a.store.get? x.2)
    (parts : ∀ x ∈ callPlaces σ st info v a.store, p.covers x.2 = true → x.2 ≠ p →
      ∃ el, LedFrom σ a.store p ty x.2 el) : c.at? word = d.at? word := by
  have same : b.store.get? (p.below word) = a.store.get? (p.below word) := by
    by_cases hit : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers p = true
    · obtain ⟨x, hx, over⟩ := hit
      exact get_below (kept x hx over) (ov_covers_trans over (ov_covers_below _ _))
    refine held_unwritten returned fun x hx => ?_
    by_cases below : p.covers x.2 = true
    · have ne : x.2 ≠ p := fun eq => hit ⟨x, hx, by rw [eq]; exact ov_covers_refl _⟩
      obtain ⟨_, led⟩ := parts x hx below ne
      exact led_beside_word laws element hw ne led
    · have off : x.2.overlaps p = false := by
        simp [Place.overlaps, below, show x.2.covers p ≠ true from fun eq => hit ⟨x, hx, eq⟩]
      exact ov_apart_of_covers off (ov_covers_refl _) (ov_covers_below _ _)
  have eq : ownedAt a.store (p.below word) = ownedAt b.store (p.below word) := by
    unfold ownedAt
    rw [same]
  unfold Place.below at eq
  rwa [StateProof.ownedAt_suffix, StateProof.ownedAt_suffix, left, right, Option.bind_some, Option.bind_some] at eq

/-- For a whole host write only the type paths to proper parts
remain to be supplied by the caller. The trace handles every enclosing
write, including an omitted write in a partial host answer. -/
theorem host_target (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    (parts : ∀ base el path a r tp, WalkOrigin (st.applyAll before) v tg base el path →
      path ≠ [] → AboveAnchor held (base.below r) → ownedAt a1.store base = some a →
      walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v (st.applyAll before))) a el path = some (r, tp) →
      ∀ u t, TypeLeads (R.setting src) (tagsIn a) el u t → u <+: r → u ≠ r →
      ((R.setting src).element t).isSome = true →
      ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        (base.below u).covers x.2 = true → x.2 ≠ base.below u →
        ∃ e, LedFrom (R.setting src) a1.store (base.below u) t x.2 e)
    (tables : tg.entriesLength = true → TablesKept a1.store a2.store held)
    (selected : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  refine heads.target_with_tables h.laws (host_present h know free ex into state taken admits covers returned
    mem place holds valid1 valid2 host) ?_ tables selected
  intro base a b el tp path r origin nonempty anchor here there along walk u t c d z k leads left right element slot pre
  have strict : u ≠ r := by
    have le := pre.length_le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    intro eq
    rw [eq] at le
    omega
  have initial : u <+: r := (List.prefix_append _ _).trans pre
  have same := heads.above along here there u initial strict
  obtain ⟨d', at_, tag, count⟩ := headIn_some same left
  have eq := Option.some.inj (at_.symm.trans right)
  subst d'
  have left' : ownedAt a1.store (base.below u) = some c := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, here, Option.bind_some, left]
  have right' : ownedAt a2.store (base.below u) = some d := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, there, Option.bind_some, right]
  suffices sameSlot : (R.setting src).slot t c z = (R.setting src).slot t d z from sameSlot.symm.trans slot
  refine (h.laws.layout_stable t c d (.slot z) tag.symm count.symm ?_).2
  intro word hw
  refine returned_word h.laws returned left' right' element hw ?_
    (parts base el path a r tp origin nonempty anchor here walk u t leads initial strict element)
  rintro ⟨label, w'⟩ written over
  have above : (base.below u).covers (base.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj base.path).mpr initial⟩
  obtain ⟨_, _, _, _, _, _, _, _, outcome⟩ :=
    host_written_place h know free ex into state taken admits covers mem place holds valid1 valid2 host written
  rcases outcome _ along with same | ⟨safe, _⟩
  · exact same
  have eq := safe (ov_covers_trans over above)
  exfalso
  have rev : (base.below r).covers (base.below u) = true := by rw [← eq]; exact over
  exact strict (List.append_cancel_left (congrArg Place.path (covers_antisymm above rev)))

open DescribeProof.HeldReferences

theorem WalkStart.typed {σ : StateSetting} {idx : String → Option Int} {ty : σ.Ty}
    {parent : Held} {full tail : SPath} {p : Place} {el : σ.Ty}
    (start : WalkStart σ idx ty parent full p el tail) (ne : tail ≠ []) :
    full ≠ [] ∧ (p, el) ∈ parent.typedPlaces ty := by
  cases start with
  | ref => exact ⟨ne, List.mem_cons_self⟩
  | range b es ks i rest z el p _ _ element at_ =>
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    simp only [Held.typedPlaces, element, Option.toList_some, List.flatMap_singleton]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? at_, rfl⟩

/-- A nonempty walk above the reference starts in the aligned set
or at a descriptor word. -/
def WalkPlaced {σ : StateSetting} (st : State σ) (v : SValuation) (s : Store)
    (A : Place → σ.Ty → Prop) (tg : RefTarget) (held : Held) : Prop :=
  ∀ {base el path r}, WalkOrigin st v tg base el path → path ≠ [] → AboveAnchor held (base.below r) →
    DescribeProof.HeldReferences.Placed σ s A (base, el)

theorem walkPlaced_of_settled {σ : StateSetting} {st : State σ} {v : SValuation}
    {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget} {held : Held} {ty : σ.Ty} (settled : DescribeProof.HeldReferences.Settled σ st v s A tg held ty) :
    WalkPlaced st v s A tg held := by
  intro base el path r origin ne anchor
  obtain ⟨baseTy, parent, full, source, start⟩ := origin
  obtain ⟨nonempty, member⟩ := start.typed ne
  obtain ⟨x, hx, above⟩ := anchor
  have anchored := ov_covers_trans (ov_covers_below base r) above
  cases source with
  | root p ver _ _ hp hr _ ht hb =>
    exact settled.base nonempty p ver _ _ hp hr ht hb _ member ⟨x, hx, anchored⟩
  | element par _ _ _ hc ht hg =>
    exact settled.source par _ _ _ hc ht hg _ member ⟨x, hx, anchored⟩

/-- Steps lead from the aligned places to each storage a settled target's walk
passes, where the walk starts in no constant. It does not start at a descriptor word,
since a word's type has no elements. -/
theorem settled_container {σ : StateSetting} {st : State σ} {v : SValuation}
    {s : Store} {A : Place → σ.Ty → Prop}
    {tg : RefTarget} {held : Held} (settled : WalkPlaced st v s A tg held)
    {base : Place} {el : σ.Ty} {path : SPath} {a : Owned} {r : Path}
    (origin : WalkOrigin st v tg base el path) (ne : path ≠ []) (anchor : AboveAnchor held (base.below r))
    (here : ownedAt s base = some a) {u : Path} {t : σ.Ty} (leads : TypeLeads σ (tagsIn a) el u t)
    (element : (σ.element t).isSome = true) : Reached σ s A (base.below u) t ∨ base.root.isConstant = true := by
  have placed := settled origin ne anchor
  rcases placed with atBase | word
  · rw [← tagsAt_owned here] at leads
    exact .inl ⟨base, el, atBase, u, rfl, leads⟩
  · refine word.type.elim .inr fun type => ?_
    exfalso
    rcases leads_first leads with ⟨_, same⟩ | ⟨_, _, _, _, step, _⟩
    · subst same
      obtain ⟨e, slot⟩ := Option.isSome_iff_exists.mp element
      exact type.whole none _ _ (.slot 0 e slot)
    · exact type.whole _ _ _ step

/-- A proper part reached by a write rules out a descriptor word
at the start of the walk. Both paths then belong to one aligned set. -/
theorem settled_below {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {v : SValuation}
    {s : Store} {A : Place → σ.Ty → Prop} (aligned : Aligned σ s A)
    {tg : RefTarget} {held : Held} (settled : WalkPlaced st v s A tg held)
    {base : Place} {el : σ.Ty} {path : SPath} {a : Owned} {r : Path}
    (origin : WalkOrigin st v tg base el path) (ne : path ≠ []) (anchor : AboveAnchor held (base.below r))
    (here : ownedAt s base = some a) {u : Path} {t : σ.Ty} (leads : TypeLeads σ (tagsIn a) el u t)
    {d : Place} {td : σ.Ty} (written : Reached σ s A d td) (over : (base.below u).covers d = true) :
    LedFrom σ s (base.below u) t d td := by
  have placed := settled origin ne anchor
  have covers := ov_covers_trans (ov_covers_below base u) over
  rcases placed with atBase | word
  · rw [← tagsAt_owned here] at leads
    exact ledFrom_split laws (show LedFrom σ s base el (base.below u) t from ⟨u, rfl, leads⟩)
      (aligned_leads laws aligned atBase written covers) over
  · exact absurd covers (Bool.eq_false_iff.mp (word.beside d td written))

/-- **A host call keeps the target of a caller's reference that is still valid.** Each
place a written argument names is in the aligned set (`written`). -/
theorem host_settled_target (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 { a2 with history := view } params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    (settled : WalkPlaced (st.applyAll before) v a1.store A tg held)
    (tables : tg.entriesLength = true → TablesKept a1.store a2.store held)
    (hit : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  refine host_target h know free ex into state taken admits covers returned mem place holds valid1 valid2
    host heads ?_ tables hit
  intro base el path a r tp origin ne anchor here _ u t leads _ _ _ x hx over _
  obtain ⟨label, d⟩ := x
  obtain ⟨arg, t', rty, td, writes, refers, listed, _⟩ :=
    host_written_place h know free ex into state taken admits covers mem place holds valid1 valid2 host hx
  exact ⟨td, settled_below h.laws aligned settled origin ne anchor here leads
    ⟨d, td, written arg t' rty refers d writes d td listed, ledFrom_self _ _ _⟩ over⟩

end Kernel.WaysKept
