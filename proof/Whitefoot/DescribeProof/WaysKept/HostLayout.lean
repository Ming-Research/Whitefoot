import Whitefoot.DescribeProof.HeldReferences.Alive
import Whitefoot.DescribeProof.WaysKept.HostTargets

/-!
# Host outcomes and ancestors of a surviving reference [HOST-2]

The declaration lists whole parameters. A surviving reference rules
out production at a strict ancestor. Every other produced place is
apart from that parameter, so even the words below it stay unchanged.
-/

namespace Kernel.WaysKept

open SerialMemberCalls DescribeProof Others ReadyArrivalsProof

private theorem puts_unchanged {pairs : List (Place × Held)} {a b : Store} {p : Place}
    (puts : Puts a pairs b) (off : ∀ x ∈ pairs, x.1.overlaps p = false) :
    b.get? p = a.get? p := by
  induction pairs generalizing a with
  | nil =>
    obtain rfl := puts
    rfl
  | cons x xs ih =>
    obtain ⟨u, _, put, rest⟩ := puts
    exact (ih rest fun y hy => off y (List.mem_cons_of_mem _ hy)).trans
      (StateProof.get?_put_apart put (off x List.mem_cons_self))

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

theorem host_ancestor (h : DescribePremises w permits src env start received)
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
    {p q : Place} (listed : p ∈ writes) (along : LiesAlong held q)
    (above : p.covers q = true) (ne : p ≠ q) : last.store.get? p = store.get? p := by
  have protectedPlace : ∃ z, p.covers z = true ∧
      ((z ∈ heldPlaces held ∧ p ≠ z) ∨ z ∈ held.support.places) := by
    rcases along with ⟨z, mem, over⟩ | ⟨b, es, ks, rfl, over⟩
    · refine ⟨z, ov_covers_trans above over, .inl ⟨mem, ?_⟩⟩
      rintro rfl
      exact ne (covers_antisymm above over)
    · exact ⟨b.toPlace, ov_covers_trans above over, .inr (List.mem_append_left _ List.mem_cons_self)⟩
  obtain ⟨z, over, hz⟩ := protectedPlace
  have targets := held_targets (h := held) (z := z)
    (List.mem_append.mpr (hz.imp_left fun h => h.1))
  obtain ⟨before, same, wrote, spares⟩ := host_production h free ex within row given ok root valid targets
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨owned, run⟩ := owned_reached h free reach
  have red : strand.redirect = [] :=
    ((reached_strands owned.1 owned.2.2.1).2.2 strand (List.mem_of_find?_eq_some row.running)).redirect
  have apart : writes.Pairwise fun a b => a.overlaps b = false := by
    obtain ⟨going, y, found, _, idle, mode, rest, stack⟩ := id row.ready
    have equal : y = strand := Option.some.inj (found.symm.trans row.running)
    subst y
    exact HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := args)
      (waits := waits) (n := next) (evs := events) (store := store)
      (Q := fun _ _ _ _ _ => writes.Pairwise fun a b => a.overlaps b = false)
      (fun _ _ call => call.apart) owned run ⟨reach, going, found, idle, mode, rest, stack⟩ stack row.row
  refine (puts_unchanged wrote.puts ?_).trans (same p listed)
  intro pair hx
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).1
  rw [Strand.reached_nil red] at eq
  refine listed_apart apart (eq ▸ hd) listed fun samePlace => spares z p over hz pair hx ?_
  rw [samePlace]
  exact ov_covers_refl _

open DescribeProof.Formed StateProof.Extend

/-- A declared write above the selected place copies the unchanged
ancestor from the end of production into the caller's store. -/
theorem host_written (h : DescribePremises w permits src env start received)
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
    {d z : Place} (along : LiesAlong held z) (above : d.covers z = true) (ne : d ≠ z)
    {label : String} (written : (label, d) ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store) :
    a2.store.get? d = a1.store.get? d := by
  have refers : held.targets = some (heldPlaces held) := by
    rcases along with ⟨z, hz, _⟩ | ⟨base, es, ks, rfl, _⟩
    · exact held_targets (h := held) (List.mem_append_left _ hz)
    · rfl
  obtain ⟨now, prior, made, earlier, g, strand, store, events, fn, actual, waits, dest, writes, next,
    sent, value, values, last, within, row, rfl, rfl, given, wrote, arguments, leaves, same, name⟩ := host
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨_, acts, well, _⟩ := call_continues know h.accepts into state
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) acts
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds
      refers valid1).1
  have still : refValid last.trace (.binding act root) = true := by
    rw [← (h.validity last.trace _).1, ← leaves.1]
    exact valid2
  obtain ⟨sig, _, _, _, declared, passed, _⟩ := id given
  obtain ⟨sigName, whole⟩ := host_signature h free reach row state declared
  rw [name] at whole
  obtain ⟨e, he, key, target⟩ := written_whole (wellFormed_iff.mp well)
    (ClauseReads.continuation_formed know.formed into state) arguments whole written
  have listed : d ∈ writes := host_listed passed (List.nodup_cons.mp arguments.2.1).2 he
    (by rw [sigName, name]; exact key) target
  exact (leaves.2 _ _ _ _ into state v admits covers _ written).trans
    ((host_ancestor h free ex within row given wrote atRoot still listed along above ne).trans
      (same d (host_off_hole h free reach row listed)).symm)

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
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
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
    (selected : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  refine heads.target_from (host_present h know free ex into state taken admits covers returned
    mem place holds valid1 valid2 host) ?_ selected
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
  refine host_written h know free ex into state taken admits covers mem place holds valid1 valid2 host
    along (ov_covers_trans over above) ?_ written
  intro eq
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

/-- A proper part reached by a write rules out a descriptor word
at the start of the walk. Both paths then belong to one aligned set. -/
theorem settled_below {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {v : SValuation}
    {s : Store} {A : Place → σ.Ty → Prop} (aligned : Aligned σ s A)
    {tg : RefTarget} {held : Held} {ty : σ.Ty} (settled : DescribeProof.HeldReferences.Settled σ st v s A tg held ty)
    {base : Place} {el : σ.Ty} {path : SPath} {a : Owned} {r : Path}
    (origin : WalkOrigin st v tg base el path) (ne : path ≠ []) (anchor : AboveAnchor held (base.below r))
    (here : ownedAt s base = some a) {u : Path} {t : σ.Ty} (leads : TypeLeads σ (tagsIn a) el u t)
    {d : Place} {td : σ.Ty} (written : Reached σ s A d td) (over : (base.below u).covers d = true) :
    LedFrom σ s (base.below u) t d td := by
  obtain ⟨baseTy, parent, full, source, start⟩ := origin
  obtain ⟨nonempty, member⟩ := start.typed ne
  obtain ⟨x, hx, above⟩ := anchor
  have anchored := ov_covers_trans (ov_covers_below base r) above
  have placed : DescribeProof.HeldReferences.Placed σ s A (base, el) := by
    cases source with
    | root p ver ty parent hp hr _ ht hb =>
      exact settled.base nonempty p ver ty parent hp hr ht hb _ member ⟨x, hx, anchored⟩
    | element par way ty g hc ht hg =>
      exact settled.source par way ty g hc ht hg _ member ⟨x, hx, anchored⟩
  have covers := ov_covers_trans (ov_covers_below base u) over
  rcases placed with atBase | word
  · rw [← tagsAt_owned here] at leads
    exact ledFrom_split laws (show LedFrom σ s base el (base.below u) t from ⟨u, rfl, leads⟩)
      (aligned_leads laws aligned atBase written covers) over
  · exact absurd covers (Bool.eq_false_iff.mp (word d td written))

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
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (host : HostReturn R src ms s act p q a a1 a2 args (st.applyAll before) info v)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    {A : Place → (R.setting src).Ty → Prop} (aligned : Aligned (R.setting src) a1.store A)
    (settled : DescribeProof.HeldReferences.Settled (R.setting src) (st.applyAll before) v a1.store A tg held ty)
    (written : ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      ∃ td, Reached (R.setting src) a1.store A x.2 td) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  refine host_target h know free ex into state taken admits covers returned mem place holds valid1 valid2
    host heads ?_ settled.at_
  intro base el path a r tp origin ne anchor here _ u t leads _ _ _ x hx over _
  obtain ⟨td, reached⟩ := written x hx
  exact ⟨td, settled_below h.laws aligned settled origin ne anchor here leads reached over⟩

end Kernel.WaysKept
