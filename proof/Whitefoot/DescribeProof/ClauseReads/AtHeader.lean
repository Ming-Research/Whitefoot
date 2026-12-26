import Whitefoot.DescribeProof.ClauseReads.AtState
import Whitefoot.DescribeProof.ClauseReads.HeaderReads
import Whitefoot.DescribeProof.ClauseReads.RootsHeld

/-!
# What a loop's invariants read is ready at its header (part L8)

A loop's invariants are read in three states [STATE-5]: the one the header gives
the names in scope, and the one each batch is derived in, on entering the loop
and for a further iteration. The roots they read are live in the state of the
edge that comes there (`UsesLive`), the header's input. This file carries that
to the three (`batch_ready`, `header_ready`).

- `Arrived` is what the header's formation gives of the input beside the
  entering state: the nodes, the roots with their types, and the version of
  each reference the loop does not bind again (`HeaderInfo.keptBy`).
- A reference the loop binds again selects at the header the target its summary
  selects (`summary_selected`), and any other the target it selects in the input
  (`Selecting`, `selected_move`).
- The counter names another root in each state, of an integer's type
  (`HeaderInfo.binderOwn`), so no invariant reads through it.
-/

namespace Kernel
namespace ClauseReads

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderBinder
open DescribeProof.RootsLive (read_named)
open StateProof.HeaderInvariants (clauseNames withBinder_rootVer withBinder_tyOf withBinder_name withBinder_names
  binder_cases point_lookup root_typed formed_names)

variable {σ : StateSetting}

/-! ## Moving what is known of a root from one state to another -/

/-- A root live in one state is live in another that has it, where it does, at
the type it has there. -/
theorem live_move {A B : State σ} {a : ArrivalAt σ} {r : String} {through : Bool} (live : RootLive σ A a r through)
    (types : ∀ ver ty, B.rootVer r = some ver → B.tyOf ver = some ty →
      ∃ k, A.rootVer r = some k ∧ A.tyOf k = some ty)
    (there : through = true → ∃ ver ty, B.rootVer r = some ver ∧ B.tyOf ver = some ty) :
    RootLive σ B a r through := by
  obtain ⟨p, hd, hp, hg, owned, read⟩ := live
  refine ⟨p, hd, hp, hg, fun ver ty hv ht noRef => ?_, fun ht => ?_⟩
  · obtain ⟨k, hk, hkt⟩ := types ver ty hv ht
    exact owned k ty hk hkt noRef
  · obtain ⟨valid, counted, k, ty, rty, hk, hkt, referent, place⟩ := read ht
    obtain ⟨ver, ty', hv, hvt⟩ := there ht
    obtain ⟨k', hk', hkt'⟩ := types ver ty' hv hvt
    have e : k = k' := Option.some.inj (hk.symm.trans hk')
    subst e
    have e : ty = ty' := Option.some.inj (hkt.symm.trans hkt')
    subst e
    exact ⟨valid, counted, ver, ty, rty, hv, hvt, referent, place⟩

/-- The uses of invariants judged in one state are uses in another that gives
each name they read the type it has there. -/
theorem uses_move {A B : State σ} {ss : List Stated} (uses : UsesIn A ss)
    (names : ∀ s ∈ ss, ∀ x ∈ s.names, ∀ ty, Named A x ty → Named B x ty) : UsesIn B ss := by
  intro s hs
  refine ⟨fun u hu => ?_, (uses s hs).2⟩
  obtain ⟨plain, use, mem⟩ := (uses s hs).1 u hu
  refine ⟨plain, ⟨?_, fun sel => ?_⟩, mem⟩
  · rcases use.1 with ⟨ty, named⟩ | const
    · exact Or.inl ⟨ty, names s hs _ mem ty named⟩
    · exact Or.inr const
  · obtain ⟨ty, named, referent⟩ := use.2 sel
    exact ⟨ty, names s hs _ mem ty named, referent⟩

/-- Names whose roots hold values are read in the point frame. -/
theorem names_held {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ st a v) {xs : List String}
    (live : ∀ x ∈ xs, ∀ r, st.names.lookup x = some r → RootLive σ st a r false) :
    frameReads σ (pointFrame σ st v a) (st.valueReads xs) = true := by
  refine List.all_eq_true.2 fun t ht => ?_
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 ht
  rcases none_or_some (st.names.lookup x) with hn | ⟨r, hn⟩
  · simp [hn] at h
  rcases none_or_some (st.rootVer r) with hv | ⟨ver, hv⟩
  · simp [hn, hv] at h
  have e : t = .name x := by simpa [hn, hv] using h
  subst e
  obtain ⟨ty, hty⟩ := root_typed (wellFormed_iff.1 wf) hv
  obtain ⟨p, hp, _, hl⟩ := point_lookup covers hn hv hty
  obtain ⟨p', hd, hp', hg, _⟩ := live x hx r hn
  have e : p = p' := Option.some.inj (hp.symm.trans hp')
  subst e
  rw [hg] at hl
  exact holds_root rfl (Or.inl ⟨_, hl⟩)

/-- The reads of roots alone, which ask nothing of the targets selected. -/
theorem reads_held (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true) {ss : List Stated}
    (uses : UsesIn st ss)
    (live : ∀ s ∈ ss, ∀ u ∈ s.readUses, ∀ r, st.names.lookup u.root = some r →
      RootLive σ st a r u.selection.isSome) :
    frameReads σ (pointFrame σ st v a) (st.readsFor ss) = true := by
  refine held_at rfl uses fun u hu => ?_
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨plain, use, _⟩ := (uses s hs).1 u hu
  exact available_at laws counts wf covers stand plain use (live s hs u hu)

/-! ## The references of a state -/

/-- Each root of a state, at an arrival, that holds a valid reference whose
target the state reads selects the place the store holds in it: what
`ReferencesSelect` says of a run's arrivals. -/
def Selecting (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  ∀ r ver p h ty rty, st.rootVer r = some ver → st.formal? r = none → a.place r = some p →
    σ.refValid a.history p.root = true → a.store.get? p = some h → st.tyOf ver = some ty →
    σ.referent ty = some rty → st.readsTarget ver = true → st.placesKnown ver = true →
    SelectedSource σ st v a.store ver h rty

theorem known_of_named {st : State σ} {xs : List String} (known : st.namedPlacesKnown xs = true) {x r ver : String}
    (hx : x ∈ xs) (hn : st.names.lookup x = some r) (hv : st.rootVer r = some ver) {ty rty : σ.Ty}
    (ht : st.tyOf ver = some ty) (referent : σ.referent ty = some rty) : st.placesKnown ver = true := by
  have h := List.all_eq_true.1 known x hx
  simpa [hn, hv, ht, referent] using h

/-- The roots of an invariant statement's relation, live in the state it is read
in, are ready there. -/
theorem state_ready {st : State σ} {a : ArrivalAt σ} {v : SValuation} (selecting : Selecting st a v)
    {ss : List Stated} (uses : UsesIn st ss) (known : st.namedPlacesKnown (ss.flatMap Stated.readNames) = true)
    (live : UsesLive σ st a ss none) : RootsReady st a v ss := by
  refine ⟨fun s hs u hu r hn => ?_, fun s hs u hu _ r ver ty rty p h hn hv reads ht referent hp hg valid => ?_⟩
  · exact live s hs u hu ((uses s hs).1 u hu).1.1 (fun e => by cases e) r hn
  · refine selecting r ver p h ty rty hv (formal?_of_name hn) hp valid hg ht referent reads ?_
    exact known_of_named known (List.mem_flatMap.2 ⟨s, hs, read_named hu ((uses s hs).1 u hu).1.1⟩) hn hv ht referent

/-! ## The state a batch is derived in -/

theorem withBinder_nodes (st : State σ) (h : HeaderInfo) (root : Option String) :
    (st.withBinder h root).nodes = st.nodes := by
  unfold State.withBinder
  split <;> rfl

theorem withBinder_known (st : State σ) (h : HeaderInfo) (root : Option String) :
    (st.withBinder h root).known = st.known := by
  unfold State.withBinder
  split <;> rfl

theorem withBinder_wf {st : State σ} (wf : st.WellFormed = true) (h : HeaderInfo) {root : Option String}
    (hr : ∀ r, root = some r → st.formal? r = none) : (st.withBinder h root).WellFormed = true := by
  unfold State.withBinder
  cases h.counted with
  | none => cases root <;> exact wf
  | some b =>
    cases root with
    | none => exact wf
    | some r =>
      refine (bindName_wf (wellFormed_iff.1 wf) b.name fun e he hx => ?_).2.wellFormed
      have h1 := hr r rfl
      rw [Iterations.formal?_known wf] at h1
      exact lookup_ne_none st.known (x := r) (b := e.2) (by rw [← hx]; exact he) h1

/-- The root a batch's counter reads: one of the state, of a type with no
referent, which holds a value. -/
def CounterRoot (st : State σ) (a : ArrivalAt σ) (h : HeaderInfo) (root : Option String) : Prop :=
  ∀ b, h.counted = some b → ∃ r k ty, root = some r ∧ st.rootVer r = some k ∧ st.tyOf k = some ty ∧
    σ.referent ty = none ∧ RootLive σ st a r false

theorem withBinder_live {st : State σ} {a : ArrivalAt σ} {h : HeaderInfo} (root : Option String) {r : String}
    {through : Bool} (live : RootLive σ st a r through) : RootLive σ (st.withBinder h root) a r through := by
  unfold RootLive at live ⊢
  simp only [withBinder_rootVer, withBinder_tyOf]
  exact live

/-- The roots the invariants read are live in the state of a batch. -/
theorem batch_live {st : State σ} {h : HeaderInfo} {a : ArrivalAt σ} {root : Option String}
    (live : UsesLive σ st a h.stated (h.counted.map (·.name))) (uses : UsesIn (st.withBinder h root) h.stated)
    (counter : CounterRoot st a h root) :
    ∀ s ∈ h.stated, ∀ u ∈ s.readUses, ∀ r, (st.withBinder h root).names.lookup u.root = some r →
      RootLive σ (st.withBinder h root) a r u.selection.isSome := by
  intro s hs u hu r hn
  obtain ⟨plain, use, _⟩ := (uses s hs).1 u hu
  rcases binder_cases h u.root with hb | ⟨b, hc, e⟩
  · rw [withBinder_names st root hb] at hn
    refine withBinder_live root (live s hs u hu plain.1 (fun e => ?_) r hn)
    obtain ⟨b, hc, he⟩ := Option.map_eq_some_iff.1 e
    exact hb b hc he.symm
  · obtain ⟨r', k, ty, hr, hk, hkt, noRef, alive⟩ := counter b hc
    subst hr
    rw [e, withBinder_name st hc] at hn
    have e' : r' = r := Option.some.inj hn
    subst e'
    cases sel : u.selection.isSome with
    | false => exact withBinder_live _ alive
    | true =>
      obtain ⟨ty', ⟨r2, k2, h1, h2, h3⟩, href⟩ := use.2 sel
      rw [e, withBinder_name st hc] at h1
      have e2 : r' = r2 := Option.some.inj h1
      subst e2
      rw [withBinder_rootVer, hk] at h2
      have e3 : k = k2 := Option.some.inj h2
      subst e3
      rw [withBinder_tyOf, hkt] at h3
      have e4 : ty = ty' := Option.some.inj h3
      subst e4
      rw [noRef] at href
      cases href

/-- The roots the invariants read are ready in the state of a batch. -/
theorem batch_ready {st : State σ} (wf : st.WellFormed = true) {h : HeaderInfo} {a : ArrivalAt σ} {v : SValuation}
    {root : Option String} (formal : ∀ r, root = some r → st.formal? r = none) (selecting : Selecting st a v)
    (known : st.namedPlacesKnown (h.stated.flatMap Stated.readNames) = true)
    (live : UsesLive σ st a h.stated (h.counted.map (·.name))) (uses : UsesIn (st.withBinder h root) h.stated)
    (counter : CounterRoot st a h root) : RootsReady (st.withBinder h root) a v h.stated := by
  refine ⟨batch_live live uses counter,
    fun s hs u hu _ r ver ty rty p hd hn hv reads ht referent hp hg valid => ?_⟩
  have wB := withBinder_wf wf h formal
  have mem := List.mem_flatMap.2 ⟨s, hs, read_named hu ((uses s hs).1 u hu).1.1⟩
  rw [withBinder_rootVer] at hv
  rw [withBinder_tyOf] at ht
  have sub : ∀ n ∈ st.nodes, n ∈ (st.withBinder h root).nodes := by
    rw [withBinder_nodes]
    exact fun _ h => h
  have has := has_of_tyOf ht
  rcases binder_cases h u.root with hb | ⟨b, hc, e⟩
  · rw [withBinder_names st root hb] at hn
    refine selected_move wf wf wB (fun _ h => h) sub rfl (withBinder_known st h root) (fun _ _ => rfl) rfl rfl has
      (fun t _ k kty hk hkt => ⟨k, (withBinder_rootVer st h root _).trans hk,
        (withBinder_tyOf st h root _).trans hkt⟩) ?_
    refine selecting r ver p hd ty rty hv (formal?_of_name hn) hp valid hg ht referent ?_ ?_
    · rw [← readsTarget_in wf wB sub has]
      exact reads
    · exact known_of_named known mem hn hv ht referent
  · exfalso
    obtain ⟨r', k, ty', hr, hk, hkt, noRef, _⟩ := counter b hc
    subst hr
    rw [e, withBinder_name st hc] at hn
    have e' : r' = r := Option.some.inj hn
    subst e'
    have e2 : k = ver := Option.some.inj (hk.symm.trans hv)
    subst e2
    have e3 : ty' = ty := Option.some.inj (hkt.symm.trans ht)
    subst e3
    rw [noRef] at referent
    cases referent

/-! ## The header's input beside the entering state -/

/-- What a header's formation gives of an input: the entering state's nodes and
known formals, each of its roots at its type, the roots of the names the
invariants read, and the version of each reference the loop neither overlays
nor summarizes, whose targets lie at roots the entering state has. -/
structure Arrived (entering input : State σ) (h : HeaderInfo) : Prop where
  wE : entering.WellFormed = true
  wI : input.WellFormed = true
  sub : ∀ n ∈ entering.nodes, n ∈ input.nodes
  known : input.known = entering.known
  names : ∀ y ∈ clauseNames h, (∀ b, h.counted = some b → y ≠ b.name) →
    input.names.lookup y = entering.names.lookup y
  typed : ∀ r ev ty, entering.rootVer r = some ev → entering.tyOf ev = some ty →
    ∃ iv, input.rootVer r = some iv ∧ input.tyOf iv = some ty
  kept : ∀ r ev ty, entering.rootVer r = some ev → entering.tyOf ev = some ty → (σ.referent ty).isSome = true →
    h.summaries.any (·.1 == r) = false → r ∉ h.overlayRoots → input.rootVer r = some ev ∧
      ∀ t ∈ entering.targetsOf entering.nodes.length ev, ∀ k, input.rootVer t.root = some k →
        ∃ e, entering.rootVer t.root = some e

theorem Arrived.self {st : State σ} (wf : st.WellFormed = true) (h : HeaderInfo) : Arrived st st h :=
  ⟨wf, wf, fun _ h => h, rfl, fun _ _ _ => rfl, fun _ ev _ h1 h2 => ⟨ev, h1, h2⟩,
    fun _ _ _ h1 _ _ _ _ => ⟨h1, fun _ _ k hk => ⟨k, hk⟩⟩⟩

theorem Arrived.next (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (wE : entering.WellFormed = true) (wI : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (mem : input ∈ nexts) (kept : h.keptBy entering input = true) : Arrived entering input h := by
  unfold HeaderInfo.keptBy at kept
  rw [Bool.and_eq_true] at kept
  refine ⟨wE, wI, fun n hn => ?_, (Iterations.headerParts_of laws formed).known input mem,
    ((formed_names formed).2 input mem).2, fun r ev ty h1 h2 => ?_, fun r ev ty h1 h2 href hs ho => ?_⟩
  · have one := List.all_eq_true.1 kept.1 n hn
    rcases none_or_some (input.node? n.name) with e | ⟨m, e⟩
    · simp [e] at one
    · simp only [e, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at one
      obtain ⟨hm, hname⟩ := node?_mem e
      have ht := laws.same_ty _ _ one.2
      obtain ⟨nm, nk, nt⟩ := n
      obtain ⟨mm, mk', mt⟩ := m
      have e1 : mm = nm := hname
      have e2 : mk' = nk := one.1
      have e3 : mt = nt := ht
      subst e1
      subst e2
      subst e3
      exact hm
  · obtain ⟨ver, t1, t2, h3, h4, h5, h6⟩ :=
      (HeaderSummary.headerFormed_of formed).incoming input mem r ev (mem_of_lookup _ h1)
    have e : ty = t1 := Option.some.inj (h2.symm.trans h4)
    subst e
    exact ⟨ver, h3, by rw [laws.same_ty _ _ h6]; exact h5⟩
  · have one := List.all_eq_true.1 kept.2 (r, ev) (mem_of_lookup _ h1)
    have ho' : h.overlayRoots.contains r = false := by simpa using ho
    have hr : (σ.referent ty).isNone = false := by
      cases hh : σ.referent ty with
      | none =>
        rw [hh] at href
        cases href
      | some _ => rfl
    dsimp only at one
    simp only [h2, Option.bind_some, hr, hs, ho', Bool.false_or, Bool.and_eq_true] at one
    refine ⟨beq_iff_eq.1 one.1, fun t ht k hk => ?_⟩
    have two := List.all_eq_true.1 one.2 t ht
    rw [hk] at two
    exact Option.isSome_iff_exists.1 two

/-! ## The state the header gives -/

/-- A name the invariants read, no counter's, whose root the header's state has
a version of: its root is another than the counter's, and the versions there, in
the entering state and in the input have one type. -/
theorem header_name (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {H : State σ} (A : Arrived entering input h) (formed : h.formedIn entering nexts = true)
    (S : HeaderReads entering h nexts H) (own : h.binderOwn entering (clauseNames h) = true) {y r : String}
    (hy : y ∈ clauseNames h) (hb : ∀ b, h.counted = some b → y ≠ b.name) (hn : H.names.lookup y = some r) :
    entering.names.lookup y = some r ∧ input.names.lookup y = some r ∧ (∀ b, h.counted = some b → r ≠ b.root) ∧
      ∀ ver ty, H.rootVer r = some ver → H.tyOf ver = some ty →
        (headerSummaries entering h).rootVer r = some ver ∧ (headerSummaries entering h).tyOf ver = some ty ∧
          ∃ ev iv, entering.rootVer r = some ev ∧ entering.tyOf ev = some ty ∧ input.rootVer r = some iv ∧
            input.tyOf iv = some ty := by
  have hE := (S.names y hb).symm.trans hn
  have apart : ∀ b, h.counted = some b → r ≠ b.root := by
    intro b hc e
    unfold HeaderInfo.binderOwn at own
    rw [hc, Option.all_some, Bool.and_eq_true] at own
    have one := List.all_eq_true.1 own.1 y hy
    rw [hE, e] at one
    simp [hb b hc] at one
  refine ⟨hE, (A.names y hy hb).trans hE, apart, fun ver ty hv ht => ?_⟩
  have hS := (S.roots r apart).symm.trans hv
  obtain ⟨ev, ty', h1, h2, h3⟩ := summary_root laws A.wE formed hS
  have e : ty' = ty :=
    Option.some.inj (((tyOf_cases S.wfs S.wf S.sub (Or.inl (has_of_tyOf h3))).trans h3).symm.trans ht)
  subst e
  obtain ⟨iv, h4, h5⟩ := A.typed _ _ _ h1 h2
  exact ⟨hS, h3, ev, iv, h1, h2, h4, h5⟩

/-- The type of the counter's version at the header has no referent. -/
theorem counter_plain {entering : State σ} (wE : entering.WellFormed = true) {h : HeaderInfo}
    {nexts : List (State σ)} (own : h.binderOwn entering (clauseNames h) = true) {b : Counted}
    (hc : h.counted = some b) {rl ru vl vu : String} {tl : σ.Ty}
    (cok : CountedOk entering nexts h b rl ru vl vu tl) : σ.referent tl = none := by
  unfold HeaderInfo.binderOwn at own
  rw [hc, Option.all_some, Bool.and_eq_true] at own
  have one := own.2
  rw [cok.nameLower, Option.bind_some, type_of_version (wellFormed_iff.1 wE) cok.verLower cok.tyLower,
    Option.bind_some] at one
  exact Option.isNone_iff_eq_none.1 one

/-- Each name the invariants read has in the state of a batch the type the
header's state gives it. -/
theorem batch_uses (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {H : State σ} (A : Arrived entering input h) (formed : h.formedIn entering nexts = true)
    (S : HeaderReads entering h nexts H) (own : h.binderOwn entering (clauseNames h) = true)
    (uses : UsesIn H h.stated) {root : Option String}
    (counter : ∀ b, h.counted = some b → ∀ rl ru vl vu tl, CountedOk entering nexts h b rl ru vl vu tl →
      ∃ r k, root = some r ∧ input.rootVer r = some k ∧ input.tyOf k = some tl) :
    UsesIn (input.withBinder h root) h.stated := by
  refine uses_move uses fun s hs x hx ty named => ?_
  obtain ⟨r, ver, hn, hv, ht⟩ := named
  have mem : x ∈ clauseNames h := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, hx⟩)
  rcases binder_cases h x with hb | ⟨b, hc, e⟩
  · obtain ⟨_, hI, _, types⟩ := header_name laws A formed S own mem hb hn
    obtain ⟨_, _, _, iv, _, _, h4, h5⟩ := types ver ty hv ht
    exact ⟨r, iv, (withBinder_names input root hb).trans hI, (withBinder_rootVer input h root r).trans h4,
      (withBinder_tyOf input h root iv).trans h5⟩
  · obtain ⟨tl, C, rl, ru, vl, vu, cok⟩ := S.counter b hc
    obtain ⟨r', k, hr, hk, hkt⟩ := counter b hc rl ru vl vu tl cok
    subst hr
    subst e
    have e1 : b.root = r := Option.some.inj (C.name.symm.trans hn)
    subst e1
    have e2 : b.ver = ver := Option.some.inj (C.root.symm.trans hv)
    subst e2
    have e3 : tl = ty := Option.some.inj (C.type.symm.trans ht)
    subst e3
    exact ⟨r', k, withBinder_name input hc, (withBinder_rootVer input h _ r').trans hk,
      (withBinder_tyOf input h _ k).trans hkt⟩

/-- The roots the invariants read are ready in the state the header gives, at an
arrival both it and the input cover: under `w`, which the header leaves of the
input's `v`. -/
theorem header_ready (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {H : State σ} (A : Arrived entering input h) (formed : h.formedIn entering nexts = true)
    (S : HeaderReads entering h nexts H) (own : h.binderOwn entering (clauseNames h) = true)
    {a : ArrivalAt σ} {v w : SValuation} (selecting : Selecting input a v)
    (known : input.namedPlacesKnown (h.stated.flatMap Stated.readNames) = true)
    (live : UsesLive σ input a h.stated (h.counted.map (·.name))) (uses : UsesIn H h.stated)
    (counter : ∀ b, h.counted = some b → ∃ p o, a.place b.root = some p ∧ a.store.get? p = some (.owned o))
    (covered : CoversUnder σ input a v) (covers : CoversUnder σ H a w) (keeps : KeepsInputs entering v w)
    (summary : SummaryHolds σ entering h w a) : RootsReady H a w h.stated := by
  have inner : ∀ n ∈ entering.nodes, n ∈ H.nodes := fun n hn => S.sub n (S.inner n hn)
  -- A root of the entering state is one of the header's, at its type.
  have rootsH : ∀ t, ∀ sv, (headerSummaries entering h).rootVer t = some sv → ∀ ty,
      (headerSummaries entering h).tyOf sv = some ty → ∃ k, H.rootVer t = some k ∧ H.tyOf k = some ty := by
    intro t sv h1 ty h2
    rcases Classical.em (∃ b, h.counted = some b ∧ t = b.root) with ⟨b, hc, e⟩ | no
    · obtain ⟨tl, C, rl, ru, vl, vu, cok⟩ := S.counter b hc
      subst e
      obtain ⟨ev, ty', h3, h4, h5⟩ := summary_root laws A.wE formed h1
      have e : ty' = ty := Option.some.inj (h5.symm.trans h2)
      subst e
      have e : ty' = tl := cok.root _ (type_of_version (wellFormed_iff.1 A.wE) h3 h4)
      subst e
      exact ⟨b.ver, C.root, C.type⟩
    · refine ⟨sv, (S.roots t fun b hc e => no ⟨b, hc, e⟩).trans h1, ?_⟩
      exact (tyOf_cases S.wfs S.wf S.sub (Or.inl (has_of_tyOf h2))).trans h2
  have noThrough : ∀ b, h.counted = some b → ∀ ty, Named H b.name ty → σ.referent ty = none := by
    intro b hc ty named
    obtain ⟨tl, C, rl, ru, vl, vu, cok⟩ := S.counter b hc
    obtain ⟨r, ver, hn, hv, ht⟩ := named
    have e1 : b.root = r := Option.some.inj (C.name.symm.trans hn)
    subst e1
    have e2 : b.ver = ver := Option.some.inj (C.root.symm.trans hv)
    subst e2
    have e3 : tl = ty := Option.some.inj (C.type.symm.trans ht)
    subst e3
    exact counter_plain A.wE own hc cok
  refine ⟨fun s hs u hu r hn => ?_,
    fun s hs u hu _ r ver ty rty p hd hn hv reads ht referent hp hg valid => ?_⟩
  · obtain ⟨plain, use, mem⟩ := (uses s hs).1 u hu
    have mem' : u.root ∈ clauseNames h := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, mem⟩)
    rcases binder_cases h u.root with hb | ⟨b, hc, e⟩
    · obtain ⟨_, hI, _, types⟩ := header_name laws A formed S own mem' hb hn
      refine live_move (live s hs u hu plain.1 (fun e => ?_) r hI) (fun ver ty hv ht => ?_) fun sel => ?_
      · obtain ⟨b, hc, he⟩ := Option.map_eq_some_iff.1 e
        exact hb b hc he.symm
      · obtain ⟨_, _, _, iv, _, _, h4, h5⟩ := types ver ty hv ht
        exact ⟨iv, h4, h5⟩
      · obtain ⟨ty, ⟨r', ver, h1, h2, h3⟩, _⟩ := use.2 sel
        have e : r = r' := Option.some.inj (hn.symm.trans h1)
        subst e
        exact ⟨ver, ty, h2, h3⟩
    · obtain ⟨tl, C, _⟩ := S.counter b hc
      rw [e, C.name] at hn
      have e' : b.root = r := Option.some.inj hn
      subst e'
      obtain ⟨p, o, hp, hg⟩ := counter b hc
      refine ⟨p, .owned o, hp, hg, fun _ _ _ _ _ => ⟨o, rfl⟩, fun sel => ?_⟩
      obtain ⟨ty, named, href⟩ := use.2 sel
      rw [e] at named
      rw [noThrough b hc ty named] at href
      cases href
  · obtain ⟨plain, _, mem⟩ := (uses s hs).1 u hu
    have mem' : u.root ∈ clauseNames h := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, mem⟩)
    rcases binder_cases h u.root with hb | ⟨b, hc, e⟩
    · obtain ⟨_, hI, _, types⟩ := header_name laws A formed S own mem' hb hn
      obtain ⟨hS, hSt, ev, iv, h1, h2, h4, h5⟩ := types ver ty hv ht
      have hasS := has_of_tyOf hSt
      have readsS : (headerSummaries entering h).readsTarget ver = true := by
        rw [← readsTarget_in S.wfs S.wf S.sub hasS]
        exact reads
      cases summarized : h.summaries.any (·.1 == r) with
      | true =>
        refine selected_move S.wfs S.wfs S.wf (fun _ h => h) S.sub rfl (S.known.trans S.knowns.symm)
          (fun _ _ => rfl) rfl rfl hasS (fun t _ k kty hk hkt => rootsH t.root k hk kty hkt) ?_
        exact summary_selected S.wfs formed summary hS summarized hSt referent hp hg valid
      | false =>
        obtain ⟨hE, ho⟩ := unwritten_root laws A.wE formed hS summarized readsS
        have e : ev = ver := Option.some.inj (h1.symm.trans hE)
        subst e
        obtain ⟨hIv, targets⟩ := A.kept r ev ty hE h2 (by rw [referent]; rfl) summarized ho
        have hasE := has_of_tyOf h2
        have hIt : input.tyOf ev = some ty := (tyOf_cases A.wE A.wI A.sub (Or.inl hasE)).trans h2
        have took : w.took = v.took := covers.1.trans covered.1.symm
        have place : w.place = v.place := covers.2.1.trans covered.2.1.symm
        refine selected_move A.wE A.wI S.wf A.sub inner A.known S.known keeps took place hasE
          (fun t htm k kty hk hkt => ?_) ?_
        · obtain ⟨e, he⟩ := targets t htm k hk
          obtain ⟨ety, het⟩ := root_typed (wellFormed_iff.1 A.wE) he
          obtain ⟨iv', h6, h7⟩ := A.typed _ _ _ he het
          have e1 : k = iv' := Option.some.inj (hk.symm.trans h6)
          subst e1
          have e2 : kty = ety := Option.some.inj (hkt.symm.trans h7)
          subst e2
          obtain ⟨sv, h8, h9⟩ := summaries_typed laws A.wE formed he het
          exact rootsH t.root sv h8 kty h9
        · refine selecting r ev p hd ty rty hIv (formal?_of_name hI) hp valid hg hIt referent ?_ ?_
          · rw [readsTarget_in A.wE A.wI A.sub hasE, ← readsTarget_in A.wE S.wf inner hasE]
            exact reads
          · exact known_of_named known (List.mem_flatMap.2 ⟨s, hs, read_named hu plain.1⟩) hI hIv hIt referent
    · exfalso
      have none' := noThrough b hc ty ⟨r, ver, by rw [← e]; exact hn, hv, ht⟩
      rw [none'] at referent
      cases referent

end ClauseReads
end Kernel
