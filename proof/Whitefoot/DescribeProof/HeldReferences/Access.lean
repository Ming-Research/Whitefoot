module

public import Whitefoot.DescribeProof.HeldReferences.Put

/-!
# The places an access through a reference can reach

A reference that a valid binding holds selects its target as the binding does
(`tracked_ref`). One that no binding holds resolves by what the act asks of it
(`TemporaryResolves`). Either way steps of types lead to each place it refers to, or the
place is a word below a parameter whose row writes nothing (`reference_spots`), so a
write through it is at a place that steps lead to (`through_led`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-- How a root holds a reference value: the value was read from it whole, or put in it. -/
theorem holder_kind {st : State σ} {ref r ver : String} (mem : (r, ver) ∈ st.holdersOf ref) : (r, ver) ∈ st.roots ∧
    ((∃ n, st.node? (st.canon ref) = some n ∧ n.kind = .val (.read ver [])) ∨ ∃ n, st.node? ver = some n ∧
      (n.kind = .ver (.value (st.canon ref)) ∨ ∃ old, n.kind = .ver (.write old [] (.value (st.canon ref))))) := by
  unfold State.holdersOf at mem
  obtain ⟨root, cond⟩ := List.mem_filter.1 mem
  refine ⟨root, ?_⟩
  dsimp only at cond
  rcases Bool.or_eq_true_iff.1 cond with one | one
  · left
    cases node : st.node? (st.canon ref) with
    | none =>
      rw [node] at one
      exact nomatch (one : false = true)
    | some n =>
      rw [node] at one
      obtain ⟨nm, kind, ty⟩ := n
      cases kind with
      | ver _ => exact nomatch (one : false = true)
      | val sv =>
        cases sv with
        | read u path =>
          cases path with
          | cons _ _ => exact nomatch (one : false = true)
          | nil =>
            have eq : u = ver := eq_of_beq (one : (u == ver) = true)
            exact ⟨_, rfl, by rw [eq]⟩
        | _ => exact nomatch (one : false = true)
  · right
    cases node : st.node? ver with
    | none =>
      rw [node] at one
      exact nomatch (one : false = true)
    | some n =>
      rw [node] at one
      obtain ⟨nm, kind, ty⟩ := n
      cases kind with
      | val _ => exact nomatch (one : false = true)
      | ver k =>
        cases k with
        | value y =>
          have eq : st.canon ref = y := eq_of_beq (one : (st.canon ref == y) = true)
          exact ⟨_, rfl, .inl (by rw [eq])⟩
        | write old path w =>
          cases path with
          | cons _ _ => exact nomatch (one : false = true)
          | nil =>
            cases w with
            | value y =>
              have eq : st.canon ref = y := eq_of_beq (one : (st.canon ref == y) = true)
              exact ⟨_, rfl, .inr ⟨old, by rw [eq]⟩⟩
            | effect => exact nomatch (one : false = true)
            | consumed => exact nomatch (one : false = true)
        | _ => exact nomatch (one : false = true)

theorem sameTy_some (laws : StateLaws σ) {o : Option σ.Ty} {t : σ.Ty} (h : o.any (σ.sameTy t) = true) : o = some t := by
  obtain ⟨x, eq, same⟩ := (Option.any_eq_true _ _).1 h
  rw [eq, laws.same_ty _ _ same]

/-- A binding and the value it holds have one type, and the same targets. -/
theorem holder_link_of_plain (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    (plain : ∀ r ver n old y, (r, ver) ∈ st.roots → st.node? ver = some n →
      n.kind ≠ .ver (.write old [] (.value y))) {ref r ver : String} (mem : (r, ver) ∈ st.holdersOf ref) :
    (r, ver) ∈ st.roots ∧ st.targetsOf st.nodes.length (st.canon ref) = st.targetsOf st.nodes.length ver ∧
      st.placesKnown (st.canon ref) = st.placesKnown ver ∧ st.tyOf (st.canon ref) = st.tyOf ver := by
  have w := wellFormed_iff.1 wf
  obtain ⟨root, kinds⟩ := holder_kind mem
  refine ⟨root, ?_⟩
  rcases kinds with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
  · obtain ⟨among, name⟩ := node?_mem node
    obtain ⟨nm, k, ty⟩ := n
    dsimp only at name kind
    subst name
    subst kind
    obtain ⟨targets, known⟩ := passes_on wf among (.inl rfl)
    have ok : (st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty []).any fun t => σ.sameTy t ty) = true :=
      w.kinds _ among
    obtain ⟨t, eq, same⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 ok).2
    obtain ⟨t', typed, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain rfl : t' = t := Option.some.inj eq
    exact ⟨targets, known, by rw [Extend.tyOf_of_node? node, typed, laws.same_ty _ _ same]⟩
  · obtain ⟨among, name⟩ := node?_mem node
    obtain ⟨nm, k, ty⟩ := n
    dsimp only at name kind
    subst name
    subst kind
    obtain ⟨targets, known⟩ := passes_on wf among (.inr (.inl rfl))
    have ok : (st.isVal (st.canon ref) && (st.tyOf (st.canon ref)).any (σ.sameTy ty)) = true := w.kinds _ among
    exact ⟨targets.symm, known.symm, by
      rw [Extend.tyOf_of_node? node, sameTy_some laws (Bool.and_eq_true_iff.1 ok).2]⟩
  · exact absurd kind (plain r ver n old _ root node)

theorem holder_link (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {ref r ver : String} (mem : (r, ver) ∈ st.holdersOf ref) :
    (r, ver) ∈ st.roots ∧ st.targetsOf st.nodes.length (st.canon ref) = st.targetsOf st.nodes.length ver ∧
      st.placesKnown (st.canon ref) = st.placesKnown ver ∧ st.tyOf (st.canon ref) = st.tyOf ver :=
  holder_link_of_plain laws wf al.plain mem

/-- A reference value bindings hold is no temporary. -/
theorem holder_kept {st : State σ} {ref : String} (temporary : st.temporaryReference (st.canon ref) = true) :
    st.holdersOf ref = [] := by
  cases e : st.holdersOf ref with
  | nil => rfl
  | cons x _ =>
    obtain ⟨r, ver⟩ := x
    exfalso
    obtain ⟨_, kinds⟩ := holder_kind (st := st) (ref := ref) (r := r) (ver := ver) (by rw [e]; exact List.mem_cons_self)
    unfold State.temporaryReference at temporary
    obtain ⟨made, unheld⟩ := Bool.and_eq_true_iff.1 temporary
    rcases kinds with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
    · obtain ⟨nm, k, ty⟩ := n
      dsimp only at kind
      subst kind
      rw [node] at made
      exact nomatch (made : false = true)
    · have one := List.all_eq_true.1 unheld n (node?_mem node).1
      rw [kind] at one
      have one : (st.canon ref != st.canon ref) = true := one
      simp at one
    · have one := List.all_eq_true.1 unheld n (node?_mem node).1
      rw [kind] at one
      have one : (st.canon ref != st.canon ref) = true := one
      simp at one

/-- A valid reference that bindings hold is settled as the valid one of them is. -/
theorem tracked_ref (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {ref : String}
    (valid : heldReferenceValid st a v ref = true) (held : st.holdersOf ref ≠ []) :
    Tracked σ st v a.store A (st.canon ref) := by
  obtain ⟨⟨r, ver⟩, mem, p, at_, still, same⟩ := heldReferenceValid_source valid held
  dsimp only at at_
  obtain ⟨root, targets, places, types⟩ := holder_link laws wf al mem
  intro h t ty content typed ref' known
  rw [types] at typed
  rw [places] at known
  cases formal : st.formal? r with
  | some d =>
    rw [al.clean r ver t root (.inl (by rw [formal]; rfl)) typed (by rw [ref']; rfl)] at known
    cases known
  | none =>
    have contentV := (ordinary_held cover root formal at_).1.symm.trans ((sameHeld_eq same).trans content)
    obtain ⟨tg, one, settled⟩ := al.held r ver p root at_ still h t ty contentV typed ref' known
    exact ⟨tg, by rw [targets]; exact one, settled⟩

theorem targetsOf_canon {st : State σ} (n : Nat) {x : String} (h : st.canon (st.canon x) = st.canon x) :
    st.targetsOf n (st.canon x) = st.targetsOf n x := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold State.targetsOf State.targetsVia
    rw [h]

theorem referenceValid_held {S : State σ} {a : ArrivalAt σ} {u : SValuation} {ref : String}
    (valid : referenceValid S a u ref = true) (held : S.holdersOf ref ≠ []) : heldReferenceValid S a u ref = true := by
  unfold referenceValid at valid
  rcases Bool.or_eq_true_iff.1 valid with one | one
  · exact one
  · exact absurd (holder_kept (Bool.and_eq_true_iff.1 one).1) held

/-- A name and its canonical value select the same target. -/
theorem tracked_name {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {ref : String}
    (canon : st.canon (st.canon ref) = st.canon ref) (tracked : Tracked σ st v s A (st.canon ref))
    {h : Held} {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : σ.referent tr = some ty) (known : st.placesKnown ref = true) :
    ∃ tg, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
      Settled σ st v s A tg h ty := by
  rw [← targetsOf_canon _ canon]
  refine tracked h tr ty content typed refers ?_
  unfold State.placesKnown
  rw [known_canon st _ canon]
  exact known

/-- Steps lead to a place that a place no steps lead below is not above. -/
theorem wordlike_below {s : Store} {A : Place → σ.Ty → Prop} {u x : Place} (word : Wordlike σ s A u)
    (over : u.covers x = true) : Wordlike σ s A x := by
  intro y ty at_
  refine Bool.eq_false_iff.2 fun c => ?_
  have := word y ty at_
  rw [covers_through over c] at this
  cases this

theorem writable_ordinary {t : RefTarget} (h : t.writable = true) : t.entriesLength = false := by
  unfold RefTarget.writable at h
  simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 h).1

/-- A write through a reference goes to a target that is and may be no length of selected
entries. -/
theorem through_writable {S : State σ} {v : SValuation} {ref ver : String} {path : SPath} {what : WriteKind}
    (formed : (Act.through ref path what ver : Act σ).formedIn S = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.writable = true := by
  have mem : t ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.1 (show t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
      rw [one]; exact List.mem_cons_self)).1
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩ := formed
  have both := List.all_eq_true.1 each t mem
  simp only [Bool.and_eq_true] at both
  exact both.2.2

/-- Steps lead to each place that a reference in use refers to, or it is a word that a
parameter which is only read was passed. -/
theorem reference_spots (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation}
    {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {ref : String}
    (has : st.has (st.canon ref) = true) (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) (writes : t.writable = true) :
    ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  have canon := canon_of_has wf has
  intro y mem
  by_cases held : st.holdersOf ref = []
  · obtain ⟨t', one', _, _, led⟩ := resolves held h tr ty content typed ref'
    obtain rfl : t = t' := (List.cons.inj (one.symm.trans one')).1
    obtain ⟨_, u, spot, way⟩ := led y mem
    suffices up : A u.1 u.2 ∨ (Wordlike σ a.store A u.1 ∧ ReadOnly st t.root) by
      rcases up with up | ⟨word, only⟩
      · exact .inl ⟨u.1, u.2, up, way⟩
      · exact .inr ⟨wordlike_below word (ledFrom_covers way), only⟩
    unfold rootSpots at spot
    rcases List.mem_append.1 spot with spot | spot
    · cases formal : st.formal? t.root with
      | some d => simp [formal] at spot
      | none =>
        cases at_ : a.place t.root with
        | none => simp [formal, at_] at spot
        | some p =>
          cases typedV : (st.rootVer t.root).bind st.tyOf with
          | none => simp [formal, at_, typedV] at spot
          | some b =>
            have eq : u = (p, b) := by simpa [formal, at_, typedV] using spot
            obtain ⟨ver, hv, typedV⟩ := Option.bind_eq_some_iff.1 typedV
            rw [eq]
            exact .inl (al.root t.root ver p b (mem_of_lookup _ hv) formal at_ typedV).2
    · obtain ⟨⟨r, ver⟩, root, spot⟩ := List.mem_flatMap.1 spot
      dsimp only at spot
      cases contentV : contentIn (evalAll σ v st) ver with
      | none => simp [contentV] at spot
      | some h' =>
        cases typedV : (st.tyOf ver).bind σ.referent with
        | none => simp [contentV, typedV] at spot
        | some ty' =>
          obtain ⟨tv, typedV', refV⟩ := Option.bind_eq_some_iff.1 typedV
          rw [contentV, typedV] at spot
          cases oneV : (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) with
          | nil =>
            rw [oneV] at spot
            cases spot
          | cons t'' more =>
          cases more with
          | cons _ _ =>
            rw [oneV] at spot
            cases spot
          | nil =>
            rw [oneV] at spot
            dsimp only at spot
            split at spot
            · next cond =>
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at cond
              obtain ⟨cond, marks⟩ := cond
              have free : t''.writable = true := by
                rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 marks).2 with one | one
                · exact one
                · simp [writes] at one
              obtain ⟨p, at_, still⟩ := (Option.any_eq_true _ _).1 cond.1.1
              obtain ⟨tg, oneV', settled⟩ := al.held r ver p root at_ still h' tv ty' contentV typedV' refV cond.1.2
              have eq : t'' = tg := (List.cons.inj (oneV.symm.trans oneV')).1
              have same : tg.root = t.root := by
                rw [← eq]
                exact eq_of_beq cond.2
              rcases settled.places u spot with up | word
              · exact .inl up
              · exact .inr ⟨word.beside, by
                  rw [← same]
                  exact (settled.word u spot word.beside).readOnly (by rw [← eq]; exact free)⟩
            · cases spot
  · have tracked := tracked_ref laws wf cover al (referenceValid_held valid held) held
    obtain ⟨tg, one', settled⟩ := tracked_name canon tracked content typed ref' known
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans one')).1
    rcases settled.places y mem with up | word
    · exact .inl ⟨y.1, y.2, up, ledFrom_self _ _ _⟩
    · exact .inr ⟨word.beside, (settled.word y mem word.beside).readOnly writes⟩

/-- What the second write of an exchange goes through still refers to values [OP-11]. -/
theorem savedTarget_there {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String} (saved : SavedTarget st a v ref)
    {h : Held} {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) : ReferentThere σ a.store ty h :=
  saved.2 h ty content (by rw [typed]; exact ref')

/-- The reference the first write saved for the second is tracked as the version saved. -/
theorem savedTarget_tracked {st : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    {track : String → Prop} (al : AliveWith σ st v a A track) {ref : String} (saved : SavedTarget st a v ref)
    (copy : ∀ x y, track y → st.targetsOf st.nodes.length x = st.targetsOf st.nodes.length y →
      st.placesKnown x = st.placesKnown y → st.tyOf x = st.tyOf y →
      contentIn (evalAll σ v st) x = contentIn (evalAll σ v st) y → track x) : track (st.canon ref) := by
  obtain ⟨⟨x, rs, eq, all, targets, known, types, content⟩, _⟩ := saved
  exact copy _ x (((al.saved x rs eq).2 all).2) targets known types content

theorem tracked_copy {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} (x y : String)
    (was : Tracked σ st v s A y) (targets : st.targetsOf st.nodes.length x = st.targetsOf st.nodes.length y)
    (known : st.placesKnown x = st.placesKnown y) (types : st.tyOf x = st.tyOf y)
    (content : contentIn (evalAll σ v st) x = contentIn (evalAll σ v st) y) : Tracked σ st v s A x := by
  unfold Tracked at *
  rw [targets, known, types, content]
  exact was

/-- Steps of types lead to each place a tracked reference that a write may go through
selects. -/
theorem tracked_spots {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {ref : String} (has : st.has (st.canon ref) = true)
    (tracked : Tracked σ st v a.store A (st.canon ref)) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) (writes : t.writable = true) :
    ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  intro y mem
  obtain ⟨tg, one', settled⟩ := tracked_name (canon_of_has wf has) tracked content typed ref' known
  obtain rfl : t = tg := (List.cons.inj (one.symm.trans one')).1
  rcases settled.places y mem with up | word
  · exact .inl ⟨y.1, y.2, up, ledFrom_self _ _ _⟩
  · exact .inr ⟨word.beside, (settled.word y mem word.beside).readOnly writes⟩

theorem savedTarget_spots {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {ref : String} (has : st.has (st.canon ref) = true)
    (saved : SavedTarget st a v ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) (writes : t.writable = true) :
    ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) :=
  tracked_spots wf has (savedTarget_tracked al saved tracked_copy) known one content typed ref' writes

theorem readOnly_attributes {st : State σ} {a : ArrivalAt σ} {root : String} {p : Place} {step : Bool}
    (only : ReadOnly st root) : attributedWrite st a root p step = false := by
  obtain ⟨d, formal, none_⟩ := only
  unfold attributedWrite
  rw [formal]
  dsimp only
  split
  · rw [none_]
    rfl
  · rfl

/-- What `throughPlace` says of the reference it goes through. -/
theorem through_parts {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath} {p : Place}
    (h : throughPlace σ st v s ref t path = some p) : ∃ g tr ty, contentIn (evalAll σ v st) (st.canon ref) = some g ∧
      st.tyOf (st.canon ref) = some tr ∧ σ.referent tr = some ty ∧
      selectedPlace σ s (contentIndex (evalAll σ v st)) ty g (path.canonical st.canon) = some p := by
  unfold throughPlace at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p1, sel, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨tr, ht, hr⟩ := Option.bind_eq_some_iff.1 hty
  have eq : p1 = p := by
    split at h
    all_goals
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.some.inj h
  rw [eq] at sel
  exact ⟨g, tr, ty, hg, ht, hr, sel⟩

/-! ## The place a part of a reference is formed at -/

/-- What `State.partOrdinary` asks of a part `path` of the reference `ref`: no target of the
reference may name a length of selected entries, and the part is none. -/
def PartOrdinary (S : State σ) (ref : String) (path : SPath) : Prop :=
  ∀ t ∈ S.targetsOf S.nodes.length ref, t.writable = true ∧
    (t.capture.isRun && ((S.tyOf (S.canon ref)).bind σ.referent).any fun ty =>
      σ.entriesLength ty (path.canonical S.canon)) = false

theorem numberAtMap_none {src : RangeSource} {base : Option Place} {parent capture : Option Held} {ty rootTy : Option σ.Ty}
    {version : Option Owned} {path : SPath} (no : (ty.any fun t => σ.entriesLength t path) = false)
    (ne : path.isEmpty = false) : src.numberAtMap σ base parent capture ty rootTy version path = none := by
  unfold RangeSource.numberAtMap
  cases capture with
  | none => rfl
  | some g =>
  cases ty with
  | none => rfl
  | some t =>
  cases rootTy with
  | none => rfl
  | some _ =>
  cases version with
  | none => rfl
  | some _ =>
  have no : σ.entriesLength t path = false := no
  have view : EntriesWord.ofView σ t g path = none := by
    unfold EntriesWord.ofView
    rw [no]
    rfl
  cases hg : (src.projection.isSome == parent.isSome) <;> simp [guard, ne, view]

/-- Only a path to the length of a selection reads the number of one. -/
theorem number_none {src : RangeSource} {base : Option Place} {parent capture : Option Held} {ty rootTy : Option σ.Ty}
    {version : Option Owned} {path mapPath : SPath}
    (no : ((ty.bind σ.referent).any fun t => σ.entriesLength t path) = false) (ne : path.isEmpty = false) :
    src.number σ base parent capture ty rootTy version path mapPath = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun w eq => ?_
  unfold RangeSource.number RangeSource.numberUnder at eq
  rcases orElse_cases eq with eq | eq
  · unfold RangeSource.numberFor at eq
    split at eq
    · rw [numberAtMap_none no ne] at eq
      cases eq
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨⟨q, el⟩, _, eq⟩ := List.exists_of_findSome?_eq_some eq
      dsimp only at eq
      rw [numberAtMap_none no ne] at eq
      cases eq
  · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨⟨q, w', el⟩, _, eq⟩ := List.exists_of_findSome?_eq_some eq
    dsimp only at eq
    rw [numberAtMap_none no ne] at eq
    cases eq

/-- A part that is no length of selected entries, of a reference that may not name one, is
formed where a write through the reference would be. -/
theorem readPlace_through {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (canon : st.canon (st.canon ref) = st.canon ref) (writable : t.writable = true)
    (part : (t.capture.isRun && ((st.tyOf (st.canon ref)).bind σ.referent).any fun ty =>
      σ.entriesLength ty (path.canonical st.canon)) = false) (starts : t.capture.isRun = true → path ≠ [])
    (h : throughReadPlace σ st v s ref t path = some p) : throughPlace σ st v s ref t path = some p := by
  unfold throughReadPlace at h
  rcases orElse_cases h with h | h
  · exact h
  exfalso
  dsimp only at h
  obtain ⟨_, may, h⟩ := Option.bind_eq_some_iff.1 h
  have may : (t.capture.isRun || !t.writable) = true := of_guard_some may
  have run : t.capture.isRun = true := by
    rw [writable] at may
    simpa using may
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨word, number, _⟩ := Option.bind_eq_some_iff.1 h
  have whole : t.capture.below = [] ∧ t.capture.source (st.canon ref) = st.canon ref := by
    cases cap : t.capture with
    | element _ _ =>
      rw [cap] at run
      cases run
    | _ => exact ⟨rfl, rfl⟩
  rw [whole.1, whole.2, List.nil_append] at number
  rw [run, Bool.true_and] at part
  have none_ := fun rootTy version => number_none (σ := σ) (rootTy := rootTy) (version := version) (src := st.rangeSource t.root (st.canon ref)) (base := v.place t.root)
    (parent := (st.rangeSource t.root (st.canon ref)).projection.bind (contentIn (evalAll σ v st)))
    (capture := contentIn (evalAll σ v st) (st.rangeSource t.root (st.canon ref)).ref)
    (ty := st.tyOf (st.rangeSource t.root (st.canon ref)).ref) (path := path.canonical st.canon) (mapPath := t.path)
    (by
      show (((st.tyOf (st.canon (st.canon ref))).bind σ.referent).any fun ty =>
        σ.entriesLength ty (path.canonical st.canon)) = false
      rw [canon]
      exact part)
    (Bool.eq_false_iff.2 fun empty => starts run (canonical_nil (List.isEmpty_iff.1 empty)))
  exact nomatch number.symm.trans (none_ _ _)

/-- The place a write through a reference is at is one steps of types lead to. -/
theorem through_led (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) {ref : String}
    (has : st.has (st.canon ref) = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (valid : referenceValid st a v ref = true ∨ SavedTarget st a v ref)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {place : SPath}
    {p : Place} (at_ : throughPlace σ st v a.store ref t place = some p)
    (writes : t.writable = true) (attributed : attributedWrite st a t.root p true = true) : ∃ tp, Reached σ a.store A p tp := by
  obtain ⟨h, tr, ty, content, typed, ref', sel⟩ := through_parts at_
  obtain ⟨y, mem, el, way⟩ := source_led sel
  have spots := valid.elim (fun valid => reference_spots laws wf cover al has valid resolves known one content typed ref' writes)
    fun saved => savedTarget_spots wf al has saved known one content typed ref' writes
  rcases spots y mem with
    ⟨u, tu, spot, way'⟩ | ⟨_, only⟩
  · exact ⟨el, u, tu, spot, ledFrom_trans way' way⟩
  · rw [readOnly_attributes only] at attributed
    cases attributed

end HeldReferences
end DescribeProof
end Kernel
