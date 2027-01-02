module

public import Whitefoot.DescribeProof.HeldReferences.Next
public import Whitefoot.StateProof.Writes

/-!
# A write of the store at one place

`alive_put` is of an act that changes the store at one place that steps lead to, as a
write of a root's place (`alive_write`) and one through a reference (`alive_through`) do.
The references the event ends are the ones the write lies above the places of, so those
valid after it keep their targets. A version the write gives a root is unknown, or it is
of a binding that a reference is put in whole.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-! ## Versions that say nothing of a reference -/

/-- The kinds that no path gives a known place. -/
def SaysNothing : NodeKind → Prop
  | .ver (.region ..) | .ver (.stored ..) => True
  | .ver (.slots ..) | .ver .base | .ver (.cond ..) | .ver (.header ..) => True
  | .ver (.write _ place w) => ¬ (place = [] ∧ ∃ x, w = .value x)
  | _ => False

theorem unknown_of_kind {T : State σ} (wT : T.WellFormed = true) {n : SNode σ} (mem : n ∈ T.nodes)
    (nothing : SaysNothing n.kind) : T.placesKnown n.name = false := by
  unfold State.placesKnown
  cases T.nodes.length with
  | zero => rfl
  | succ k =>
    unfold State.targetsKnown
    rw [canon_of_has wT (has_of_mem mem), node?_of_mem (wellFormed_iff.1 wT).nodup mem]
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at nothing ⊢
    cases kind with
    | val _ => cases nothing
    | ver k' =>
      cases k' with
      | write old place w =>
        cases place with
        | cons _ _ => rfl
        | nil =>
          cases w with
          | value x => exact absurd ⟨rfl, x, rfl⟩ nothing
          | effect => rfl
          | consumed => rfl
      | base => rfl
      | slots _ _ _ _ => rfl
      | cond _ _ _ _ => rfl
      | value _ => cases nothing
      | region _ _ _ _ => rfl
      | stored _ _ _ _ => rfl
      | joined _ _ => cases nothing
      | header _ _ _ => rfl

/-! ## What a write spares -/

theorem root_covered {p x : Place} (empty : x.path = []) (over : p.covers x = true) : p = x := by
  obtain ⟨root, pre⟩ := covers_iff.1 over
  rw [empty] at pre
  have none_ := List.prefix_nil.1 pre
  cases p
  cases x
  simp only at root none_ empty
  rw [root, none_, empty]

/-- A write in another store root spares a reference. -/
theorem spares_apart {p : Place} {y : Option Held} {h : Held} (off : ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → x.root ≠ p.root) :
    Spares p y (some h) := by
  have none_ : ∀ x, x ∈ anchors h ∨ x ∈ heldPlaces h → p.covers x = false := fun x mem =>
    Bool.eq_false_iff.2 fun over => off x mem (covers_iff.1 over).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g ⟨⟩ x mem over
    rw [none_ x (.inl mem)] at over
    cases over
  · intro b es ks eq
    obtain rfl := Option.some.inj eq
    exact none_ _ (.inl List.mem_cons_self)
  · rintro g ⟨⟩ x mem over
    rw [none_ x (.inr mem)] at over
    cases over
  · rintro _ g ⟨⟩ x mem
    exact none_ x mem

theorem tracked_put (laws : StateLaws σ) {st : State σ} {v : SValuation} {s t : Store} {A : Place → σ.Ty → Prop}
    (al : Aligned σ s A) {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {y : Option Held} (put : s.put p y = some t)
    {x : String} (spares : ∀ h, contentIn (evalAll σ v st) x = some h → Spares p y (some h))
    (was : Tracked σ st v s A x) : Tracked σ st v t (Spared p A) x := by
  intro h ty el content typed ref known
  obtain ⟨tg, one, settled⟩ := was h ty el content typed ref known
  exact ⟨tg, one, settled_put laws al led put (spares h content) settled⟩

theorem carried_put (laws : StateLaws σ) {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place) {a b : ArrivalAt σ}
    (entry : b.entry = a.entry)
    (types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty)
    {A : Place → σ.Ty → Prop} (al : Aligned σ a.store A) {p : Place} {tp : σ.Ty} (led : Reached σ a.store A p tp)
    {y : Option Held} (put : a.store.put p y = some b.store) :
    Carried σ S u a A T w b (Spared p A) fun h => Spares p y (some h) := by
  refine ⟨wT, sub, keeps, entry, fun x has spares was => ?_, fun h sp _ ty x mem one => ?_⟩
  · exact tracked_move wS wT sub formals keeps took (fun r _ => by rw [place]) has
      (fun tg _ _ _ _ k b hk hb => types tg.root k b hk hb) (tracked_put laws al led put spares was)
  · have off := sp.held h rfl x.1 (places_held mem)
    exact ⟨placed_put led put one off, word_before one off⟩

/-! ## The arrival after a write -/

/-- What a write leaves of a root it gives a version: a version that says nothing of a
reference, or a reference bound whole. -/
def BoundWith (σ : StateSetting) (T : State σ) (w : SValuation) (track : String → Prop) (r ver : String) :
    Prop :=
  (∀ n old y, T.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y))) ∧
  (T.placesKnown ver = false ∨ ∀ t, T.tyOf ver = some t → (σ.referent t).isSome = true →
    (T.formal? r = none ∧ referentBinding r = none) ∧ track ver ∧
      (∀ x, contentIn (evalAll σ w T) ver ≠ some (.owned x)) ∧ (contentIn (evalAll σ w T) ver).isSome = true)

def Bound (σ : StateSetting) (T : State σ) (w : SValuation) (s : Store) (B : Place → σ.Ty → Prop) (r ver : String) :
    Prop := BoundWith σ T w (Tracked σ T w s B) r ver

theorem valid_kept {st : State σ} {a b : ArrivalAt σ} {skip : String → Place → Bool} {ev : InvEv Place Root}
    (hist : validAfter st a b skip ev = true) {r ver : String} (mem : (r, ver) ∈ st.roots) {q : Place}
    (at_ : a.place r = some q) (not_ : skip r q = false) {h : Held} (held : a.store.get? q = some h)
    (refers : h.targets.isSome = true) (still : σ.refValid b.history q.root = true) :
    σ.refValid a.history q.root = true ∧ h.endedBy ev = false := by
  have one := List.all_eq_true.1 hist (r, ver) mem
  dsimp only at one
  rw [at_, Option.all_some, not_, Bool.false_or, held, Option.all_some] at one
  have some_ : h.targets.isNone = false := by
    cases e : h.targets with
    | none => rw [e] at refers; cases refers
    | some _ => rfl
  rw [some_, Bool.false_or, still, beq_iff_eq] at one
  have both := Bool.and_eq_true_iff.1 one.symm
  exact ⟨both.1, by simpa using both.2⟩

/-- A surviving binding other than the written root held a valid
reference before the write and the event spares its targets. -/
theorem valid_beside_event {S : State σ} {a b : ArrivalAt σ} {written r ver : String}
    {p q : Place} {y : Option Held} {k : WriteKind} {h : Held}
    (apart : PlaceApart S a written p)
    (hist : historyAfter S a b p y (k.event p) = true) (memS : (r, ver) ∈ S.roots)
    (off : r ≠ written) (formal : S.formal? r = none) (at_ : a.place r = some q)
    (held : a.store.get? q = some h) (refers : h.targets.isSome = true)
    (still : σ.refValid b.history q.root = true) :
    σ.refValid a.history q.root = true ∧ h.endedBy (k.event p) = false := by
  have beside := List.all_eq_true.1 apart (r, ver) memS
  dsimp only at beside
  rw [formal] at beside
  have beside : q.overlaps p = false := by simpa [off, at_] using beside
  have ne : (q == p) = false := by
    refine Bool.eq_false_iff.2 fun eq => ?_
    rw [eq_of_beq eq, Place.overlaps, covers_self] at beside
    cases beside
  unfold historyAfter at hist
  obtain ⟨was, kept⟩ := valid_kept (Bool.and_eq_true_iff.1 hist).1 memS at_ ne held refers still
  exact ⟨was, kept⟩

theorem valid_beside {S : State σ} {a b : ArrivalAt σ} {written r ver : String}
    {p q : Place} {y : Option Held} {k : WriteKind} {h : Held}
    (apart : PlaceApart S a written p) (gone : y = none → k = .consumed)
    (hist : historyAfter S a b p y (k.event p) = true) (memS : (r, ver) ∈ S.roots)
    (off : r ≠ written) (formal : S.formal? r = none) (at_ : a.place r = some q)
    (held : a.store.get? q = some h) (refers : h.targets.isSome = true)
    (still : σ.refValid b.history q.root = true) :
    σ.refValid a.history q.root = true ∧ Spares p y (some h) := by
  obtain ⟨was, kept⟩ := valid_beside_event apart hist memS off formal at_ held refers still
  exact ⟨was, spares_of_event gone kept⟩

/-- Each version a write saves is of an ordinary binding whose reference is valid before the
write. -/
theorem markKept_source {st : State σ} {a b : ArrivalAt σ} {p : Place} {h : Option Held}
    {xs rs : List String} (after : markKept st a b p h = true) (eq : b.saved = some (xs, rs)) :
    rs = st.roots.map (·.1) ∧ ∀ x ∈ xs, ∃ r q g, (r, x) ∈ st.roots ∧ st.formal? r = none ∧ a.place r = some q ∧
      σ.refValid a.history q.root = true ∧ a.store.get? q = some g ∧ g.spared p h.isNone = true := by
  unfold markKept at after
  rw [eq, Option.all_some] at after
  obtain ⟨names, after⟩ := Bool.and_eq_true_iff.1 after
  refine ⟨eq_of_beq names, fun x among => ?_⟩
  obtain ⟨⟨r, ver⟩, mem, one⟩ := List.any_eq_true.1 (List.all_eq_true.1 after x among)
  unfold sparedBinding at one
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at one
  obtain ⟨rfl, formal, one⟩ := one
  obtain ⟨q, at_, one⟩ := (Option.any_eq_true _ _).1 one
  obtain ⟨still, one⟩ := Bool.and_eq_true_iff.1 one
  obtain ⟨g, held, spared⟩ := (Option.any_eq_true _ _).1 one
  exact ⟨r, q, g, mem, formal, at_, still, held, spared⟩

theorem aliveWith_put (laws : StateLaws σ) {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place) {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) (same : a.sameBut b) {A : Place → σ.Ty → Prop} {before after : String → Prop} (al : AliveWith σ S u a A before)
    (types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty)
    {p : Place} {tp : σ.Ty} (led : Reached σ a.store A p tp) {y : Option Held} (put : a.store.put p y = some b.store)
    {written : String} (apart : PlaceApart S a written p) {k : WriteKind} (gone : y = none → k = .consumed)
    (hist : historyAfter S a b p y (k.event p) = true)
    (entries : ∀ x, T.rootVer x = some (entryVerName x) → S.has (entryVerName x) = true →
      S.rootVer x = some (entryVerName x))
    (stay : ∀ r ver, (r, ver) ∈ S.roots → ∃ ver', (r, ver') ∈ T.roots)
    (roots : ∀ r ver, (r, ver) ∈ T.roots → ((r, ver) ∈ S.roots ∧ r ≠ written) ∨
      (S.has ver = false ∧ (∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver) ∧
        BoundWith σ T w after r ver))
    (empty : ∀ ver, Inactive T w ver → after ver)
    (move : ∀ x, S.has x = true → (∀ h, contentIn (evalAll σ u S) x = some h → Spares p y (some h)) →
      before x → after x)
    (saved : markKept S a b p y = true) :
    AliveWith σ T w b (Spared p A) after := by
  obtain ⟨entry, places, _, _⟩ := same
  have ordinary := carried_put laws wS wT sub formals keeps took place entry types al.aligned led put
  have carried : CarriedWith σ S u a A T w b (Spared p A) (fun h => h.endedBy (k.event p) = false) before after :=
    ⟨wT, sub, keeps, entry, fun x has kept => move x has fun h eq => spares_of_event gone (kept h eq), fun h kept => ordinary.placed h (spares_of_event gone kept)⟩
  have spot : ∀ x ty, x.path = [] → A x ty → Spared p A x ty := fun x ty empty one => ⟨one, root_covered empty⟩
  refine aliveWith_next wS cover empty al carried (spared_aligned al.aligned put) ?_ ?_ ?_ ?_ ?_ ?_
  rotate_right
  · intro xs rs eq
    obtain ⟨names, each⟩ := markKept_source saved eq
    refine ⟨fun r some_ => ?_, fun _ x among => ?_⟩
    · obtain ⟨z, here⟩ := Option.isSome_iff_exists.1 some_
      rw [names]
      rcases roots r z (mem_of_lookup _ here) with ⟨old, _⟩ | ⟨_, ⟨_, old, _⟩, _⟩
      · exact List.mem_map_of_mem old
      · exact List.mem_map_of_mem old
    obtain ⟨r, q, g, mem, formal, at_, still, held, spared⟩ := each x among
    have has := has_of_isVer (wf_rootVer wS _ mem)
    refine ⟨has, move x has (fun h content => ?_) (al.held r x q mem at_ still)⟩
    have eq' := (ordinary_held cover mem formal at_).1.symm.trans held
    obtain rfl := Option.some.inj (content.symm.trans eq')
    exact spares_of_spared spared
  · intro x tx one
    obtain ⟨z, mem, over⟩ := al.inside x tx one.1
    exact ⟨z, cover_kept wS wT sub keeps (fun r ver root => .inr ⟨stay r ver root, formals r, by rw [places]⟩) mem, over⟩
  · intro r d formal
    rw [← formals r]
    exact formal
  · intro r old d root formal entered
    rw [formals r] at formal
    refine ⟨entries d.parameter entered ?_, by rw [places]⟩
    obtain ⟨_, _, _, _, _, given, _⟩ := formal_captured cover root formal
    cases has : S.has (entryVerName d.parameter) with
    | true => rfl
    | false =>
      rw [contentIn_of_not_has has] at given
      cases given
  · intro r ver q h memS memT formal at_ held refers still
    have off : r ≠ written := by
      rcases roots r ver memT with ⟨_, ne⟩ | ⟨new, _⟩
      · exact ne
      · rw [has_of_isVer (wf_rootVer wS _ memS)] at new
        cases new
    exact valid_beside_event apart hist memS off formal at_ held refers still
  · intro r ver mem
    rcases roots r ver mem with ⟨old, _⟩ | ⟨_, ⟨old, root, typed⟩, plain, bound⟩
    · exact .inl ⟨old, by rw [places], formals r, fun q ty _ _ empty one => spot q ty empty one⟩
    · refine .inr ⟨?_, ?_, ?_, ?_, plain, .inl ⟨old, root, typed, by rw [places], formals r⟩, ?_⟩
      · intro formal q ty at_ typed'
        rw [formals r] at formal
        rw [places] at at_
        obtain ⟨empty, one⟩ := al.root r old q ty root formal at_ (typed.trans typed')
        exact ⟨empty, spot q ty empty one⟩
      · intro _ q _ _
        by_cases isRef : ∃ t, T.tyOf ver = some t ∧ (σ.referent t).isSome = true ∧ T.placesKnown ver = true
        · obtain ⟨t, ht, ref, known⟩ := isRef
          exact ((bound.resolve_left (by rw [known]; decide)) t ht ref).2.1
        · exact empty ver fun _ t _ _ ht ref known => (isRef ⟨t, ht, by rw [ref]; rfl, known⟩).elim
      · intro t typed' ref known
        rcases bound with none_ | some_
        · rw [none_] at known
          cases known
        · exact (some_ t typed' ref).2.2.1
      · intro t formal typed' ref
        rcases bound with none_ | some_
        · exact none_
        · rw [(some_ t typed' ref).1.1, (some_ t typed' ref).1.2] at formal
          rcases formal with formal | formal <;> cases formal
      · intro t typed' ref known
        rcases bound with none_ | some_
        · rw [none_] at known
          cases known
        · exact (some_ t typed' ref).2.2.2

theorem alive_put (laws : StateLaws σ) {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place) {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) (same : a.sameBut b) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty)
    {p : Place} {tp : σ.Ty} (led : Reached σ a.store A p tp) {y : Option Held} (put : a.store.put p y = some b.store)
    {written : String} (apart : PlaceApart S a written p) {k : WriteKind} (gone : y = none → k = .consumed)
    (hist : historyAfter S a b p y (k.event p) = true)
    (entries : ∀ x, T.rootVer x = some (entryVerName x) → S.has (entryVerName x) = true →
      S.rootVer x = some (entryVerName x))
    (stay : ∀ r ver, (r, ver) ∈ S.roots → ∃ ver', (r, ver') ∈ T.roots)
    (roots : ∀ r ver, (r, ver) ∈ T.roots → ((r, ver) ∈ S.roots ∧ r ≠ written) ∨
      (S.has ver = false ∧ (∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver) ∧
        Bound σ T w b.store (Spared p A) r ver))
    (saved : markKept S a b p y = true) :
    Alive σ T w b (Spared p A) := by
  refine aliveWith_put laws wS wT sub formals keeps took place cover same al types led put apart gone hist
    entries stay roots (fun _ => Inactive.tracked) ?_ saved
  intro x has kept was
  exact (carried_put laws wS wT sub formals keeps took place same.1 types al.aligned led put).tracked
    x has kept was

end HeldReferences
end DescribeProof
end Kernel
