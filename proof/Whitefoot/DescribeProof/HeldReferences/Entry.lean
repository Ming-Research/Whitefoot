module

public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.StateProof.Entry

/-!
# The places an activation begins with

The caller gives a type to each store root. Restrict the places those types
lead to by keeping only the ones the entry reads. On those places the steps between two
places use only tags that the activation can see. A parameter may also point
at a measure, which lies above no place the steps lead to.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-- Two places reached from the types of store roots agree on the steps
between them. -/
theorem aligned_led (laws : StateLaws σ) (T : Root → Option σ.Ty) (s : Store) :
    Aligned σ s (PlaceLed σ T s) := by
  rintro u tu x tx ⟨t, hu, way⟩ ⟨t', hx, way'⟩ over
  have root : x.root = u.root := (covers_iff.1 over).1
  rw [root, hu] at hx
  have same := Option.some.inj hx
  subst t'
  rw [root] at way'
  refine ledFrom_split (u := ⟨u.root, []⟩) (tu := t) laws ⟨u.path, rfl, way⟩ ⟨x.path, ?_, way'⟩ over
  exact congrArg (fun r => Place.mk r x.path) root

/-- A component separated from every first step has no writable
descendants, including when it is the table of an empty selection. -/
theorem component_wordlike (laws : StateLaws σ) {s : Store} {T : Root → Option σ.Ty}
    {A : Place → σ.Ty → Prop} (led : ∀ x t, A x t → PlaceLed σ T s x t)
    {d : Place} {ty : σ.Ty} (base : PlaceLed σ T s d ty) {i : Nat}
    (apart : ∀ tag p el, TypeStep σ tag ty p el → pathsApart p [i] = true) :
    Wordlike σ s A (d.below [i]) := by
  rintro y ty' ⟨x, tx, inA, way⟩
  refine Bool.eq_false_iff.2 fun over => ?_
  have above : d.covers (d.below [i]) = true := covers_iff.2 ⟨rfl, List.prefix_append d.path _⟩
  have down := aligned_leads (A := PlaceLed σ T s) laws (aligned_led laws T s) base
    (show Reached σ s (PlaceLed σ T s) y ty' from ⟨x, tx, led x tx inA, way⟩) (covers_through above over)
  obtain ⟨q, rfl, steps⟩ := down
  have pre : [i] <+: q := (List.prefix_append_right_inj d.path).1 (covers_iff.1 over).2
  rcases leads_first steps with ⟨rfl, _⟩ | ⟨t, more, el, rfl, step, _⟩
  · exact absurd (List.prefix_nil.1 pre) (List.cons_ne_nil _ _)
  · exact (pathsApart_iff.1 (apart_below more (apart _ t el step))).2 pre

/-- A word named from the types of the roots lies beside what steps lead to, as does
the table it is in. -/
theorem word_above_none (laws : StateLaws σ) (beside : WordsApart σ) {s : Store} {T : Root → Option σ.Ty}
    {A : Place → σ.Ty → Prop} (led : ∀ x t, A x t → PlaceLed σ T s x t)
    {p : Place} {el : σ.Ty} (word : PlaceWord σ T s p) (type : WordType σ el) : WordBeside σ s A (p, el) := by
  obtain ⟨d, ty, w, z, base, _, named, rfl⟩ := word
  obtain ⟨i, rest, rfl, low, short, apart⟩ := beside ty w z named
  have first := component_wordlike laws led base apart
  refine ⟨wordlike_below first (covers_iff.2 ⟨rfl, (List.prefix_append_right_inj d.path).2 ⟨rest, rfl⟩⟩), ?_, type⟩
  intro u n eq le
  have paths : d.path ++ i :: rest = u.path ++ [n] := congrArg Place.path eq
  have roots : d.root = u.root := by
    have same := congrArg Place.root eq
    exact same
  cases rest with
  | nil =>
    have same := (List.append_inj' paths rfl).2
    simp only [List.cons.injEq, and_true] at same
    rw [← same] at le
    exact absurd (low rfl) (Nat.not_lt.2 le)
  | cons m more =>
    obtain rfl : more = [] := List.length_eq_zero_iff.1 (by simpa using short)
    have split : (d.path ++ [i]) ++ [m] = u.path ++ [n] := by rw [← paths]; simp
    have same := (List.append_inj' split rfl).1
    have top : u = d.below [i] := by
      cases u
      simp only [Place.below] at same roots ⊢
      rw [roots, same]
    rw [top]
    exact first

variable {sig : EntrySig σ} {a : ArrivalAt σ} {v : SValuation}

/-- Only the places read through the initial roots are needed after entry. -/
def EntryPlaces (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) (v : SValuation)
    (T : Root → Option σ.Ty) (x : Place) (ty : σ.Ty) : Prop :=
  x ∈ coverPlaces σ (entryRoots σ sig) v a ∧ PlaceLed σ T a.store x ty

/-- The parameter's own target has an empty path. For a run, what lies
past that path is the physical suffix from the captured base. -/
theorem entry_fixed (laws : StateLaws σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) (args : ArgumentsLed σ sig a)
    {x : String} {tx ty : σ.Ty} {p q : Place} {h : Held} (hp : (x, tx, true) ∈ sig.params)
    (at_ : a.place x = some p) (held : a.store.get? p = some h) (ref : σ.referent tx = some ty)
    (place : a.place (referentName x) = some q)
    (captured : captureTyped σ ty (sig.ranges.lookup x) a.entry q h = true) :
    Fixed σ (entryRoots σ sig) v (paramTarget σ sig x) h ty := by
  have base : v.place (referentName x) = some q := by rw [cover.2.1, place]
  have node : (⟨entryVerName (referentName x), .ver .base, ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
  have typed : (entryRoots σ sig).tyOf (entryVerName (referentName x)) = some ty :=
    entry_tyOf laws ha.1 node
  have past : ∀ e, q.covers e = true → pastAt σ (entryRoots σ sig) v (paramTarget σ sig x) e =
      some (ty, e.path.drop q.path.length) := by
    intro e over
    simp [pastAt, paramTarget, RefTarget.past, RefTarget.start, base, entryRoots_rootVer_ref ha.1 hp,
      typed, over, afterPath]
  have slots := args.2 x tx p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (fun _ inside => nomatch inside), rfl⟩
  · have proj : (entryRoots σ sig).projectionOf (referentName x) =
        ((formalReads σ sig x).mode.map fun _ => "&" ++ x) := by
      unfold State.projectionOf
      rw [(entry_formal ha.1 hp).2]
      show ((guard ((formalReads σ sig x).mode.isSome = true) >>= fun _ => some ("&" ++ x)) : Option String) = _
      cases (formalReads σ sig x).mode <;> rfl
    simp only [paramTarget, proj]
    cases (formalReads σ sig x).mode with
    | none => exact .inr rfl
    | some m => exact .inl ⟨⟨m, rfl⟩, trivial, rfl⟩
  · rintro b es ks rfl e mem same
    have one := (slots b es ks ty hp at_ held ref e mem).2
    rw [← same] at one
    change (slotUnder σ ty (b.path.drop b.path.length)).isSome = true at one
    rw [List.drop_length] at one
    simp [slotUnder] at one
  · rintro b es ks rfl
    simp only [captureTyped, Bool.and_eq_true] at captured
    exact captured.1.1.2
  · intro par way b es ks cap
    simp only [paramTarget] at cap
    cases hm : (formalReads σ sig x).mode <;> rw [hm] at cap <;> cases cap
  · rintro b es ks rfl e mem el r here
    obtain ⟨over, slot⟩ := slots b es ks ty hp at_ held ref e mem
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    rw [past e (by rw [captured.1.1.1.2]; exact over)] at here
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
    rw [captured.1.1.1.2]
    refine ⟨fun empty => ?_, .inr slot⟩
    rw [empty] at slot
    simp [slotUnder] at slot
  · rintro y ks rfl el r here
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    obtain rfl := captured.1.2
    rw [past _ (covers_self _), List.drop_length] at here
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
    exact .inl ⟨rfl, rfl⟩

/-- A parameter may be passed a measure only if the row has no write
through it. Each other place it receives is among those the state reads. -/
theorem entry_placed (laws : StateLaws σ) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) {T : Root → Option σ.Ty}
    {x : String} {tx ty : σ.Ty} {p : Place} {h : Held} (hp : (x, tx, true) ∈ sig.params)
    (at_ : a.place x = some p) (held : a.store.get? p = some h) (ref : σ.referent tx = some ty)
    (given : ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
      (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1 ∧ WordType σ u.2) :
    ∀ u ∈ h.typedPlaces ty, Placed σ a.store (EntryPlaces σ sig a v T) u ∧
      (Wordlike σ a.store (EntryPlaces σ sig a v T) u.1 → (formalReads σ sig x).writes = []) := by
  intro u mem
  rcases given u mem with led | ⟨readOnly, word, type⟩
  · have node : (⟨entryVerName x, .ver (.value ("&" ++ x)), tx⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
    have content : contentIn (evalAll σ v (entryRoots σ sig)) ("&" ++ x) = some h :=
      (entry_content laws ha.1 v node).symm.trans (entryRoots_root_content ha v cover hp at_ held)
    have here : EntryPlaces σ sig a v T u.1 u.2 :=
      ⟨cover_mem.2 ⟨_, _, entryRoots_root_mem_ref ha.1 hp,
        .inr ⟨_, h, (entry_formal ha.1 hp).2, content, places_held mem⟩⟩, led⟩
    exact ⟨.inl here, fun isWord => absurd isWord (not_wordlike here)⟩
  · refine ⟨.inr (word_above_none laws beside (fun _ _ h => h.2) word type), fun _ => ?_⟩
    change ((σ.rowWrites sig.fn).filterMap fun (y, p) => if y == x then some p else none) = []
    refine List.filterMap_eq_nil_iff.2 ?_
    rintro ⟨y, row⟩ belongs
    have ne : y ≠ x := fun eq => readOnly row (eq ▸ belongs)
    simp [ne]

/-- At the entry the reference parameter has exactly one target, regardless
of which of the parameter's parts the signature observes. -/
theorem entry_tracked (laws : StateLaws σ) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) (args : ArgumentsLed σ sig a)
    {T : Root → Option σ.Ty} {x : String} {tx : σ.Ty} (hp : (x, tx, true) ∈ sig.params)
    (given : ∀ p h ty, a.place x = some p → a.store.get? p = some h → σ.referent tx = some ty →
      ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
        (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1 ∧ WordType σ u.2) :
    Tracked σ (entryRoots σ sig) v a.store (EntryPlaces σ sig a v T) (entryVerName x) := by
  intro h t ty content typed refers _
  obtain ⟨p, g, at_, held, _, _, isRef⟩ := ha.2.2.2.1 x tx true hp
  obtain ⟨_, q, el, place, ref, captured⟩ := isRef rfl
  have node : (⟨entryVerName x, .ver (.value ("&" ++ x)), tx⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
  obtain rfl := Option.some.inj (content.symm.trans (entryRoots_root_content ha v cover hp at_ held))
  have eq : (entryRoots σ sig).tyOf (entryVerName x) = some tx := entry_tyOf laws ha.1 node
  obtain rfl := Option.some.inj (typed.symm.trans eq)
  obtain rfl := Option.some.inj (refers.symm.trans ref)
  have placed := entry_placed laws beside ha cover hp at_ held ref (given _ _ _ at_ held ref)
  refine ⟨paramTarget σ sig x, ?_, entry_targetAt laws ha cover hp ref at_ held place captured _,
    fun u mem => (placed u mem).1, fun u mem word => ⟨_, (entry_formal ha.1 hp).2, (placed u mem).2 word⟩,
    ?_, ?_, entry_fixed laws ha cover args hp at_ held ref place captured⟩
  · rw [entry_ref_targets ha.1 hp ref]
    rfl
  · intro pos ver base parent atPos root baseTy from_ y mem _
    change v.place (referentName x) = some pos at atPos
    rw [cover.2.1, place] at atPos
    obtain rfl := Option.some.inj atPos
    change (entryRoots σ sig).rootVer (referentName x) = some ver at root
    rw [entryRoots_rootVer_ref ha.1 hp] at root
    obtain rfl := Option.some.inj root
    have n : (⟨entryVerName (referentName x), .ver .base, ty⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
    obtain rfl := Option.some.inj (baseTy.symm.trans (entry_tyOf laws ha.1 n))
    change parentIn _ ((entryRoots σ sig).projectionOf (referentName x)) _ = some parent at from_
    rw [param_projection (entry_formal ha.1 hp).2] at from_
    have value := (entry_content laws ha.1 v node).symm.trans (entryRoots_root_content ha v cover hp at_ held)
    refine (placed y ?_).1
    cases mode : sig.ranges.lookup x with
    | some mode' =>
      rw [mode] at from_
      obtain rfl := Option.some.inj (from_.symm.trans value)
      exact mem
    | none =>
      rw [mode] at from_ captured
      change some (Held.ref _ _) = some parent at from_
      obtain rfl := Option.some.inj from_
      cases h with
      | owned => cases captured
      | range => simp [captureTyped] at captured
      | ref =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
        rw [← captured.1.2]
        exact mem
  · intro par way sourceTy g cap
    simp only [paramTarget] at cap
    cases hm : (formalReads σ sig x).mode <;> rw [hm] at cap <;> cases cap

/-! ## The roots before the entry clauses add their reads -/

theorem entry_observed_of_mem {r : String} {d : FormalReads} (hf : sig.formed = true)
    (mem : (r, d) ∈ (entryRoots σ sig).known) :
    ∃ x t, (x, t, true) ∈ sig.params ∧ r = referentName x ∧ d = formalReads σ sig x := by
  rw [(entryRoots_shape hf).known] at mem
  obtain ⟨⟨x, t, b⟩, hp, eq⟩ := List.mem_map.1 mem
  obtain ⟨hp, ref⟩ := List.mem_filter.1 hp
  have ref : b = true := ref
  subst b
  exact ⟨x, t, List.mem_reverse.1 hp, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩

private theorem entry_observed {r : String} {d : FormalReads} (hf : sig.formed = true)
    (formal : (entryRoots σ sig).formal? r = some d) :
    ∃ x t, (x, t, true) ∈ sig.params ∧ r = referentName x ∧ d = formalReads σ sig x :=
  entry_observed_of_mem hf (Growing.known_of_formal formal)

theorem entry_kinds {r ver : String} (hf : sig.formed = true) (mem : (r, ver) ∈ (entryRoots σ sig).roots) :
    ∃ t, ((entryRoots σ sig).node? ver = some ⟨ver, .ver .base, t⟩ ∧
      ((r, t, false) ∈ sig.params ∨ ((entryRoots σ sig).formal? r).isSome = true) ∨
      (r, t, true) ∈ sig.params ∧
        (entryRoots σ sig).node? ver = some ⟨ver, .ver (.value ("&" ++ r)), t⟩) := by
  rw [(entryRoots_shape hf).roots] at mem
  obtain ⟨⟨x, t, b⟩, hp, here⟩ := List.mem_flatMap.1 mem
  have hp := List.mem_reverse.1 hp
  cases b with
  | false =>
    simp only [paramRoots, List.mem_singleton, Prod.mk.injEq] at here
    rw [here.1, here.2]
    exact ⟨t, .inl ⟨entry_node? hf hp (n := ⟨entryVerName x, .ver .base, t⟩) (by simp [paramNodes]), .inl hp⟩⟩
  | true =>
    obtain ⟨ty, ref⟩ := Option.isSome_iff_exists.1 (show (σ.referent t).isSome = true from
      ((params_apart hf).2.2 _ hp).2)
    simp only [paramRoots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at here
    rcases here with here | here
    · rw [here.1, here.2]
      exact ⟨t, .inr ⟨hp, entry_node? hf hp (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), t⟩)
        (by simp [paramNodes, ref])⟩⟩
    · rw [here.1, here.2]
      exact ⟨ty, .inl ⟨entry_node? hf hp (n := ⟨entryVerName (referentName x), .ver .base, ty⟩)
        (by simp [paramNodes, ref]), .inr (by rw [(entry_formal hf hp).2]; rfl)⟩⟩

theorem entry_known {r ver : String} (hf : sig.formed = true) (mem : (r, ver) ∈ (entryRoots σ sig).roots)
    (known : (entryRoots σ sig).placesKnown ver = true) : ∃ t, (r, t, true) ∈ sig.params := by
  obtain ⟨t, ⟨base, _⟩ | ⟨hp, _⟩⟩ := entry_kinds hf mem
  · unfold State.placesKnown at known
    cases len : (entryRoots σ sig).nodes.length with
    | zero => rw [len] at known; cases known
    | succ n =>
      rw [len, State.targetsKnown, entry_canon hf, base] at known
      cases known
  · exact ⟨t, hp⟩

private theorem entry_ordinary {r ver : String} (hf : sig.formed = true)
    (mem : (r, ver) ∈ (entryRoots σ sig).roots) (ordinary : (entryRoots σ sig).formal? r = none) :
    ∃ t b, (r, t, b) ∈ sig.params ∧ (entryRoots σ sig).tyOf ver = some t := by
  obtain ⟨t, ⟨node, hp | formal⟩ | ⟨hp, node⟩⟩ := entry_kinds hf mem
  · exact ⟨t, false, hp, by rw [State.tyOf, node]; rfl⟩
  · rw [ordinary] at formal
    cases formal
  · exact ⟨t, true, hp, by rw [State.tyOf, node]; rfl⟩

/-- A known version is the binding of a reference parameter. In particular
it already has content, without a validity test on its binding. -/
theorem entry_present (ha : EntryArrival σ sig a) (cover : CoversUnder σ (entryRoots σ sig) a v)
    {r ver : String} (mem : (r, ver) ∈ (entryRoots σ sig).roots)
    (known : (entryRoots σ sig).placesKnown ver = true) :
    ∃ h, contentIn (evalAll σ v (entryRoots σ sig)) ver = some h ∧ ∀ w, h ≠ .owned w := by
  obtain ⟨t, hp⟩ := entry_known ha.1 mem known
  obtain ⟨p, h, place, held, _, _, ref⟩ := ha.2.2.2.1 r t true hp
  obtain ⟨_, _, _, _, _, captured⟩ := ref rfl
  rw [(entryRoots_root_mem ha.1 mem).1]
  refine ⟨h, entryRoots_root_content ha v cover hp place held, ?_⟩
  rintro w rfl
  cases captured

theorem entry_alive_at (laws : StateLaws σ) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) (args : ArgumentsLed σ sig a)
    (own : ∀ p ∈ sig.params, referentBinding p.1 = none) (separate : FormalsApart.Separate (entryRoots σ sig) a) :
    ∀ T : Root → Option σ.Ty,
      (∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p.path = [] ∧ T p.root = some ty) →
      (∀ x tx p h ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some h →
        σ.referent tx = some ty → ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
          (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1 ∧ WordType σ u.2) →
      Alive σ (entryRoots σ sig) v a (EntryPlaces σ sig a v T) := by
  intro T roots given
  refine ⟨fun u tu x tx one two => aligned_led laws T a.store u tu x tx one.2 two.2,
    fun x _ here => ⟨x, here.1, covers_self x⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ver p ty mem ordinary place typed
    obtain ⟨t, b, hp, eq⟩ := entry_ordinary ha.1 mem ordinary
    obtain rfl := Option.some.inj (typed.symm.trans eq)
    obtain ⟨empty, root⟩ := roots _ _ _ _ hp place
    exact ⟨empty, cover_mem.2 ⟨_, _, mem, .inl ⟨ordinary, place⟩⟩, _, root, by rw [empty]; exact .nil _ _⟩
  · intro r ver d p h ty mem formal _ place _ capture typed
    obtain ⟨x, t, hp, rfl, rfl⟩ := entry_observed ha.1 formal
    change a.place x = some p at place
    change (a.place x).bind a.entry.get? = some h at capture
    rw [place, ha.2.1] at capture
    have held : a.store.get? p = some h := capture
    obtain ⟨el, ref⟩ := Option.isSome_iff_exists.1 (show (σ.referent t).isSome = true from
      ((params_apart ha.1).2.2 _ hp).2)
    have node : (⟨entryVerName (referentName x), .ver .base, el⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
    rw [(entryRoots_root_mem ha.1 mem).1] at typed
    obtain rfl := Option.some.inj (typed.symm.trans (entry_tyOf laws ha.1 node))
    exact entry_placed laws beside ha cover hp place held ref (given _ _ _ _ _ hp place held ref)
  · intro r ver _ mem _ _ h t ty content typed ref known
    obtain ⟨tx, hp⟩ := entry_known ha.1 mem known
    have tracks := entry_tracked (T := T) laws beside ha cover args hp (fun p g el => given r tx p g el hp)
    rw [← (entryRoots_root_mem ha.1 mem).1] at tracks
    exact tracks h t ty content typed ref known
  · intro r ver _ mem _ _ known w content
    obtain ⟨h, held, ne⟩ := entry_present ha cover mem known
    exact ne w (Option.some.inj (held.symm.trans content))
  · intro r ver _ mem special _ _
    refine Bool.eq_false_iff.2 fun known => ?_
    obtain ⟨t, hp⟩ := entry_known ha.1 mem known
    rcases special with formal | binding
    · rw [formal?_of_name (entryRoots_names_param ha.1 hp)] at formal
      cases formal
    · have plain : referentBinding r = none := own _ hp
      rw [plain] at binding
      cases binding
  · intro r ver n old y mem found
    obtain ⟨_, ⟨node, _⟩ | ⟨_, node⟩⟩ := entry_kinds ha.1 mem <;>
      rw [node] at found <;> cases found <;> exact fun eq => nomatch eq
  · intro r d formal
    obtain ⟨x, t, hp, rfl, rfl⟩ := entry_observed ha.1 formal
    exact ⟨formal?_of_name (entryRoots_names_param ha.1 hp), own _ hp⟩
  · intro r ver _ r' ver' p q mem ordinary _ _ other formal place there
    obtain ⟨_, _, hp, _⟩ := entry_ordinary ha.1 mem ordinary
    obtain ⟨d, observed⟩ := Option.isSome_iff_exists.1 formal
    exact separate.values r (own _ hp) p place r' ⟨ver', other⟩
      (FormalsApart.listed_known _ (Growing.known_of_formal observed)) q there
  · intro r ver mem _ _ _ known
    obtain ⟨h, held, _⟩ := entry_present ha cover mem known
    rw [held]
    rfl

theorem entry_lasts (laws : StateLaws σ) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) (args : ArgumentsLed σ sig a)
    (own : ∀ p ∈ sig.params, referentBinding p.1 = none) (separate : FormalsApart.Separate (entryRoots σ sig) a) :
    Lasts σ (entryRoots σ sig) v a [] := by
  obtain ⟨T, roots, given⟩ := args.1
  refine ⟨EntryPlaces σ sig a v T, ?_, fun _ mem => nomatch mem⟩
  exact entry_alive_at laws beside ha cover args own separate T roots given

open StateProof.Growing

/-- Project coverage back past the reads of the clauses. A formal can only
look up entry versions of parameters, all of which were already present. -/
theorem entry_cover (laws : StateLaws σ) (hf : sig.formed = true) {st : State σ}
    (like : Extend.QuietWF (entryRoots σ sig) st) (cover : CoversUnder σ st a v) :
    CoversUnder σ (entryRoots σ sig) a v := by
  have w := entryRoots_wellFormed laws hf
  have w' := like.2.wellFormed
  have sub := like.1.adds.nodes
  have grow := like.1.adds.extends.1
  refine ⟨cover.1, cover.2.1, choosesIn_of_extends grow trivial cover.2.2.1, ?_,
    factsHold_of_extends w w' grow trivial cover.2.2.2.2⟩
  rintro ⟨r, ver⟩ mem
  obtain ⟨p, place, agrees⟩ := cover.2.2.2.1 (r, ver) (by rw [like.1.roots]; exact mem)
  refine ⟨p, place, ?_⟩
  obtain ⟨eq, isVer⟩ := entryRoots_root_mem hf mem
  subst ver
  have has := has_of_isVer isVer
  have content := content_cases v w w' sub (.inl has)
  have typed := tyOf_cases w w' sub (.inl has)
  change RootAgreement st _ _ _ r (entryVerName r) p at agrees
  change RootAgreement _ _ _ _ r (entryVerName r) p
  unfold RootAgreement at agrees ⊢
  rw [like.1.formal?] at agrees
  cases formal : (entryRoots σ sig).formal? r with
  | none =>
    rw [formal] at agrees
    obtain ⟨now, types, initial⟩ := agrees
    obtain ⟨then_, types'⟩ := initial (has_of_sub sub has)
    exact ⟨now.trans content, fun h t held ty => types h t held (typed.trans ty),
      fun _ => ⟨then_.trans content, fun h t held ty => types' h t held (typed.trans ty)⟩⟩
  | some d =>
    rw [formal] at agrees
    obtain ⟨_, cap⟩ := wf_known w (r, d) (known_of_formal formal)
    have value := contentValue_cases v w w' sub (.inl has)
    refine formalAgreement_of_lookups (st := st) (st' := entryRoots σ sig) ?_
      (content_cases v w w' sub (.inl (has_of_isVal cap))) ?_ value value typed typed isVer isVer agrees
    · intro x hx
      obtain ⟨y, _, _, _, rfl⟩ := entry_observed hf formal
      change x ∈ sig.params.map Prod.fst at hx
      obtain ⟨⟨z, t, b⟩, hp, rfl⟩ := List.mem_map.1 hx
      have found := has_of_isVer (entryRoots_root_mem hf (entryRoots_root_param hf hp)).2
      exact ⟨tyOf_cases w w' sub (.inl found), content_cases v w w' sub (.inl found)⟩
    · obtain ⟨x, _, hp, _, rfl⟩ := entry_observed hf formal
      have found := has_of_isVer (entryRoots_root_mem hf (entryRoots_root_param hf hp)).2
      exact content_cases v w w' sub (.inl found)

theorem lasts_entry (laws : StateLaws σ) (beside : WordsApart σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) (args : ArgumentsLed σ sig a)
    (own : ∀ p ∈ sig.params, referentBinding p.1 = none) (separate : FormalsApart.Separate (entryRoots σ sig) a) :
    Lasts σ (stateAtEntry σ sig).readMeasures v a [] := by
  have like := entry_state laws ha.1
  have initial := entry_cover laws ha.1 like cover
  exact lasts_quiet (entryRoots_wellFormed laws ha.1) like.2.wellFormed like.1
    (fun _ _ => rfl) initial cover (entry_lasts laws beside ha initial args own separate)

/-- The first machine of this activation supplies its placement and
the separation of its incoming references, also at a later machine. -/
theorem begins_outside {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (noTail : EntryRecords.NoTransfer R src start received prior)
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    (begins : R.BeginsAt src s act (m :: prior) p a) :
    a.place = placesAt a.entry [] act referentBinding ∧ EntryRecords.OutsideRefs a.entry act := by
  obtain ⟨n, earlier, f, _, _, suffix, ready, arrives, first, rfl, rfl, _⟩ := begins
  have there := execution_suffix (m :: prior) n earlier ex suffix
  have sub : earlier <:+ prior := by
    obtain ⟨pre, eq⟩ := suffix
    cases pre with
    | nil =>
      cases eq
      exact List.suffix_refl _
    | cons head rest =>
      have tail := (List.cons.inj eq).2
      exact (List.suffix_cons n earlier).trans ⟨rest, tail⟩
  have before : EntryRecords.NoTransfer R src start received earlier :=
    fun node past within => noTail node past (within.trans sub)
  obtain ⟨entry, place⟩ := EntryRows.first_places there arrives first
  exact ⟨by rw [entry]; exact place, EntryRecords.reading_outside (h.lands free there) before there ready⟩

/-- The references each activation of an execution begins with are led to by steps of
types, as `KeepsWays.enters` says of the newest machine. -/
def EntersLed (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p sig a, SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a →
    R.BeginsAt src s act ms p a → ArgumentsLed (R.setting src) sig a

/-- The entry obligation of `RunKeeps`. Take the machine at which this
activation arrived, even if it now stands in a much later machine. -/
theorem entry_holds {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (noTail : EntryRecords.NoTransfer R src start received prior)
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (enters : EntersLed R src (m :: prior))
    {s : StrandId} {act : ActId} {p : SPt} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrival : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) :
    HoldsInState R src (fun st v a => Lasts (R.setting src) st v a []) p a (fun _ => True) := by
  intro st state v _ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  rw [into] at made
  simp only [transferRule, Option.some.injEq] at made
  subst made
  subst eq
  obtain ⟨g, hg, found⟩ := HeaderCounters.entry_own know.reads into
  obtain ⟨_, found', _, names, _⟩ := know.reads.entry g hg
  rw [found] at found'
  cases found'
  have own : ∀ x ∈ sig.params, referentBinding x.1 = none := fun x mem =>
    (FormsProof.params_own know.reads hg x.1 (by rw [← names]; exact List.mem_map_of_mem mem)).1
  obtain ⟨_, types⟩ := h.places
  refine lasts_entry know.laws types.apart arrival cover (enters s act p sig a into arrival begins) own ?_
  obtain ⟨place, outside⟩ := begins_outside h free noTail ex begins
  exact FormalsApart.entry_separate arrival place outside own

end HeldReferences
end DescribeProof
end Kernel
