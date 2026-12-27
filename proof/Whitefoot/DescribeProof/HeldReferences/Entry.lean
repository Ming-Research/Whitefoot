import Whitefoot.DescribeProof.HeldReferences.Edges
import Whitefoot.StateProof.Entry

/-!
# The places an activation begins with

The caller gives a type to each store root. Restrict the places those types
lead to by keeping only the ones the entry reads. On those places the steps between two
places use only tags that the activation can see. A parameter may also point
at a measure, which lies above no place the steps lead to.
-/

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

theorem word_above_none (laws : StateLaws σ) {s : Store} {T : Root → Option σ.Ty}
    {A : Place → σ.Ty → Prop} (led : ∀ x t, A x t → PlaceLed σ T s x t)
    {p : Place} (word : PlaceWord σ T s p) : Wordlike σ s A p := by
  obtain ⟨d, ty, w, m, z, base, at_, measure, rfl⟩ := word
  rintro y ty' ⟨x, tx, inA, way⟩
  refine Bool.eq_false_iff.2 fun over => ?_
  have above : d.covers (d.below z) = true := covers_iff.2 ⟨rfl, List.prefix_append d.path z⟩
  have down := aligned_leads (A := PlaceLed σ T s) laws (aligned_led laws T s) base
    (show Reached σ s (PlaceLed σ T s) y ty' from ⟨x, tx, led x tx inA, way⟩) (covers_through above over)
  obtain ⟨q, rfl, steps⟩ := down
  have pre : z <+: q := (List.prefix_append_right_inj d.path).1 (covers_iff.1 over).2
  rcases leads_first steps with ⟨rfl, _⟩ | ⟨t, rest, el, rfl, step, _⟩
  · rw [List.prefix_nil.1 pre] at measure
    exact laws.measure_inside ty w m measure
  have mem : z ∈ layoutPaths σ ty w (.measure m) := List.mem_append_left _ (Option.mem_toList.2 measure)
  have apart : pathsApart t z = true := by
    cases he : σ.element ty with
    | none =>
      obtain ⟨o, part⟩ := part_of_step step he
      have tag : w.tag? = tagsAt s d [] := by rw [tagsAt_owned at_]; simp [tagsIn, at_nil]
      exact (step_apart laws (part w tag)).2.1 (.measure m) z mem
    | some elem =>
      obtain ⟨k, rfl, _⟩ := typeStep_slot laws step (by rw [he]; rfl)
      exact apart_below [k] (laws.slots_beside ty elem w (some m) 0 he z mem)
  exact (pathsApart_iff.1 (apart_below rest apart)).2 pre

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact captured.1.2
  · intro par way b es ks cap
    simp only [paramTarget] at cap
    cases hm : (formalReads σ sig x).mode <;> rw [hm] at cap <;> cases cap
  · rintro b es ks rfl e mem el r here
    obtain ⟨over, slot⟩ := slots b es ks ty hp at_ held ref e mem
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at captured
    rw [past e (by rw [captured.1.1.2]; exact over)] at here
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
    rw [captured.1.1.2]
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
theorem entry_placed (laws : StateLaws σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) {T : Root → Option σ.Ty}
    {x : String} {tx ty : σ.Ty} {p : Place} {h : Held} (hp : (x, tx, true) ∈ sig.params)
    (at_ : a.place x = some p) (held : a.store.get? p = some h) (ref : σ.referent tx = some ty)
    (given : ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
      (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1) :
    ∀ u ∈ h.typedPlaces ty, Placed σ a.store (EntryPlaces σ sig a v T) u ∧
      (Wordlike σ a.store (EntryPlaces σ sig a v T) u.1 → (formalReads σ sig x).writes = []) := by
  intro u mem
  rcases given u mem with led | ⟨readOnly, word⟩
  · have node : (⟨entryVerName x, .ver (.value ("&" ++ x)), tx⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
    have content : contentIn (evalAll σ v (entryRoots σ sig)) ("&" ++ x) = some h :=
      (entry_content laws ha.1 v node).symm.trans (entryRoots_root_content ha v cover hp at_ held)
    have here : EntryPlaces σ sig a v T u.1 u.2 :=
      ⟨cover_mem.2 ⟨_, _, entryRoots_root_mem_ref ha.1 hp,
        .inr ⟨_, h, (entry_formal ha.1 hp).2, content, places_held mem⟩⟩, led⟩
    exact ⟨.inl here, fun isWord => absurd isWord (not_wordlike here)⟩
  · refine ⟨.inr (word_above_none laws (fun _ _ h => h.2) word), fun _ => ?_⟩
    change ((σ.rowWrites sig.fn).filterMap fun (y, p) => if y == x then some p else none) = []
    refine List.filterMap_eq_nil_iff.2 ?_
    rintro ⟨y, row⟩ belongs
    have ne : y ≠ x := fun eq => readOnly row (eq ▸ belongs)
    simp [ne]

/-- At the entry the reference parameter has exactly one target, regardless
of which of the parameter's parts the signature observes. -/
theorem entry_tracked (laws : StateLaws σ) (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (entryRoots σ sig) a v) (args : ArgumentsLed σ sig a)
    {T : Root → Option σ.Ty} {x : String} {tx : σ.Ty} (hp : (x, tx, true) ∈ sig.params)
    (given : ∀ p h ty, a.place x = some p → a.store.get? p = some h → σ.referent tx = some ty →
      ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
        (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1) :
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
  have placed := entry_placed laws ha cover hp at_ held ref (given _ _ _ at_ held ref)
  refine ⟨paramTarget σ sig x, ?_, entry_targetAt laws ha cover hp ref at_ held place captured _,
    fun u mem => (placed u mem).1, fun u mem word => ⟨_, (entry_formal ha.1 hp).2, (placed u mem).2 word⟩,
    fun ne => (ne rfl).elim, ?_, entry_fixed laws ha cover args hp at_ held ref place captured⟩
  · rw [entry_ref_targets ha.1 hp ref]
    rfl
  · intro par way sourceTy g cap
    simp only [paramTarget] at cap
    cases hm : (formalReads σ sig x).mode <;> rw [hm] at cap <;> cases cap

end HeldReferences
end DescribeProof
end Kernel
