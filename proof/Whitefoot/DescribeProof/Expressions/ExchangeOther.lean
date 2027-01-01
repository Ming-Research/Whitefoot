module

public import Whitefoot.DescribeProof.Expressions.ExchangeMiddle
public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.StateProof.Header.Locations

/-! # A second indirect write at another root [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes StateProof.FollowsProof StateProof.Growing StateProof.Extend FormsProof

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {y : Owned} {g : Held} {ref root old : String}
  {ty bt : σ.Ty} {t : RefTarget} {steps : Path} {path : SPath}

/-- The version must reach the original place in the intermediate
store. For a sparse entry the physical slot and default representation
are checked there, even if the address in the version did not change. -/
def ExchangeVersion {σ : StateSetting} (st : State σ) (v : SValuation) (store : Store)
    (ref : String) (t : RefTarget) (path : SPath) (p : Place) : Prop :=
  (t.capture == .plain) = true ∧ placeAtPath σ st v t.root (t.path ++ path.canonical st.canon) = some p ∨
    (t.capture == .plain) = false ∧ heldWithin σ st v t (t.capture.source (st.canon ref)) = true ∧
      ∃ q, rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
        (t.capture.below ++ path.canonical st.canon) = some (p, q) ∧
        slotBacked ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) store p q = true

/-- Given the physical selection, the version test is both necessary
and sufficient. It grants no permission to use the reference later. -/
theorem exchange_selected {σ : StateSetting} {st : State σ} {v : SValuation} {store : Store}
    {ref : String} {t : RefTarget} {path : SPath} {p : Place} {g : Held} {ty : σ.Ty}
    (chosen : t.selected v (evalAll σ v st) = true)
    (value : contentIn (evalAll σ v st) (st.canon ref) = some g)
    (type : (st.tyOf (st.canon ref)).bind σ.referent = some ty)
    (physical : selectedPlace σ store (contentIndex (evalAll σ v st)) ty g (path.canonical st.canon) = some p) :
    throughPlace σ st v store ref t path = some p ↔ ExchangeVersion st v store ref t path p := by
  refine ⟨Writes.throughPlace_backed, ?_⟩
  intro version
  unfold throughPlace
  dsimp only
  refine Option.bind_eq_some_iff.2 ⟨(), by rw [chosen]; rfl, Option.bind_eq_some_iff.2 ⟨g, value,
    Option.bind_eq_some_iff.2 ⟨ty, type, Option.bind_eq_some_iff.2 ⟨p, physical, ?_⟩⟩⟩⟩
  rcases version with ⟨plain, addr⟩ | ⟨other, within, q, addr, backed⟩
  · simp only [plain, ↓reduceIte, addr]
    simp [guard]
  · simp only [other, Bool.false_eq_true, ↓reduceIte, addr, Option.bind_some, backed, within]
    simp [guard]

private theorem keyed_parent {s : Store} {r : Root} {d : Path} {m : Sparse} :
    ownedAt s ⟨r, d⟩ = some (.keyed m) ↔
    ∃ x, s.root? r = some (.owned x) ∧ x.at? d = some (.keyed m) := by
  have eq := ownedAt_suffix s ⟨r, []⟩ d
  change ownedAt s ⟨r, d⟩ = _ at eq
  rw [eq, Option.bind_eq_some_iff]
  exact ⟨fun ⟨x, hx, at_⟩ => ⟨x, ownedAt_get hx, at_⟩,
    fun ⟨x, hx, at_⟩ => ⟨x, HeldReferences.ownedAt_some (p := ⟨r, []⟩) hx, at_⟩⟩

/-- A put cannot change the packing of the parent table unless it
replaces a strict ancestor of the selected slot. -/
theorem exchange_table {s u : Store} {h : Option Held} {r : Root} {d : Path} {i : Nat} {m : Sparse}
    (put : s.put p h = some u) (old : ownedAt s ⟨r,d⟩ = some (.keyed m))
    (safe : p.covers ⟨r,d ++ [i]⟩ = true → p = ⟨r,d ++ [i]⟩) :
    ∃ n, ownedAt u ⟨r,d⟩ = some (.keyed n) ∧ n.numbers = m.numbers := by
  let parent : Place := ⟨r,d⟩
  have off : p.covers parent = false := by
    refine Bool.eq_false_iff.2 fun above => ?_
    have eq := safe (HeldReferences.covers_through above (covers_iff.2 ⟨rfl, List.prefix_append _ _⟩))
    rw [eq] at above
    have len := (covers_iff.1 above).2.length_le
    simp [parent] at len
    exact Nat.not_succ_le_self _ len
  by_cases below : parent.covers p = true
  · obtain ⟨rootEq, tail, pathEq⟩ := covers_iff.1 below
    have eq : p = parent.below tail := by
      cases p
      simp only [Place.below, Place.mk.injEq]
      exact ⟨rootEq, pathEq.symm⟩
    rw [eq] at put off
    cases tail with
    | nil => simp [Place.below, parent, covers_self] at off
    | cons j rest =>
      obtain ⟨_, _, _, _, prev, edit, after⟩ := HeldReferences.owned_put put
      cases Option.some.inj (prev.symm.trans old)
      rcases setAt_tag edit with ⟨_,bad,_⟩ | ⟨_,n,_,rfl⟩
      · cases bad
      exact ⟨n, after, setAt_numbers edit⟩
  exact ⟨m, (ownedAt_put (z := parent) put (by simp [Place.overlaps, off, below])).trans old, rfl⟩

private theorem entry_nonempty {src : RangeSource} {idx : String → Option Int}
    {loc : Option Place} {parent capture : Option Held} {tr : Option σ.Ty} {x : Owned} {k : Path}
    (entry : src.entryPart σ idx loc parent capture tr path x k = true) : k ≠ [] := by
  rintro rfl
  unfold RangeSource.entryPart at entry
  split at entry
  · obtain ⟨_, _, check⟩ := (Option.any_eq_true _ _).1 entry
    obtain ⟨_, _, check⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 check).2
    obtain ⟨_, _, check⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 check).2
    obtain ⟨slot, _, check⟩ := (Option.any_eq_true _ _).1 check
    split at check
    · have eq := eq_of_beq (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 check).1).2
      rw [List.take_nil] at eq
      subst slot
      simp at check
    · cases check
  · cases entry

/-- A sparse entry consumes at least one slot, so an empty version
path always passed the ordinary aggregate check. -/
theorem exchange_empty_part {src : RangeSource}
    (addr : rangeAddress σ S v src path = some (q,[])) :
    ((S.rootVer src.root).bind (contentValue (evalAll σ v S))).any (·.partAt []) = true := by
  obtain ⟨x, ver, check⟩ := (Option.any_eq_true _ _).1 (rangeAddress_spec addr).2
  refine (Option.any_eq_true _ _).2 ⟨x,ver,?_⟩
  rcases Bool.or_eq_true_iff.1 check with plain | entry
  · exact plain
  exact (entry_nonempty (Bool.and_eq_true_iff.1 entry).2 rfl).elim

theorem exchange_backed {s u : Store} {h : Option Held} {src : RangeSource} {k : Path}
    (put : s.put p h = some u) (safe : p.covers q = true → p = q)
    (addr : rangeAddress σ S v src path = some (q,k))
    (backed : slotBacked ((S.rootVer src.root).bind (contentValue (evalAll σ v S))) s q k = true) :
    slotBacked ((S.rootVer src.root).bind (contentValue (evalAll σ v S))) u q k = true := by
  obtain ⟨x, ver, check⟩ := (Option.any_eq_true _ _).1 (rangeAddress_spec addr).2
  unfold slotBacked at backed ⊢
  simp only [ver, Option.bind_some] at backed ⊢
  split at backed
  · next m key =>
    have nonempty : k ≠ [] := by
      rcases Bool.or_eq_true_iff.1 check with plain | entry
      · simp [Owned.partAt, key] at plain
      exact entry_nonempty (Bool.and_eq_true_iff.1 entry).2
    obtain ⟨d, i, rfl⟩ := snoc_of_ne nonempty
    obtain ⟨index, actual⟩ := Bool.and_eq_true_iff.1 backed
    have ne : q.path ≠ [] := by
      intro empty
      simp [empty] at index
    obtain ⟨r, parts⟩ := q
    obtain ⟨pre, j, rfl⟩ := snoc_of_ne (show parts ≠ [] from ne)
    simp only [List.dropLast_concat] at actual
    split at actual
    · next w rootAt =>
      split at actual
      · next table here =>
        obtain ⟨n, now, numbers⟩ := exchange_table put (keyed_parent.2 ⟨w, rootAt, here⟩) safe
        obtain ⟨w', newRoot, newAt⟩ := keyed_parent.1 now
        simp only [List.dropLast_concat, newRoot, newAt, numbers]
        exact Bool.and_eq_true_iff.2 ⟨index, actual⟩
      · cases actual
    · cases actual
  · rfl

theorem exchange_other_version_at (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    (put : a.store.put p (some (.owned y)) = some b.store) (safe : p.covers q = true → p = q)
    (other : t.root ≠ root) (mem : t ∈ S.targetsOf S.nodes.length ref)
    (place : throughPlace σ S v a.store ref t path = some q) :
    ExchangeVersion T w b.store ref t path q := by
  have holds : w.holds = v.holds := by funext c; unfold SValuation.holds; rw [took]
  have was := (Writes.throughPlace_val places holds memo a.store ref t path).trans place
  obtain ⟨_,_,_,_,typed,_,selected⟩ := HeldReferences.through_parts was
  have has_ := has_of_tyOf typed
  have ok := targetsOf_ok (wellFormed_iff.1 wf) _ _ _ mem
  have hasPath := (known_subscripts (selectedPlace_indexed selected)).2
  have targetPath : ∀ below : SPath, (∀ y ∈ below.subscripts, S.has y = true) →
      ∀ y ∈ SPath.subscripts (below ++ path.canonical S.canon), S.has y = true := by
    intro below each y inside
    rw [subscripts_append] at inside
    rcases List.mem_append.1 inside with inside | inside
    · exact each y inside
    · exact hasPath y inside
  rcases Writes.throughPlace_backed was with ⟨plain,found⟩ | ⟨nonplain,within,k,addr,backed⟩
  · refine .inl ⟨plain, ?_⟩
    rw [write.rooted.canon]
    exact exchange_path_other wf write other (targetPath t.path ok.path) found
  · have source : S.has (t.capture.source (S.canon ref)) = true := by
      cases capture : t.capture with
      | element parent below =>
        exact ok.operands parent (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_right _ List.mem_cons_self)))
      | _ => exact has_
    have below : ∀ y ∈ t.capture.below.subscripts, S.has y = true := by
      intro y inside
      cases capture : t.capture with
      | element parent below =>
        rw [capture] at inside
        exact ok.operands y (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_left _ inside)))
      | _ => rw [capture] at inside; cases inside
    obtain ⟨ver,hv⟩ : ∃ ver, S.rootVer t.root = some ver := by
      cases hv : S.rootVer t.root with
      | none => simp [heldWithin,hv] at within
      | some ver => exact ⟨_,rfl⟩
    obtain ⟨new,now,content,types⟩ := exchange_version wf write other hv
    refine .inr ⟨nonplain, ?within, k, ?address, ?backed⟩
    case address =>
      rw [write.rooted.canon,write.rooted.rangeSource,
        exchange_range_other wf write (src := S.rangeSource t.root (t.capture.source (S.canon ref)))
          other hv rfl (by simpa only [State.rangeSource,canon_of_has wf source] using source) (targetPath _ below),addr]
    case backed =>
      have kept := exchange_backed put safe addr backed
      change slotBacked ((S.rootVer t.root).bind (contentValue (evalAll σ w S))) b.store q k = true at kept
      rw [now, Option.bind_some, contentValue_eq, content]
      rw [hv, Option.bind_some, contentValue_eq] at kept
      exact kept
    rw [write.rooted.canon]
    have parent : (S.projectionOf t.root).bind (contentIn (evalAll σ w T)) =
        (S.projectionOf t.root).bind (contentIn (evalAll σ w S)) := by
      cases here : S.projectionOf t.root with
      | none => rfl
      | some c => exact write.same.content c ((Later.refl wf w).capture here)
    have locs := Locations.locations_in t wf write.wf.wellFormed write.rooted.adds.nodes source
    unfold heldWithin State.writeSource State.rangeSource at within ⊢
    dsimp only at within ⊢
    rw [write.rooted.canon,canon_of_has wf source,locs,write.rooted.projectionOf,now]
    rw [hv, canon_of_has wf source] at within
    simpa only [Option.any_some, parent, write.same.content _ source, write.same.types _ source,
      types, contentValue_eq, content] using within

theorem exchange_other_address (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    (put : a.store.put p (some (.owned y)) = some b.store) (safe : p.covers q = true → p = q)
    (other : t.root ≠ root) (mem : t ∈ S.targetsOf S.nodes.length ref)
    (place : throughPlace σ S v a.store ref t path = some q)
    (chosen : t.selected w (evalAll σ w T) = true)
    (value : contentIn (evalAll σ w T) (T.canon ref) = some g)
    (type : (T.tyOf (T.canon ref)).bind σ.referent = some ty)
    (sel : selectedPlace σ b.store (contentIndex (evalAll σ w T)) ty g (path.canonical T.canon) = some q) :
    throughPlace σ T w b.store ref t path = some q := by
  exact (exchange_selected (path := path) chosen value type sel).2
    (exchange_other_version_at (b := b) wf write memo places took put safe other mem place)

end Kernel.DescribeProof
