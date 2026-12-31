module

public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.TypedHandles

/-!
# The typed handles of what a source gives

A part of a value holds the handles the value holds under it, at the types the
value gives them there (`GoodHeld.part`), so a value put together from operands
holds only handles its operands hold, each at the type it has there: an
aggregate from one operand for each field (`agg_good`), a storage from its
literal descriptor and its slots (`storage_good`), and with them what a source
gives (`source_good`) and what an arm's binder takes (`arm_good`)
[OWN-13, SET-1, WIN-1]. A literal holds none.
-/

@[expose] public section


namespace Kernel
namespace HandleTypes

open FitEdit

/-- No path of the value has a handle. -/
def Bare (v : Owned) : Prop := ∀ l o, v.at? l ≠ some (.handle o)

theorem bare_of_handles {v : Owned} (h : v.handles = []) : Bare v := by
  intro l o at_
  have mem := path_handles at_ (show o ∈ (Owned.handle o).handles by simp [Owned.handles])
  rw [h] at mem
  cases mem

variable {Ty : Type} {tc : TypeCells Ty} {H : List (ObjId × ObjKind × Ty)} {T t e S : Ty} {v w : Owned} {i : Nat} {l : Path}

theorem Bare.good (bare : Bare v) : GoodHeld tc H t (.owned v) :=
  goodHeld_plain fun w eq l o => by
    obtain rfl := Held.owned.inj eq
    exact bare l o

/-- A primitive type is no handle's and has no part. -/
theorem primitive_good {h : Held} (prim : tc.primitive t = true) (nh : tc.handle t = false) :
    GoodHeld tc H t h := by
  intro o u mem
  cases h with
  | owned v =>
    obtain ⟨l, e, _, ty, handle, _⟩ := mem_typed.mp (show (o, u) ∈ typedHandles tc t v from mem)
    cases l with
    | nil =>
      obtain rfl : t = e := by simpa [typeAtPath] using ty
      rw [nh] at handle
      cases handle
    | cons i l =>
      have steps := typeAtPath_steps ty
      simp [prim] at steps
  | _ => exact (List.not_mem_nil mem).elim

/-! ## The types along a path -/

theorem at_cons {h : Owned} (at_ : v.at? (i :: l) = some h) : ∃ w, v.at? [i] = some w ∧ w.at? l = some h := by
  rw [show i :: l = [i] ++ l from rfl, ov_at?_append] at at_
  exact Option.bind_eq_some_iff.mp at_

/-- The type under a part is the type under the value. -/
theorem typedAt_part (np : (tc.primitive T || tc.handle T) = false) (el : tc.elem T = none)
    (part : partTy tc T v i = some t) (at_ : v.at? [i] = some w) (ty : typeAtPath tc t w l = some e) :
    typeAtPath tc T v (i :: l) = some e := by
  cases l with
  | nil =>
    have same : t = e := by simpa [typeAtPath] using ty
    simp only [typeAtPath, np, Bool.false_eq_true, ↓reduceIte, el, part, same]
  | cons j r =>
    simp only [typeAtPath, np, Bool.false_eq_true, ↓reduceIte, el, part, at_, Option.bind_some]
    exact ty

/-- A typed path of a value that is no storage goes through a typed part. -/
theorem typedAt_up (el : tc.elem T = none) (ty : typeAtPath tc T v (i :: l) = some e) :
    ∃ t, partTy tc T v i = some t ∧ ∀ w, v.at? [i] = some w → typeAtPath tc t w l = some e := by
  have np := typeAtPath_steps ty
  cases l with
  | nil =>
    simp only [typeAtPath, np, Bool.false_eq_true, ↓reduceIte, el] at ty
    exact ⟨e, ty, fun _ _ => by simp [typeAtPath]⟩
  | cons j r =>
    simp only [typeAtPath, np, Bool.false_eq_true, ↓reduceIte, el] at ty
    obtain ⟨t, part, ty⟩ := Option.bind_eq_some_iff.mp ty
    obtain ⟨w', at', ty⟩ := Option.bind_eq_some_iff.mp ty
    refine ⟨t, part, fun w at_ => ?_⟩
    obtain rfl := Option.some.inj (at'.symm.trans at_)
    exact ty

/-- A typed path of a storage goes through one of its slots. -/
theorem typedAt_slots (el : tc.elem T = some S) (ty : typeAtPath tc T v (i :: l) = some e) :
    i = Layout.slots ∧ ∃ j r, l = j :: r ∧ ∀ w, v.at? [i, j] = some w → typeAtPath tc S w r = some e := by
  have np := typeAtPath_steps ty
  cases l with
  | nil => simp [typeAtPath, np, el] at ty
  | cons j r =>
    simp only [typeAtPath, np, Bool.false_eq_true, ↓reduceIte, el] at ty
    split at ty
    · rename_i slot
      refine ⟨beq_iff_eq.mp slot, j, r, rfl, fun w at_ => ?_⟩
      split at ty
      · rename_i empty
        obtain rfl := List.isEmpty_iff.mp empty
        simpa [typeAtPath] using ty
      · rw [at_, Option.bind_some] at ty
        exact ty
    · cases ty

/-- A part of a value holds only handles the value holds. -/
theorem GoodHeld.part (good : GoodHeld tc H T (.owned v)) (np : (tc.primitive T || tc.handle T) = false)
    (el : tc.elem T = none) (part : partTy tc T v i = some t) (at_ : v.at? [i] = some w) :
    GoodHeld tc H t (.owned w) := by
  intro o u mem
  obtain ⟨l, e, hl, ty, handle, state⟩ := mem_typed.mp (show (o, u) ∈ typedHandles tc t w from mem)
  refine good o u (show (o, u) ∈ typedHandles tc T v from
    mem_typed.mpr ⟨i :: l, e, ?_, typedAt_part np el part at_ ty, handle, state⟩)
  rw [show i :: l = [i] ++ l from rfl, ov_at?_append, at_, Option.bind_some]
  exact hl

/-! ## A value put together from its operands -/

/-- Part `i` of an aggregate of the values `os` is the `i`th. -/
theorem built_part {hp : Bool} {tag : Nat} {os : List Owned}
    (at_ : (Owned.agg hp tag (Parts.ofList (os.map some))).at? [i] = some w) : os[i]? = some w := by
  rw [Owned.at?] at at_
  split at at_
  · rename_i w' hw'
    obtain rfl : w' = w := by simpa [Owned.at?] using at_
    rw [StateProof.get?_ofList, List.getElem?_map] at hw'
    obtain ⟨o, ho, eq⟩ := Option.map_eq_some_iff.mp hw'
    rw [ho, Option.some.inj eq]
  · cases at_

/-- An aggregate that is no storage holds what its operands hold, each at its
field's type. -/
theorem agg_good {hp : Bool} {tag : Nat} {os : List Owned} (el : tc.elem T = none)
    (parts : ∀ (i : Nat) f o, partTy tc T (.agg hp tag (Parts.ofList (os.map some))) i = some f →
      os[i]? = some o → GoodHeld tc H f (.owned o)) :
    GoodHeld tc H T (.owned (.agg hp tag (Parts.ofList (os.map some)))) := by
  intro o u mem
  obtain ⟨l, e, at_, ty, handle, state⟩ := mem_typed.mp
    (show (o, u) ∈ typedHandles tc T (.agg hp tag (Parts.ofList (os.map some))) from mem)
  cases l with
  | nil => simp [Owned.at?] at at_
  | cons i l =>
    obtain ⟨w, part, below⟩ := at_cons at_
    obtain ⟨t, field, ty⟩ := typedAt_up el ty
    exact parts i t w field (built_part part) o u
      (show (o, u) ∈ typedHandles tc t w from mem_typed.mpr ⟨l, e, below, ty w part, handle, state⟩)

variable [DecidableEq Ty]

/-- A storage's literal descriptor holds no handle, and its slots hold what the
operand that gives them holds [WIN-1]. -/
theorem storage_good {b : Body Ty} {parts : List (Leaf Ty)} {os : List Owned} {hp : Bool} {tag : Nat}
    (he : tc.elem t = some S) (typed : storagePartsTyped tc b t S parts = true)
    (lits : ∀ (i : Nat) v o, parts[i]? = some (.lit v) → os[i]? = some o → o = v)
    (bare : ∀ (i : Nat) v, parts[i]? = some (.lit v) → Bare v)
    (uses : ∀ (i : Nat) l o u, parts[i]? = some l → os[i]? = some o → leafTyped tc b u l = true →
      (∃ m, fitsF tc m u o [] = true) ∧ GoodHeld tc H u (.owned o)) :
    GoodHeld tc H t (.owned (.agg hp tag (Parts.ofList (os.map some)))) := by
  intro x u mem
  obtain ⟨l, f, at_, ty, handle, state⟩ := mem_typed.mp
    (show (x, u) ∈ typedHandles tc t (.agg hp tag (Parts.ofList (os.map some))) from mem)
  cases l with
  | nil => simp [Owned.at?] at at_
  | cons i l =>
    obtain ⟨rfl, j, r, rfl, inner⟩ := typedAt_slots he ty
    obtain ⟨o4, slots, below⟩ := at_cons at_
    have fourth := built_part slots
    obtain ⟨y, part, last⟩ := at_cons below
    have ty := inner y (by
      rw [show [Layout.slots, j] = [Layout.slots] ++ [j] from rfl, ov_at?_append, slots, Option.bind_some]
      exact part)
    unfold storagePartsTyped at typed
    split at typed
    · rename_i _ _ _ _ _ c _ _ _ sl _
      simp only [Bool.and_eq_true] at typed
      obtain ⟨_, slotsTyped⟩ := typed
      cases sl with
      | lit v =>
        obtain rfl := lits 3 _ _ rfl fourth
        exact (bare 3 _ rfl _ _ below).elim
      | use p m =>
        simp only at slotsTyped
        cases hu : b.placeTy tc p with
        | none => simp [hu] at slotsTyped
        | some U =>
          simp only [hu, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none,
            Bool.not_eq_true'] at slotsTyped
          obtain ⟨⟨⟨⟨⟨⟨vu, eu⟩, pu⟩, hu', _⟩, su⟩, fu⟩, _⟩ := slotsTyped
          obtain ⟨⟨k, fit⟩, good⟩ := uses 3 (.use p m) o4 U rfl fourth (by simp [leafTyped, hu])
          obtain ⟨sh, st, xs, rfl⟩ := agg_of_fit pu hu' fit
          have eu' := no_view fit
          cases k with
          | zero => simp [fitsF] at fit
          | succ k =>
            simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
              pu, hu', eu', eu, vu, su, fu, Bool.not_false, Bool.true_and, Bool.false_and] at fit
            obtain ⟨-, made⟩ := Bool.and_eq_true_iff.mp fit
            obtain ⟨size, _, _⟩ := parts_to_slots _ _ _ made
            have there : xs.get? j = some (some y) := by
              rw [Owned.at?] at part
              split at part
              · rename_i y' hy'
                obtain rfl : y' = y := by simpa [Owned.at?] using part
                exact hy'
              · cases part
            have less : j < c.toNat := by
              rw [← size]
              exact StateProof.get?_lt xs j _ there
            have field : partTy tc U (.agg sh st xs) j = some S := by
              simp [partTy, vu, fu, less]
            exact good.part (by simp [pu, hu']) eu field part x u
              (show (x, u) ∈ typedHandles tc S y from mem_typed.mpr ⟨r, f, last, ty, handle, state⟩)
    · cases typed

/-- The value a source gives holds, at its destination's type, only handles its
operands hold at theirs, where an operation's value does [SET-1]. -/
theorem source_good {b : Body Ty} {src : Src Ty} {vs : List (Option Held)} {w : Held}
    (typed : srcTyped tc b t src = true) (gives : srcGives tc src vs w = true) (len : vs.length = src.leaves.length)
    (lits : ∀ (i : Nat) v h, src.leaves[i]? = some (.lit v) → vs[i]? = some h → h = some (.owned v))
    (bare : ∀ (i : Nat) v, src.leaves[i]? = some (.lit v) → Bare v)
    (uses : ∀ (i : Nat) l h u, src.leaves[i]? = some l → vs[i]? = some (some h) → leafTyped tc b u l = true →
      (∃ v m, h = .owned v ∧ fitsF tc m u v [] = true) ∧ GoodHeld tc H u h)
    (given : ∀ u ls, src = .op u ls → GoodHeld tc H t w) : GoodHeld tc H t w := by
  cases src with
  | leaf l =>
    simp only [srcGives, beq_iff_eq] at gives
    subst gives
    exact (uses 0 l w t rfl rfl typed).2
  | op u ls => exact given u ls rfl
  | agg heap tag parts =>
    simp only [srcGives] at gives
    split at gives
    · rename_i os hos
      simp only [beq_iff_eq] at gives
      subst gives
      obtain ⟨len', each⟩ := gathered (by
        intro h o
        cases h with
        | none => simp
        | some h => cases h <;> simp) vs os hos
      have olen : os.length = parts.length := len'.trans len
      simp only [srcTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
      obtain ⟨_, typed⟩ := typed
      cases he : tc.elem t with
      | some S =>
        simp only [he] at typed
        refine storage_good he typed (fun i v o hl ho => ?_) bare fun i l o u hl ho ty => ?_
        · have := lits i v _ hl (each i o ho)
          simpa using this
        · obtain ⟨⟨v, m, eq, fit⟩, good⟩ := uses i l _ u hl (each i o ho) ty
          obtain rfl := Held.owned.inj eq
          exact ⟨⟨m, fit⟩, good⟩
      | none =>
        simp only [he] at typed
        refine agg_good he fun i f o part ho => ?_
        have build : ∀ fs : List Ty, fs[i]? = some f →
            (parts.length == fs.length && (parts.zip fs).all fun (l, f) => leafTyped tc b f l) = true →
            GoodHeld tc H f (.owned o) := by
          intro fs hf h
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          have hi : i < parts.length := by
            rw [← olen]
            exact (List.getElem?_eq_some_iff.mp ho).1
          have hl := List.getElem?_eq_getElem hi
          have mem : (parts[i], f) ∈ parts.zip fs :=
            List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, hl, hf])
          exact (uses i _ _ f hl (each i o ho) (h.2 _ mem)).2
        cases hv : tc.variants t with
        | nil =>
          simp only [hv] at typed
          exact build _ (by simpa [partTy, hv] using part) typed
        | cons a l =>
          simp only [hv] at typed
          cases heap with
          | true => simp at typed
          | false =>
            cases hs : (a :: l)[tag]? with
            | none => simp [hs] at typed
            | some fs =>
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at typed
              exact build fs (by simpa [partTy, hv, hs] using part) typed
    · cases gives

/-- What an arm's binder takes holds only handles the operand holds, at the
binder's declared type [OWN-13]. -/
theorem arm_good {b : Body Ty} {q : RPlace Ty} {um : Spell} {tag : Option Nat} {bs : List (String × Nat)}
    {cov : List Nat} {o : Owned} (typed : armFieldsTyped tc b (.use q um) tag bs cov = true)
    (tT : b.placeTy tc q = some T) (fit : ∃ m, fitsF tc m T o [] = true)
    (held : ∀ n, tag = some n → ∃ hp ps, o = .agg hp n ps) {x : String} (mem : (x, i) ∈ bs)
    (good : GoodHeld tc H T (.owned o)) :
    ∃ t, b.decl? x = some (t, .own) ∧ ∀ w, o.at? [i] = some w → GoodHeld tc H t (.owned w) := by
  obtain ⟨el, ⟨hp, n, ps, rfl⟩, t, decl, part⟩ := arm_shape typed tT fit held mem
  exact ⟨t, decl, fun w at_ => good.part (fitsTy_agg_steps
    (show fitsTy tc T (.agg hp n ps) = true from fits_fuel fit (Nat.lt_succ_self _))) el part at_⟩

end HandleTypes
end Kernel
