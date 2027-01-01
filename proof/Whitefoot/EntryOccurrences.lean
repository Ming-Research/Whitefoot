module

public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.EntryBindings
public import Whitefoot.EntryHandleTypes
public import Whitefoot.OwnProofs.CallFill

/-! # The declarations at the actual paths of handles received at entry -/

@[expose] public section


namespace Kernel.EntryBindings

variable {T P : Type} [DecidableEq T] {tc : TypeCells T} {s : EntryStart}
  {constants : List (String × T × Owned)} {ct : String → T} {ot : Nat → T} {b : Body T} {nodes : NodeMap P T} {initial : CreationList T}

/-- Use the path supplied by the caller, even if another path holds a
handle of the same object. The type is the one checked at that path. -/
theorem at_path {t : T} {v : Owned} {l : Path} {i : Nat} {z : StartObject}
    (value : startValue tc s.objects ot t v = true)
    (found : v.at? l = some (.handle ([], i))) (get : s.objects[i]? = some z) :
    ∃ e, typeAtPath tc t v l = some e ∧ tc.object e = some (z.kind, ot i) := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp value).2 l
    (HandleTypes.mem_paths l v found)
  cases ty : typeAtPath tc t v l with
  | none => simp [found, ty] at check
  | some e =>
    refine ⟨e, rfl, ?_⟩
    cases kind : z.kind <;> simp [found, ty, startHandle, get, kind] at check
    all_goals first | exact check | exact TypeCells.object_of_state check

/-- The address of the original caller handle at entry, from the caller
declaration and the very same object type map used for the arguments. -/
theorem caller_address {x : String} {v : Owned} {l : Path} {i : Nat} {z : StartObject}
    {store : Store} {rt : Root → Option T}
    (typed : StartTyped tc (some b) constants s ct ot) (caller : (x, v) ∈ s.caller)
    (found : v.at? l = some (.handle ([], i))) (get : s.objects[i]? = some z)
    (root : store.root? (.binding ([], 0) x) = some (.owned v))
    (decl : rt (.binding ([], 0) x) = some (ct x)) :
    ∃ e, typeAtPath tc (ct x) v l = some e ∧
      RowEdit.addressTy tc store rt ⟨.binding ([], 0) x, l⟩ = some e ∧
      tc.object e = some (z.kind, ot i) := by
  obtain ⟨e, path, obj⟩ := at_path (typed.caller x v caller).1 found get
  refine ⟨e, path, ?_, obj⟩
  simp only [RowEdit.addressTy, decl, Option.bind_some]
  apply CallFill.walk_route
  have here : store.get? ⟨.binding ([], 0) x, []⟩ = some (.owned v) := root
  rw [RowKept.walk_owned here, path]

theorem actual_handle {inv : Inventory} {lengths : Owned → Option (List Nat)} {e : Ty}
    {u : ObjKind × Ty} (obj : (L3.actualCells inv lengths).object e = some u) :
    (L3.actualCells inv lengths).handle e = true := by
  change L3.objectType inv e = _ at obj
  change L3.rowHandle inv e = true
  unfold L3.rowHandle
  unfold L3.objectType at obj
  split at obj <;> first | contradiction | simp_all

private theorem occurrence
    (flag : ∀ e u, tc.object e = some u → tc.handle e = true)
    (formed : s.Formed) (types : EntryCreationTypes s nodes ot initial)
    {r : Root} {v : Owned} {t : T} (held : s.Holds r (.owned v))
    (value : startValue tc s.objects ot t v = true) (o : ObjId) (mem : o ∈ v.handles) :
    ∃ u, (o, u) ∈ typedHandles tc t v ∧ (o, u) ∈ initial := by
  obtain ⟨i, rfl, lt⟩ := formed.known o (held.handles_mem mem)
  let z := s.objects[i]
  have get : s.objects[i]? = some z := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
  obtain ⟨l, found⟩ := HandlePlaces.owned_path v mem
  obtain ⟨e, path, obj⟩ := at_path value found get
  exact ⟨(z.kind, ot i), HandleTypes.mem_typed.mpr ⟨l, e, found, path, flag _ _ obj, obj⟩,
    (types.listed _ _ _).mpr ⟨i, z, get, rfl, rfl, rfl⟩⟩

/-- Enumerate every occurrence from the same joint choice of types.
The saved reference suffix contributes no owned arguments. -/
theorem handles {U : Type} {ps : List (String × U × Bool)}
    (flag : ∀ e u, tc.object e = some u → tc.handle e = true)
    (modes : sameModes ps b.params) (received : Receives ps s.args)
    (formed : s.Formed) (typed : StartTyped tc (some b) constants s ct ot)
    (types : EntryCreationTypes s nodes ot initial) :
    EntryHandleTypes tc s initial ct ot (some b) where
  args := by
    intro x v arg
    obtain ⟨t, param⟩ := (of_received modes received typed).2.2.2 x v arg
    obtain ⟨w, other, value⟩ := typed.args b rfl x t param
    have eq := (EntryStart.lookup_of_mem formed.args other).symm.trans
      (EntryStart.lookup_of_mem formed.args arg)
    obtain rfl := Held.owned.inj (Option.some.inj eq)
    exact ⟨b, t, rfl, param, occurrence flag formed types (.arg arg) value⟩
  caller := fun x v mem => occurrence flag formed types (.caller mem) (typed.caller x v mem).1
  objects := fun i z get => occurrence flag formed types (.object get) (typed.objects i z get).1

end Kernel.EntryBindings

namespace Kernel.EntryBindings

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {s : EntryStart}
  {ct : String → T} {ot : Nat → T} {b : Body T}

/-- Apply to the exact caller witness carried by a source, including
the outermost handle of a chain through nested frozen objects. -/
theorem source_type {q : Place} {k : ObjId} {store : Store} {rt : Root → Option T}
    {constants : List (String × T × Owned)}
    (formed : s.Formed) (typed : StartTyped tc (some b) constants s ct ot)
    (flag : ∀ e u, tc.object e = some u → tc.handle e = true)
    (roots : ∀ a h, s.Holds a h → store.root? a = some h)
    (decl : ∀ x v, (x, v) ∈ s.caller → rt (.binding ([], 0) x) = some (ct x))
    (source : ∃ x v, (x, v) ∈ s.caller ∧ q.root = .binding ([], 0) x ∧ v.at? q.path = some (.handle k)) :
    ∃ i z e, k = ([], i) ∧ s.objects[i]? = some z ∧ RowEdit.addressTy tc store rt q = some e ∧
      tc.handle e = true ∧ tc.object e = some (z.kind, ot i) := by
  obtain ⟨x, v, mem, root, found⟩ := source
  have held : s.Holds (.binding ([], 0) x) (.owned v) := .caller mem
  have has : k ∈ v.handles := path_handles found List.mem_cons_self
  obtain ⟨i, rfl, lt⟩ := formed.known k (held.handles_mem has)
  let z := s.objects[i]
  have get : s.objects[i]? = some z := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
  obtain ⟨e, _, addr, kind⟩ := caller_address typed mem found get (roots _ _ held) (decl x v mem)
  rw [← root] at addr
  exact ⟨i, z, e, rfl, get, addr, flag _ _ kind, kind⟩

end Kernel.EntryBindings
