import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.ReleaseOwners

/-!
# Part L4, block D, part 4d (#1573): typed positions after a row

An entry target keeps its typed position because no write of the row
replaces one of its proper ancestors, and the declared type of its root
does not change:

* a write in another activation lies under a `writes` entry's selection
  (`writesUnderRow`). On the same parameter it is at or below a target,
  whose slots all have one depth. On another parameter the caller's
  comparison (`rowsApartHeld`) excludes a strict ancestor
  (`rowApartFrom_protected`);
* a write in this activation has another root, since entry targets lie
  outside it (`passedRefsOutside`);
* a write at a state's place reaches it through a parameter, or comes from a
  statement of this node, which `atomicSources` excludes when an entry names
  a state;
* a stack binding's or a constant's declared type does not read the store.
  A state's does, through statement bindings. This activation holds none for
  an entry's state at either end (`atomicSources`), and the row writes no
  other activation's statement binding, since such a binding is a reference
  variable and a write elsewhere lies under a typed entry target.

An argument temporary of a self-tail call has the address type
`RowTailSelections` gives in the final store. Its fit with no pending
destination makes its place hold a value, so each parent on the way is
occupied and the address type is the type read from the root's value. A node
with no self-tail call leaves no prepared reference (`noPreparedRefs`).
-/

namespace Kernel
namespace EntriesTyped

section Store
variable {Ty : Type} [DecidableEq Ty]

/-- A list's first result is the same under two functions that agree on it. -/
theorem findSome?_congr {α β : Type} {F G : α → Option β} :
    ∀ {l : List α}, (∀ g ∈ l, F g = G g) → l.findSome? F = l.findSome? G
  | [], _ => rfl
  | g :: l, h => by
    simp only [List.findSome?, h g (by simp)]
    cases G g with
    | some _ => rfl
    | none => exact findSome?_congr fun x hx => h x (by simp [hx])

/-- A list's first match is the same under two tests that agree on it. -/
theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?, h x (by simp)]
    cases q x with
    | true => rfl
    | false => exact find?_congr fun y hy => h y (by simp [hy])

omit [DecidableEq Ty] in
/-- No statement binding of the activation holds the whole state. -/
theorem find_apart {b : Body Ty} {act : ActId} {s : Store} {o : ObjId}
    (h : b.stateApart act s o = true) :
    b.atomicBinders.find? (fun x => s.root? (.binding act x) == some (.ref ⟨.state o, []⟩)) = none := by
  apply List.find?_eq_none.mpr
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- An edit changes only the root its place lies under. -/
theorem root_edit {s t : Store} {p : Place} {r : Root} (h : RowKept.Edit s t p) (hr : r ≠ p.root) :
    t.root? r = s.root? r := by
  have hn : p.covers ⟨r, []⟩ ≠ true := fun c => hr (ov_covers_iff.mp c).1
  rcases h.at_place hn with eq | ⟨_, _, l, _, _, _, addr, _⟩
  · exact eq.symm
  · have root : p.root = r := by rw [addr]; rfl
    exact absurd root.symm hr

/-- A place under another root is no ancestor of `z`. -/
theorem protect_apart {p z : Place} (h : p.root ≠ z.root) : RowKept.Protected p z := by
  intro r hr _ hp
  exact h ((ov_covers_iff.mp hp).1.symm.trans (ov_covers_iff.mp hr).1.symm)

/-- Every place a held reference selects lies at one depth. -/
theorem target_length {s : Store} {act : ActId} {x : String} {v : Held}
    (wf : heldWellFormed s act = true) (saved : s.root? (.binding act (entryName x)) = some v)
    {q z : Place} (hz : z ∈ v.targets.getD []) (hq : q ∈ v.targets.getD []) :
    z.path.length = q.path.length := by
  cases v with
  | owned => simp [Held.targets] at hq
  | ref y =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at hq hz
    subst hq
    subst hz
    rfl
  | range b es =>
    simp only [heldWellFormed, rangesWellFormed, Bool.and_eq_true] at wf
    obtain ⟨slots, _⟩ := ov_range_ok (List.all_eq_true.mp wf.2 _ (ov_root?_mem saved))
    simp only [Held.targets, Option.getD_some] at hq hz
    obtain ⟨k, rfl⟩ := slots q hq
    obtain ⟨k', rfl⟩ := slots z hz
    simp [Place.below]

/-- The typed position reads the root's declared type only. -/
theorem typedAt_root {tc : TypeCells Ty} {s : Store} {rt rt' : Root → Option Ty}
    {ty : Ty} {q : Place} (h : rt' q.root = rt q.root) :
    typedAt tc s rt' ty q = typedAt tc s rt ty q := by
  unfold typedAt
  revert h
  cases q.root <;> intro h <;> simp only [h]

/-- A value below a place lies in a value held at it. -/
theorem get_owned_of_below {s : Store} {a : Place} {l : Path} {w : Owned} (hl : l ≠ [])
    (hw : s.get? (a.below l) = some (.owned w)) : ∃ v, s.get? a = some (.owned v) := by
  obtain ⟨r, path⟩ := a
  have root : ∃ v0, s.root? r = some (.owned v0) ∧ v0.at? (path ++ l) = some w := by
    have ne : path ++ l ≠ [] := by simp [hl]
    revert hw
    simp only [Store.get?, Place.below]
    cases hp : path ++ l with
    | nil => exact absurd hp ne
    | cons k ks =>
      cases hr : s.root? r with
      | none => simp
      | some x =>
        cases x with
        | owned v0 => intro hw; exact ⟨v0, rfl, by simpa using hw⟩
        | ref _ => simp
        | range _ _ => simp
  obtain ⟨v0, hr, hat⟩ := root
  rw [ov_at?_append] at hat
  cases path with
  | nil => exact ⟨v0, by simp [Store.get?, hr]⟩
  | cons k ks =>
    cases hv : v0.at? (k :: ks) with
    | none => simp [hv] at hat
    | some v1 => exact ⟨v1, by simp [Store.get?, hr, hv]⟩

omit [DecidableEq Ty] in
/-- Where the place an address ends at holds a value, the address type is
the type read along the path from the value at its start. -/
theorem route_walk {tc : TypeCells Ty} {s : Store} (l : Path) (a : Place) (u t : Ty)
    (h : RowEdit.route tc s a u l = some t) (occ : ∃ w, s.get? (a.below l) = some (.owned w)) :
    RowKept.walk tc s a u l = some t := by
  cases l with
  | nil =>
    simp only [RowEdit.route, Option.some.injEq] at h
    subst h
    simp [RowKept.walk]
  | cons i rest =>
    rw [RowEdit.route] at h
    split at h
    · contradiction
    · cases el : tc.elem u with
      | none =>
        simp only [el] at h
        split at h
        · rename_i v hv
          cases f : partTy tc u v i with
          | none => simp [f] at h
          | some c =>
            simp only [f, Option.bind_some] at h
            rw [RowKept.walk_field el]
            simp only [RowKept.fieldType, hv, f, Option.bind_some]
            exact route_walk rest (a.below [i]) c t h (by simpa [Place.below] using occ)
        · contradiction
      | some e =>
        cases rest with
        | nil => simp [el] at h
        | cons j tail =>
          by_cases hi : i == Layout.slots
          · simp only [el, hi, ite_true] at h
            obtain ⟨w, hw⟩ := occ
            rw [RowKept.walk_slot el, ite_eq_left ⟨beq_iff_eq.mp hi, get_owned_of_below (by simp) hw⟩]
            exact route_walk tail (a.below [i, j]) e t h ⟨w, by simpa [Place.below] using hw⟩
          · simp [el, hi] at h
termination_by l.length

/-- An address type at an occupied place is its typed position. -/
theorem typed_of_address {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    (addr : RowEdit.addressTy tc s rt q = some t) (occ : ∃ v, s.get? q = some (.owned v)) :
    typedAt tc s rt t q = true := by
  unfold RowEdit.addressTy at addr
  cases hr : rt q.root with
  | none => simp [hr] at addr
  | some u =>
    simp only [hr, Option.bind_some] at addr
    have eq : (⟨q.root, []⟩ : Place).below q.path = q := by cases q; simp [Place.below]
    have walk := route_walk q.path ⟨q.root, []⟩ u t addr (by rw [eq]; exact occ)
    have tu : typeUnder tc s u ⟨q.root, []⟩ q = some t := by rw [RowKept.walk_root]; exact walk
    unfold typedAt
    revert hr tu
    cases q.root <;> intro hr tu <;> simp [hr, tu]

omit [DecidableEq Ty] in
/-- A fit with no exempt place needs a value at the place. -/
theorem occupied {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) : ∃ v, s.get? q = some (.owned v) := by
  unfold holdsFitExcept at h
  cases hg : s.get? q with
  | none => simp [hg, exemptUnder] at h
  | some x =>
    cases x with
    | owned v => exact ⟨v, rfl⟩
    | ref _ => simp [hg, exemptUnder] at h
    | range _ _ => simp [hg, exemptUnder] at h

omit [DecidableEq Ty] in
theorem elem_of_rangeElem {tc : TypeCells Ty} {t e : Ty} (h : tc.rangeElem? t = some e) :
    tc.elem t = some e := by
  unfold TypeCells.rangeElem? at h
  split at h
  · cases h
  · exact h

/-- The temporary of argument `k` is found at index `k`. -/
theorem find_arg {n k : Nat} (hk : k < n) :
    (List.range n).find? (fun i => tempName "arg" i == tempName "arg" k) = some k := by
  cases h : (List.range n).find? (fun i => tempName "arg" i == tempName "arg" k) with
  | none =>
    have := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
    simp at this
  | some j =>
    have hj := List.find?_some h
    simp only [beq_iff_eq] at hj
    rw [ReleaseOwners.arg_inj hj]

/-- What `bindingTyped` asks of an entry binding, read from its selection. -/
private def selTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (t : Ty) : Option Sel → Bool
  | some (.one q) => typedAt tc s rt t q
  | some (.elems _ es) =>
    match tc.elem t with
    | some e => es.all (typedAt tc s rt e)
    | none => false
  | none => true

private theorem entry_selTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) :
    bindingTyped tc s rt act t (entryName x) = selTyped tc s rt t (rootSel s act (.refParam x)) := by
  unfold bindingTyped
  simp only [rootSel]
  cases s.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

/-- A prepared temporary of a reference parameter whose selection has the
parameter's address type is typed, its fit giving the values on the way. -/
theorem temp_typed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {k : Nat} {x : String} {t : Ty} (param : b.params[k]? = some (x, t, .ref))
    (fit : temporariesFit tc s b act [] = true) {v : Held} {sel : Sel}
    (stored : s.root? (.binding act (tempName "arg" k)) = some v) (held : v.sel? = some sel)
    (typed : RowEdit.selectionTyped tc s rt t sel = true) :
    bindingTyped tc s rt act t (tempName "arg" k) = true := by
  have idx : k < b.params.length := (List.getElem?_eq_some_iff.mp param).1
  have mem : Root.binding act (tempName "arg" k) ∈ s.activationRoots act :=
    List.mem_filterMap.mpr ⟨_, ov_root?_mem stored, by simp⟩
  have ok := List.all_eq_true.mp fit _ mem
  simp only [Creation.argument_name, Bool.not_true, Bool.false_or, find_arg idx, stored] at ok
  unfold bindingTyped
  rw [stored]
  cases v with
  | owned o => simp [Held.sel?] at held
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at held
    subst held
    simp only [param, selFitsExcept, Held.sel?] at ok
    simp only [RowEdit.selectionTyped, beq_iff_eq] at typed
    exact typed_of_address typed (occupied ok)
  | range base es =>
    simp only [Held.sel?, Option.some.injEq] at held
    subst held
    obtain ⟨_, e, _, _, he, _, addr⟩ := RowEdit.range_types typed
    simp only [param, selFitsExcept, Held.sel?, he] at ok
    simp only [elem_of_rangeElem he]
    exact List.all_eq_true.mpr fun q hq =>
      typed_of_address (addr q hq) (occupied (List.all_eq_true.mp ok q hq))

/-- With no prepared reference, an argument temporary selects nothing. -/
theorem temp_unprepared {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {t : Ty}
    {k : Nat} (empty : noPreparedRefs s act = true) :
    bindingTyped tc s rt act t (tempName "arg" k) = true := by
  unfold bindingTyped
  cases hr : s.root? (.binding act (tempName "arg" k)) with
  | none => rfl
  | some h =>
    have ok := List.all_eq_true.mp empty _ (ov_root?_mem hr)
    cases h with
    | owned o => rfl
    | ref q => simp [Held.targets, Creation.argument_name] at ok
    | range b es => simp [Held.targets, Creation.argument_name] at ok

end Store

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The incoming frame's separation, typed positions and well-formed held
references. -/
theorem inputFacts (d : RowContext C P Ty) :
    rowsApartHeld d.m.store d.b d.f.act = true ∧
      entriesTyped d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act = true ∧
      heldWellFormed d.m.store d.f.act = true := by
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  exact ⟨agree.1.2.1.1, agree.1.2.1.2.1, agree.1.2.2⟩

/-- The realized row checked the sources of state at its two ends. -/
theorem atomicChecks (d : RowContext C P Ty) :
    atomicSources d.context d.m.store d.store d.f.act d.input d.node
      (callersOutsideState (nodeAt? d.R.tc d.R.prog d.R.pr) d.R.nodeOf (d.st.frames.drop 1) d.m.store) = true := by
  obtain ⟨fn, j, point, real⟩ := realizes_at d.reached.1 d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have ok := d.result
  unfold Realized.result at ok
  rw [ok] at real
  exact stepRealizes_atomicSources real (RowEditEvents.node_at d.toRowRun)

/-- An entry naming a state excludes every location of the node rooted at
a statement's binding. -/
theorem atomicSources_noLocal {c : Ctx Ty} {entry after : Store} {act : ActId}
    {a : AState Ty} {node : Node Ty} {callers : Bool} {e : RowEntry} {v : Held} {q : Place} {o : ObjId}
    (sources : atomicSources c entry after act a node callers = true) (mem : e ∈ c.body.row)
    (saved : entry.root? (.binding act (entryName e.path.param)) = some v)
    (target : q ∈ v.targets.getD []) (root : q.root = .state o)
    {sa : SAccess Ty} (hsa : sa ∈ nodeAccesses c a node.evs) {l : Loc Ty} (hl : l ∈ sa.locs) {y : String}
    (hy : l.root = .state y) : False := by
  unfold atomicSources at sources
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sources).2 e mem
  simp only [saved, Option.all_some, Held.allStates, Bool.and_eq_true] at h
  have checked := List.all_eq_true.mp h.2 q target
  simp only [root, Bool.and_eq_true] at checked
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked.1.1.2 sa hsa) l hl
  simp [hy] at ok

/-- Activations are distinct along a reached stack. -/
theorem stack_unique (d : RowContext C P Ty) {g h : Frame P} (hg : g ∈ d.st.frames) (hh : h ∈ d.st.frames)
    (eq : g.act = h.act) : g = h := by
  have order := (waitingStackOrder C P Ty d.R d.m d.reached).1 d.st
    (List.mem_of_find?_eq_some d.running.2.2.1)
  have older (younger rest : List (Frame P)) (f k : Frame P) (split : d.st.frames = younger ++ f :: rest)
      (hk : k ∈ rest) (same : k.act = f.act) : False := by
    have out := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (order younger f rest split)).2 k hk
    simp [same] at out
  obtain ⟨y, o, split⟩ := List.append_of_mem hg
  rw [split] at hh
  rcases List.mem_append.mp hh with hy | ho
  · obtain ⟨y1, y2, hy'⟩ := List.append_of_mem hy
    exact (older y1 (y2 ++ g :: o) h g (by rw [split, hy']; simp) (by simp) eq).elim
  · rcases List.mem_cons.mp ho with he | ho'
    · exact he.symm
    · exact (older y o g h split ho' eq.symm).elim

omit [Code C P] [DecidableEq Ty] in
/-- A stack binding with a declared type is an own-mode binding of the
frame of its activation. -/
theorem binding_typed {R : Realized C P Ty} {frames : List (Frame P)} {s : Store} {a : ActId} {x : String}
    {u : Ty} (h : R.rootTy frames s (.binding a x) = some u) :
    ∃ g ∈ frames, g.act = a ∧ ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      b.decl? x = some (u, .own) := by
  simp only [Realized.rootTy, stackRootTy] at h
  cases hf : frames.find? (·.act == a) with
  | none => simp [hf] at h
  | some g =>
    simp only [hf] at h
    refine ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    cases hn : R.nodeOf g.point with
    | none => simp [hn] at h
    | some nj =>
      obtain ⟨fn, j⟩ := nj
      cases hb : R.prog[fn]? with
      | none => simp [hn, hb] at h
      | some b =>
        refine ⟨fn, j, b, by first | rfl | exact hn, by first | rfl | exact hb, ?_⟩
        cases hd : b.decl? x with
        | none => simp [hn, hb, hd] at h
        | some dm =>
          obtain ⟨t, mode⟩ := dm
          cases mode with
          | own =>
            simp only [hn, hb, hd, Option.bind_some, Option.some.injEq] at h
            rw [h]
          | ref => simp [hn, hb, hd] at h

/-- The binders of an atomic statement of a body of the program are
reference variables. -/
theorem atomic_ref_of (d : RowContext C P Ty) {fn : Nat} {b : Body Ty} (hb : d.R.prog[fn]? = some b)
    {x : String} (hx : x ∈ b.atomicBinders) : ∃ t, b.decl? x = some (t, .ref) := by
  obtain ⟨node, hn, hmem⟩ := List.mem_flatMap.mp hx
  obtain ⟨ev, hev, hbegin⟩ := List.mem_filterMap.mp hmem
  cases ev with
  | atomicBegin y h g =>
    have hy : y = x := by simpa using hbegin
    subst hy
    have typed := (callsTyped_at d.reached.1.2.2.2.1 hb hn hev).1
    simp only [evTyped] at typed
    split at typed <;> first | contradiction | exact ⟨_, ‹_›⟩
  | _ => simp at hbegin

/-- The row writes no statement binding of an older frame: a write in another
activation lies under an entry target, whose root is an own-mode binding. -/
theorem binder_kept (d : RowContext C P Ty) {g : Frame P} (hg : g ∈ d.st.frames) (ha : g.act ≠ d.f.act)
    {fn j : Nat} {bg : Body Ty} (hn : d.R.nodeOf g.point = some (fn, j)) (hb : d.R.prog[fn]? = some bg)
    {x : String} (hx : x ∈ bg.atomicBinders) :
    d.store.root? (.binding g.act x) = d.m.store.root? (.binding g.act x) := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun s _ => s.root? (.binding g.act x) = d.m.store.root? (.binding g.act x)) rfl ?_
  intro row s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, _⟩
  · rw [← eq]; exact ih
  by_cases hr : a.place.root = .binding g.act x
  · exfalso
    have out : OutsideActivation d.f.act a.place := ⟨g.act, x, hr, ha⟩
    obtain ⟨q, _, cover, ty, typed⟩ := RowKept.entry d a
      (RowKept.covered_here (⟨row, s, acc, a, added, next, t, path, step, rest⟩ : RowAccess d.toRowRun)).2 wr out
    have qr : q.root = .binding g.act x := (ov_covers_iff.mp cover).1.symm.trans hr
    obtain ⟨u, hu, _⟩ := RowKept.typed_binding qr typed
    rw [qr] at hu
    obtain ⟨g', hg', hact, fn', j', b', hn', hb', hd⟩ := binding_typed hu
    obtain rfl := stack_unique d hg' hg hact
    rw [hn] at hn'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    obtain ⟨t', ht'⟩ := atomic_ref_of d hb hx
    rw [ht'] at hd
    simp at hd
  · rw [root_edit edit (fun e => hr e.symm)]
    exact ih

/-- The declared type of a state no statement binding of this activation
holds at either end is the same after the row. -/
theorem stateTy_kept (d : RowContext C P Ty) {o : ObjId}
    (inA : d.b.stateApart d.f.act d.m.store o = true) (outA : d.b.stateApart d.f.act d.store o = true) :
    d.R.rootTy d.st.frames d.store (.state o) = d.R.rootTy d.st.frames d.m.store (.state o) := by
  simp only [Realized.rootTy, stackRootTy]
  refine findSome?_congr fun g hg => ?_
  by_cases ha : g.act = d.f.act
  · obtain rfl := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running g hg ha
    simp only [d.point, d.body, Option.bind_some, find_apart outA, find_apart inA, Option.bind_none]
  · cases hn : d.R.nodeOf g.point with
    | none => simp
    | some nj =>
      obtain ⟨fn, j⟩ := nj
      cases hb : d.R.prog[fn]? with
      | none => simp [hb]
      | some bg =>
        have hf := find?_congr (l := bg.atomicBinders)
          (p := fun x => d.store.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩))
          (q := fun x => d.m.store.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩))
          (fun x hx => by simp only [binder_kept d hg ha hn hb hx])
        simp only [Option.bind_some, hb, hf]

/-- The declared type of an entry target's root is the same after the row. -/
theorem rootTy_kept (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) :
    d.R.rootTy d.st.frames d.store z.root = d.R.rootTy d.st.frames d.m.store z.root := by
  cases hr : z.root with
  | binding a n => rfl
  | constant c => rfl
  | state o =>
    obtain ⟨e', he', hx'⟩ := List.any_eq_true.mp row
    have hx : e'.path.param = x := beq_iff_eq.mp hx'
    obtain ⟨inA, outA⟩ := atomicSources_entry (atomicChecks d) he' (by rw [hx]; exact saved) (.inl hz) hr
    exact stateTy_kept d inA outA
  | frozen o => rfl
  | word o => rfl

/-- A write the row check places under a `writes` entry replaces no proper
ancestor of an entry target. -/
theorem covered_protected (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {e : RowEntry} (he : e ∈ d.b.row) (hcat : e.cat = .writes) {r p : Place}
    (hr : r ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    (cover : r.covers p = true) : RowKept.Protected p z := by
  obtain ⟨apart, _, wf⟩ := inputFacts d
  by_cases hp : e.path.param = x
  · rw [hp, saved] at hr
    obtain ⟨q, hq, rfl⟩ := heldRowPlaces_target hr
    have qp : q.covers p = true := ov_covers_trans (ov_covers_below q _) cover
    apply RowKept.protect
    intro _
    rw [target_length wf saved hz hq]
    exact (ov_covers_iff.mp qp).2.length_le
  · obtain ⟨e', he', hx'⟩ := List.any_eq_true.mp row
    have hx : e'.path.param = x := beq_iff_eq.mp hx'
    simp only [rowsApartHeld] at apart
    have h1 := List.all_eq_true.mp apart e he
    rw [hcat] at h1
    have h2 := (Bool.or_eq_true_iff.mp h1).resolve_left (by decide)
    have h3 := List.all_eq_true.mp h2 e' he'
    have h4 := (Bool.or_eq_true_iff.mp h3).resolve_left (by rw [hx, beq_iff_eq]; exact fun h => hp h.symm)
    have h5 := List.all_eq_true.mp h4 (entryName e.path.param, entryName e'.path.param) (by simp)
    have h6 : rowApartFrom r (d.m.store.root? (.binding d.f.act (entryName e'.path.param))) e'.path = true :=
      List.all_eq_true.mp h5 r hr
    rw [hx, saved] at h6
    exact rowApartFrom_protected h6 cover hz

/-- No write of the row replaces a proper ancestor of an entry target. -/
theorem protected_write (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true)
    (w : RowAccess d.toRowRun) (wr : w.access.writes = true) (nc : ∀ c, w.access.place.root ≠ .constant c) :
    RowKept.Protected w.access.place z := by
  by_cases same : w.access.place.root = z.root
  · have mem := (RowKept.covered_here w).2
    have wf := (inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    cases hr : z.root with
    | binding a n =>
      by_cases ha : a = d.f.act
      · subst ha
        exact absurd hr (ov_entry_outside wf.1 x saved z hz n)
      · obtain ⟨e, he, hcat, r, hrr, cover⟩ :=
          writesUnderRow C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.input d.store d.events d.ctl
            d.reached d.running d.point d.body d.state d.agrees d.result w.access mem wr
            ⟨a, n, same.trans hr, ha⟩
        exact covered_protected d row saved hz he hcat hrr cover
    | state o =>
      rcases stateWriteSource d.reached.1 d.running d.point d.body d.result mem wr (same.trans hr) with
        ⟨e, he, hcat, r, hrr, cover⟩ | ⟨c, st0, node, hat, sa, hsa, l, hl, y, hy⟩
      · exact covered_protected d row saved hz he hcat hrr cover
      · rw [RowEditEvents.node_at d.toRowRun] at hat
        simp only [Option.some.injEq, Prod.mk.injEq] at hat
        obtain ⟨rfl, rfl, rfl⟩ := hat
        obtain ⟨e', he', hx'⟩ := List.any_eq_true.mp row
        have hx : e'.path.param = x := beq_iff_eq.mp hx'
        exact (atomicSources_noLocal (atomicChecks d) he' (by rw [hx]; exact saved) hz hr hsa hl hy).elim
    | constant c => exact absurd (same.trans hr) (nc c)
    | frozen o => simp [typedAt, hr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
    | word o => simp [typedAt, hr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  · exact protect_apart same

/-- An entry target's typed position under the incoming root types holds in
the store the row leaves. -/
theorem typed_kept (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (RowKept.startTy d) ty z = true := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result (fun s _ => typedAt d.R.tc s (RowKept.startTy d) ty z = true) typed ?_
  intro row' s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, nc⟩
  · rw [← eq]; exact ih
  · exact edit.typed (protected_write d row saved hz typed
      (⟨row', s, acc, a, added, next, t, path, step, rest⟩ : RowAccess d.toRowRun) wr nc) ih

/-- An entry target typed on entry is typed after the row. -/
theorem transfer (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty z = true := by
  rw [typedAt_root (rootTy_kept d row saved hz)]
  exact typed_kept d row saved hz typed

/-- A reached entry is typed after the row. -/
theorem entry_after (d : RowContext C P Ty) {k : Nat} {x : String} {t : Ty}
    (param : d.b.params[k]? = some (x, t, .ref)) (row : d.b.inRow x = true) :
    bindingTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.f.act t (entryName x) = true := by
  obtain ⟨_, entries, _⟩ := inputFacts d
  have before := List.all_eq_true.mp entries k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp param).1)
  simp only [param, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at before
  have b0 := before.1
  have same := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1 x
  rw [entry_selTyped] at b0 ⊢
  rw [same]
  cases hm : d.m.store.root? (.binding d.f.act (entryName x)) with
  | none => simp [rootSel, hm, selTyped]
  | some v =>
    cases v with
    | owned o => simp [rootSel, hm, selTyped]
    | ref q =>
      simp only [rootSel, hm, selTyped] at b0 ⊢
      exact transfer d row hm (by simp [Held.targets]) b0
    | range b es =>
      simp only [rootSel, hm, selTyped] at b0 ⊢
      cases he : d.R.tc.elem t with
      | none => simp [he] at b0
      | some e =>
        simp only [he] at b0 ⊢
        exact List.all_eq_true.mpr fun q hq =>
          transfer d row hm (by simpa [Held.targets] using hq) (List.all_eq_true.mp b0 q hq)

/-- The entry part of `entriesTyped` after the row. -/
theorem entry_or (d : RowContext C P Ty) {k : Nat} {x : String} {t : Ty} (param : d.b.params[k]? = some (x, t, .ref)) :
    (!d.b.inRow x || bindingTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.f.act t (entryName x)) =
      true := by
  cases row : d.b.inRow x with
  | false => rfl
  | true => rw [Bool.not_true, Bool.false_or]; exact entry_after d param row

/-- An argument temporary is typed after the row. -/
theorem temp_after (d : RowContext C P Ty) (tails : RowTailSelections) {k : Nat} {x : String} {t : Ty}
    (param : d.b.params[k]? = some (x, t, .ref)) :
    bindingTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.f.act t (tempName "arg" k) = true := by
  cases tail : d.node.evs.any Ev.isTailCall with
  | true =>
    obtain ⟨e, he, isTail⟩ := List.any_eq_true.mp tail
    obtain ⟨fn, args, writes, dest, rfl⟩ : ∃ fn args writes dest, e = .call fn args writes dest true := by
      cases e with
      | call fn args writes dest tl =>
        cases tl with
        | true => exact ⟨fn, args, writes, dest, rfl⟩
        | false => simp [Ev.isTailCall] at isTail
      | _ => simp [Ev.isTailCall] at isTail
    obtain ⟨pre, post, split⟩ := List.append_of_mem he
    obtain ⟨s, prior, cut⟩ := (rowPrefixPositions C P Ty d).1 pre ⟨_, split.symm⟩
    obtain ⟨fit, typed⟩ := d.tailTypingInput tails split cut
    obtain ⟨v, sel, stored, held, sty⟩ := typed k x t param
    exact temp_typed param fit stored held sty
  | false =>
    have empty := (stepLeaves_parts d.stepChecks.2).noPreparedRefs
    rw [tail, Bool.false_or] at empty
    exact temp_unprepared empty

end Run
end EntriesTyped

/-- Part 4d (#1573): reached entry references and reference argument
temporaries select parts of their declared types after the row, given the
self-call's argument selections (#1572's `RowTailSelections`). The proof
reads the incoming frame only, never the row's output separation. -/
theorem rowEntriesTyped_of_tails (tails : RowTailSelections) : RowEntriesTyped := by
  intro C P Ty _ _ d
  apply List.all_eq_true.mpr
  intro k _
  cases param : d.b.params[k]? with
  | none => rfl
  | some entry =>
    obtain ⟨x, t, mode⟩ := entry
    cases mode with
    | own => rfl
    | ref =>
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · exact EntriesTyped.entry_or d param
      · exact EntriesTyped.temp_after d tails param

end Kernel
