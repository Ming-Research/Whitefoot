module

public import Whitefoot.Safety
public import Whitefoot.StateProof.Entry
public import Whitefoot.SourceSitesFormed
public import Whitefoot.RetainedHandles
public import Whitefoot.SourceHandles
public import Whitefoot.ConcurrencyProof.HandleBridges
public import Whitefoot.ConcurrencyProof.StarterPlaces
public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.OwnProofs.CallEntry
public import Whitefoot.OwnProofs.CreationTrail
public import Whitefoot.OwnProofs.StartAgrees
public import Whitefoot.OwnProofs.TypedHandles
public import Whitefoot.OwnProofs.StoreEdits
public import Whitefoot.OwnProofs.StartBegun
public import Whitefoot.TypeProof.Storage

/-! # The caller's creations and the types checked by SHARE-1 -/

@[expose] public section


namespace Kernel

variable {T P C : Type}

/-- The type numbers used in the sharing table need not be the names
of places in a member view. Only instances used at creations are needed. -/
structure HandleTypeAgreement (tc : TypeCells T) (table : TypeTable) (number : T → Nat)
    (valid : T → Prop) (decision : T) : Prop where
  parts : ∀ t u, valid t → TypeReaches tc t u → number u ∈ table.parts (number t)
  access : ∀ t u, valid t → TypeReaches tc t u → (tc.state u).isSome = true →
    (table.facts (number u)).sharedAccess = true
  word : ∀ h t, tc.object h = some (.word, t) → t = decision
  enum : tc.variants decision = [[], [], []]
  leaf : tc.elem decision = none
  plain : tc.handle decision = false

theorem actual_word_type {inv : Inventory} {lengths : Owned → Option (List Nat)} {h t : Ty}
    (word : (L3.actualCells inv lengths).object h = some (.word, t)) :
    t = Ty.prelude "DecisionState" [] := by
  change L3.objectType inv h = _ at word
  unfold L3.objectType at word
  split at word <;> cases word
  rfl

/-- The actual content type is among the instances checked for this creation. -/
def FrozenTypeCases (table : TypeTable) (number : T → Nat) (valid : T → Prop) (t : T) : Prop :=
  valid t ∧ ∃ loc instances, number t ∈ instances ∧ shareTypes table (.typeArg loc .frozen instances) = none

namespace HandleOrigin

variable {tc : TypeCells T} {table : TypeTable} {number : T → Nat} {valid : T → Prop} {decision t : T}

private theorem fold_passed {α : Type} (f : Option α → Nat → Option α)
    (sticky : ∀ x n, f (some x) n = some x) {xs : List Nat} {i : Nat} {a : Option α}
    (done : xs.foldl f a = none) (mem : i ∈ xs) : f none i = none := by
  have preserved (x : α) (ys : List Nat) : ys.foldl f (some x) = some x := by
    induction ys with
    | nil => rfl
    | cons n ns ih => rw [List.foldl_cons, sticky, ih]
  induction xs generalizing a with
  | nil => cases mem
  | cons n ns ih =>
    rw [List.foldl_cons] at done
    rcases List.mem_cons.mp mem with rfl | tail
    · cases a with
      | some x => rw [sticky, preserved] at done; contradiction
      | none =>
        cases h : f none i with
        | none => rfl
        | some x => rw [h, preserved] at done; contradiction
    · exact ih done tail

private theorem checked_parts {loc : String} {xs : List Nat} {i j : Nat}
    (checked : shareTypes table (.typeArg loc .frozen xs) = none)
    (mem : i ∈ xs) (part : j ∈ table.parts i) : (table.facts j).sharedAccess ≠ true := by
  unfold shareTypes at checked
  have h := fold_passed _ (fun _ _ => rfl) checked mem
  change shareTypes table (.typeArg loc .frozen [i]) = none at h
  simp only [shareTypes, List.foldl_cons, List.foldl_nil] at h
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i miss
    exact List.find?_eq_none.mp miss j part

theorem frozen (agree : HandleTypeAgreement tc table number valid decision)
    (checked : FrozenTypeCases table number valid t) {m : Machine P} {v : Owned}
    (paths : ∀ o p, v.at? p = some (.handle o) → RootChanges.KindIs m o .shared →
      ∃ u, typeAtPath tc t v p = some u ∧ (tc.state u).isSome = true) :
    m.holdsShared (.owned v) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨o, mem, kind⟩ := StarterPlaces.shared_iff.mp h
  obtain ⟨p, atp⟩ := HandlePlaces.owned_path v mem
  obtain ⟨u, ty, state⟩ := paths o p atp kind
  have under := SourceHandles.reaches p.length p t u v (Nat.le_refl _) ty
  obtain ⟨ok, loc, xs, member, passed⟩ := checked
  exact checked_parts passed member (agree.parts t u ok under) (agree.access t u ok under state)

theorem decision_empty (agree : HandleTypeAgreement tc table number valid decision)
    {v : Owned} (fit : fitsTy tc decision v = true) : v.handles = [] := by
  cases v with
  | handle => simp [fitsTy, fitsF, agree.plain] at fit
  | keyed => simp [fitsTy, fitsF] at fit
  | agg hp tag ps =>
    simp only [fitsTy, fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, agree.leaf, agree.enum,
      Bool.and_eq_true] at fit
    have last := fit.2.2
    split at last
    · rename_i fs h
      have empty : fs = [] := by simpa using List.mem_of_getElem? h
      subst fs
      cases ps <;> first | rfl | cases last
    · cases last
  | _ => rfl

end HandleOrigin

abbrev CreationList (T : Type) := List (ObjId × ObjKind × T)

/-- The ownership reading and creation list at the same entry. The lookup
uses the actual kind, also for a frozen object or decision cell. -/
structure EntryCreationTypes (start : EntryStart) (nodes : NodeMap P T) (objectTy : Nat → T)
    (initial : CreationList T) : Prop where
  read : ∀ i x, start.objects[i]? = some x → nodes.object i = some (objectTy i)
  listed : ∀ o k t, (o, k, t) ∈ initial ↔
    ∃ i x, start.objects[i]? = some x ∧ o = ([], i) ∧ k = x.kind ∧ t = objectTy i

/-- Choose the same ordered list for the walk, the history and the count. -/
theorem EntryCreationTypes.canonical {start : EntryStart} {nodes : NodeMap P T} {ot : Nat → T}
    (read : ∀ i x, start.objects[i]? = some x → nodes.object i = some (ot i)) :
    EntryCreationTypes start nodes ot (start.creations nodes.object) where
  read := read
  listed o k t := by
    rw [EntryStart.mem_creations]
    constructor
    · rintro ⟨i, x, eq, get, kind, ty⟩
      exact ⟨i, x, get, eq, kind, Option.some.inj (ty.symm.trans (read i x get))⟩
    · rintro ⟨i, x, get, rfl, rfl, rfl⟩
      exact ⟨i, x, rfl, get, rfl, read i x get⟩

/-- The type read at each handle occurrence supplied by the caller. -/
structure EntryHandleTypes (tc : TypeCells T) (start : EntryStart) (initial : CreationList T)
    (callerTy : String → T) (objectTy : Nat → T) (entry : Option (Body T)) : Prop where
  args : ∀ x v, (x, Held.owned v) ∈ start.args → ∃ b t, entry = some b ∧ (x, t, BindMode.own) ∈ b.params ∧
    ∀ o ∈ v.handles, ∃ u, (o, u) ∈ typedHandles tc t v ∧ (o, u) ∈ initial
  caller : ∀ x v, (x, v) ∈ start.caller → ∀ o ∈ v.handles, ∃ u,
    (o, u) ∈ typedHandles tc (callerTy x) v ∧ (o, u) ∈ initial
  objects : ∀ i x, start.objects[i]? = some x → ∀ o ∈ x.value.handles, ∃ u,
    (o, u) ∈ typedHandles tc (objectTy i) x.value ∧ (o, u) ∈ initial

/-- Transport the checked occurrences to the ordered list used by the
count. Equivalent membership does not give equality of the two lists. -/
theorem EntryHandleTypes.canonical {tc : TypeCells T} {start : EntryStart} {nodes : NodeMap P T}
    {ct : String → T} {ot : Nat → T} {H : CreationList T} {entry : Option (Body T)}
    (held : EntryHandleTypes tc start H ct ot entry) (types : EntryCreationTypes start nodes ot H) :
    EntryHandleTypes tc start (start.creations nodes.object) ct ot entry := by
  have move : ∀ o u, (o, u) ∈ H → (o, u) ∈ start.creations nodes.object := by
    rintro o ⟨k, t⟩ mem
    exact ((EntryCreationTypes.canonical types.read).listed o k t).mpr ((types.listed o k t).mp mem)
  constructor
  · intro x v arg
    obtain ⟨b, t, body, param, all⟩ := held.args x v arg
    refine ⟨b, t, body, param, fun o h => ?_⟩
    obtain ⟨u, typed, mem⟩ := all o h
    exact ⟨u, typed, move o u mem⟩
  · intro x v arg o h
    obtain ⟨u, typed, mem⟩ := held.caller x v arg o h
    exact ⟨u, typed, move o u mem⟩
  · intro i x get o h
    obtain ⟨u, typed, mem⟩ := held.objects i x get o h
    exact ⟨u, typed, move o u mem⟩

namespace HandleOrigin

variable {tc : TypeCells T} {table : TypeTable} {number : T → Nat} {valid : T → Prop} {decision : T}
  {start : EntryStart} {nodes : NodeMap P T} {initial : CreationList T} {objectTy : Nat → T}

variable {callerTy : String → T} {entry : Option (Body T)}

section Entry
variable [DecidableEq T] {constants : List (String × T × Owned)}

/-- A shared handle's state lookup and the other two kinds' object lookups
all give the indexed object's own kind and declared type. -/
theorem start_kind {i : Nat} {x : StartObject} {e : T} {u : ObjKind × T}
    (get : start.objects[i]? = some x) (obj : tc.object e = some u)
    (valid : startHandle tc start.objects objectTy e ([], i) = true) :
    u = (x.kind, objectTy i) := by
  obtain ⟨k, t⟩ := u
  cases kind : x.kind <;> cases k <;>
    simp [startHandle, get, kind, TypeCells.state, obj] at valid ⊢ <;> exact valid

/-- Recover the type at the caller's actual handle path. A protected
walk suffices even if a sibling changed. This gives the address type,
leaving the current handle lookup to the lifetime proof. -/
theorem caller_frozen_address
    (typed : StartTyped tc entry constants start callerTy objectTy)
    {x : String} {v : Owned} {path : Path} {i : Nat} {obj : StartObject}
    (mem : (x, v) ∈ start.caller) (atPath : v.at? path = some (.handle ([], i)))
    (get : start.objects[i]? = some obj) (kind : obj.kind = .frozen)
    {s : Store} {rt : Root → Option T}
    (decl : rt (.binding ([], 0) x) = some (callerTy x))
    (walk : RowKept.walk tc s ⟨.binding ([], 0) x, []⟩ (callerTy x) path =
      typeAtPath tc (callerTy x) v path) :
    ∃ e, RowEdit.addressTy tc s rt ⟨.binding ([], 0) x, path⟩ = some e ∧
      tc.object e = some (.frozen, objectTy i) := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (typed.caller x v mem).1).2
    path (HandleTypes.mem_paths path v atPath)
  cases ty : typeAtPath tc (callerTy x) v path with
  | none => simp [atPath, ty] at check
  | some e =>
    refine ⟨e, ?_, ?_⟩
    · simp only [RowEdit.addressTy, decl, Option.bind_some]
      exact CallFill.walk_route path (walk.trans ty)
    · simpa [atPath, ty, startHandle, get, kind] using check

/-- A retained caller handle supplies a typed path at entry. The same
derivation can be replayed with another stack typing when that very head
is still typed and its frozen parents have been preserved. -/
theorem kept_occurrence (typed : StartTyped tc entry constants start callerTy objectTy)
    {s : Store} {rt : Root → Option T} {written : List Place} {o : ObjId}
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    (kept : HandleKept start written o) :
    ∀ i z, o = ([], i) → start.objects[i]? = some z → z.kind = .frozen →
    ∃ q k, EntryAnchors.Source start written q k ∧ EntryAnchors.Live s q k ⟨.frozen o, []⟩ ∧
      RowEdit.handleHead tc s rt q = some (k, objectTy k.2) ∧
      ∀ t rt', Anchors.Along q s t →
        RowEdit.handleHead tc t rt' q = some (k, objectTy k.2) →
        RowEdit.FrozenOccurrence tc t rt' o (objectTy i) := by
  induction kept with
  | @caller x v path o mem atPath free =>
    rintro i z rfl get kind
    let q : Place := ⟨.binding ([], 0) x, path⟩
    have here : s.get? ⟨.binding ([], 0) x, []⟩ = some (.owned v) := roots _ _ (.caller mem)
    have read : s.get? q = some (.owned (.handle ([], i))) := by
      have h := ov_get_path here path
      rw [atPath] at h
      exact h
    obtain ⟨e, addr, obj⟩ := caller_frozen_address typed mem atPath get kind (decl x v mem)
      (RowKept.walk_owned here tc (callerTy x) path)
    have fit := startValue_fits (typed.caller x v mem).1
    obtain ⟨u, ty, handle⟩ := fit_path fit (by intro p h; cases h) atPath
    have address : RowEdit.addressTy tc s rt q = some u := by
      simp only [q, RowEdit.addressTy, decl x v mem, Option.bind_some]
      exact CallFill.walk_route path ((RowKept.walk_owned here tc (callerTy x) path).trans ty)
    obtain rfl := Option.some.inj (addr.symm.trans address)
    refine ⟨q, ([], i), ⟨⟨x, v, mem, rfl, atPath⟩, free⟩,
      ⟨read, [], ([], i), rfl, .last (Anchors.handle_in read)⟩, ?_, fun _ _ _ head => .head head⟩
    simp [RowEdit.handleHead, read, address, TypeCells.frozenType, obj, handle]
  | @frozen j parent o _ found frozen member ih =>
    rintro i z rfl get kind
    obtain ⟨q, k, src, live, head, replay⟩ := ih j parent rfl found frozen
    have root := roots _ _ (.object found)
    rw [frozen] at root
    have inner : HandleIn s ⟨.frozen ([], j), []⟩ ([], i) := ⟨parent.value, root, member⟩
    refine ⟨q, k, src, live.forward (.inr ⟨[], ([], i), rfl, .last inner⟩), head, ?_⟩
    intro t rt' same current
    obtain ⟨l, atPath⟩ := HandlePlaces.owned_path parent.value member
    have checked := (typed.objects j parent found).1
    obtain ⟨e, ty, handle⟩ := fit_path (startValue_fits checked) (by intro p h; cases h) atPath
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 l
      (HandleTypes.mem_paths l parent.value atPath)
    have obj : tc.object e = some (.frozen, objectTy i) := by
      simpa [atPath, ty, startHandle, get, kind] using test
    exact .nested (replay t rt' same current) (same _ _ root live.leads) atPath ty
      (by simp [TypeCells.frozenType, obj, handle])

omit [DecidableEq T] in
private theorem start_object_root (formed : start.Formed) {i : Nat} {obj : StartObject}
    (get : start.objects[i]? = some obj) :
    (startStore constants start).root? (obj.kind.root ([], i)) = some (.owned obj.value) := by
  have first : ({ roots := start.roots } : Store).root? (obj.kind.root ([], i)) = some (.owned obj.value) :=
    Store.root?_of_mem formed.nodup_roots (EntryStart.mem_of_holds (.object get))
  unfold Store.root? at first
  obtain ⟨v, found, eq⟩ := Option.map_eq_some_iff.mp first
  simp only [startStore, Store.root?, List.find?_append, found, Option.some_or, Option.map_some, eq]

/-- The entry uses one declaration list for all its references. Keep the
stack's check on ordinary roots, but check a frozen selection at the
declared object type and the value installed by the machine. -/
theorem entry_selection {b : Body T} {s : Store} {rt : Root → Option T}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (types : EntryCreationTypes start nodes objectTy initial)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    {x : String} {t : T} {h : Held} {z : Sel}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (sel : h.sel? = some z) (placed : argPlaced tc s rt b x t z = true) :
    argSelection tc s (HandleTypes.withFrozen rt initial) b x t z = true := by
  cases side : z.storage.root.isFrozen with
  | false =>
    have agree : HandleTypes.withFrozen rt initial z.storage.root = rt z.storage.root := by
      cases hr : z.storage.root <;> first | rfl | simp [hr, Root.isFrozen] at side
    unfold argSelection
    rw [RowEdit.selectionTyped_root agree, RowEdit.selectionPlaced_root agree]
    simpa only [argPlaced, side, Bool.false_or] using placed
  | true =>
    have part : z.storage ∈ h.targets.getD [] ∨ z.storage ∈ h.support.places := by
      cases h with
      | owned => cases sel
      | ref => cases sel; exact .inl List.mem_cons_self
      | range => cases sel; exact .inr List.mem_cons_self
    have admitted := formed.refs _ arg _ part
    obtain ⟨o, root⟩ : ∃ o, z.storage.root = .frozen o := by
      cases hr : z.storage.root <;> simp [hr, Root.isFrozen] at side
      exact ⟨_, rfl⟩
    rw [root] at admitted
    obtain ⟨i, obj, rfl, get, kind⟩ := admitted
    have once : ∀ o u v, (o, u) ∈ initial → (o, v) ∈ initial → u = v := by
      rintro o ⟨k,t⟩ ⟨l,u⟩ a b'
      obtain ⟨j, y, hy, rfl, rfl, rfl⟩ := (types.listed _ _ _).mp a
      obtain ⟨n, w, hw, eq, rfl, rfl⟩ := (types.listed _ _ _).mp b'
      obtain rfl := (Prod.mk.inj eq).2
      cases Option.some.inj (hy.symm.trans hw)
      rfl
    have agree : HandleTypes.withFrozen rt initial z.storage.root =
        startRootTy constants callerTy objectTy z.storage.root := by
      rw [root]
      exact (HandleTypes.withFrozen_iff rt ([], i) (objectTy i) once).mpr
        ((types.listed _ _ _).mpr ⟨i, obj, get, rfl, kind.symm, rfl⟩)
    have same := (roots _ _ (.object get)).trans (start_object_root (constants := constants) formed get).symm
    rw [kind] at same
    have anchor : (RowOperands.anchor z).root = .frozen ([], i) := by cases z <;> exact root
    have atRoot : s.root? (RowOperands.anchor z).root = (startStore constants start).root? (RowOperands.anchor z).root :=
      by rw [anchor]; exact same
    unfold argSelection
    rw [RowOperands.typed_congr atRoot, RowOperands.placed_congr atRoot,
      RowEdit.selectionTyped_root agree, RowEdit.selectionPlaced_root agree]
    exact typed.selection rfl param arg sel

/-- The root of an inherited selection and the head that keeps it are
different addresses. Replaying the initial derivation needs the original
head and the same frozen values, even for a range without elements. -/
theorem frozen_position {b : Body T} {s : Store} {rt : Root → Option T}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    {x : String} {t : T} {h : Held} {z : Sel} {o : ObjId}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (selected : h.sel? = some z) (root : z.storage.root = .frozen o) :
    ∃ q k, EntryAnchors.Source start (if b.inRow x then startWrites b start else []) q k ∧
      EntryAnchors.Live s q k z.storage ∧ RowEdit.handleHead tc s rt q = some (k, objectTy k.2) ∧
      ∀ u rt', Anchors.Along q s u →
        RowEdit.handleHead tc u rt' q = some (k, objectTy k.2) →
        EntriesTyped.SupportedPosition tc u rt' t z := by
  have part : z.storage ∈ h.targets.getD [] ∨ z.storage ∈ h.support.places := by
    cases h with
    | owned => cases selected
    | ref => cases selected; exact .inl List.mem_cons_self
    | range => cases selected; exact .inr List.mem_cons_self
  have admitted := formed.refs _ arg _ part
  rw [root] at admitted
  obtain ⟨i, obj, rfl, get, kind⟩ := admitted
  obtain ⟨q, k, src, live, head, replay⟩ := kept_occurrence typed roots decl
    (kept x t h param arg _ part _ root) i obj rfl get kind
  refine ⟨q, k, src, live.forward (.inl ?_), head, ?_⟩
  · simp [Place.covers, root]
  intro u rt' same current
  have occurrence := replay u rt' same current
  let initial := startStore constants start
  have placed : RowEdit.selectionPlaced tc initial (startRootTy constants callerTy objectTy) t z = true := by
    rcases Bool.or_eq_true_iff.mp (typed.selection rfl param arg selected) with direct | word
    · unfold RowEdit.selectionPlaced
      exact Bool.or_eq_true_iff.mpr (.inl direct)
    · exact (Bool.and_eq_true_iff.mp word).2
  have held := roots _ _ (.object get)
  have old := start_object_root (constants := constants) formed get
  rw [kind] at held old
  have unchanged := (same _ _ held live.leads).trans old.symm
  refine EntriesTyped.SupportedPosition.of_addresses ?_ placed
  intro p eq a address
  have atRoot := eq.trans root
  simp only [RowEdit.addressTy, atRoot, startRootTy, Option.bind_some] at address
  refine ⟨objectTy i, .inr ⟨_, atRoot, occurrence⟩, ?_⟩
  rw [atRoot]
  exact (RowOperands.route_congr (tc := tc) unchanged p.path
    ⟨.frozen ([], i), []⟩ (objectTy i) rfl).trans address

private theorem selection_position {b : Body T} {s : Store} {rt : Root → Option T}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    {x : String} {t : T} {h : Held} {z : Sel}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (sel : h.sel? = some z) : EntryAnchors.TypedSelection tc b start x s rt t z := by
  intro inside
  change z.storage.root.isFrozen = true at inside
  obtain ⟨o, root⟩ : ∃ o, z.storage.root = .frozen o := by
    cases eq : z.storage.root <;> simp [eq, Root.isFrozen] at inside
    exact ⟨_, rfl⟩
  obtain ⟨q, k, src, live, head, replay⟩ :=
    frozen_position formed typed kept roots decl param arg sel root
  exact ⟨q, k, objectTy k.2, src, live, head, replay⟩

/-- Use the declaration selected by this argument, including for an
empty range. The support of an unused formal is needed only at entry. -/
theorem entry_positions {b : Body T} {s : Store} {rt : Root → Option T}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x)) :
    ArgumentPositions tc s rt b start.args := by
  intro x t param h arg z sel inside
  obtain ⟨q, k, a, _, _, position⟩ :=
    selection_position formed typed kept roots decl param arg sel inside
  exact ⟨q, k, a, position⟩

/-- The reference parameter and its saved copy start with the same
physical type path. Only the original parameter supplies the caller
source, even when another argument has an equal selection. -/
theorem inherited_selection {b : Body T} {s : Store} {rt : Root → Option T}
    {support : String → Held → Prop}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    (args : EntryInputs tc s rt b start.act start.args support)
    {x : String} {t : T} (param : (x, t, BindMode.ref) ∈ b.params) :
    ∃ h z, (x, h) ∈ start.args ∧ (entryName x, h) ∈ start.args ∧ h.sel? = some z ∧
      z.wellFormed = true ∧ EntryAnchors.TypedSelection tc b start x s rt t z := by
  obtain ⟨h, arg, copy, _⟩ := entry_pair args.names args.copies param
  obtain ⟨z, sel, _⟩ := args.selections x t param h arg
  have shape : z.wellFormed = true := by
    have ref := (args.values.reference x t param h arg).1
    cases h with
    | owned => cases sel
    | ref => cases sel; rfl
    | range => cases sel; exact ref.1
  exact ⟨h, z, arg, copy, sel, shape, selection_position formed typed kept roots decl param arg sel⟩

theorem frozen_bindings {b : Body T} {s : Store} {rt : Root → Option T}
    {support : String → Held → Prop}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    (args : EntryInputs tc s rt b start.act start.args support)
    {x : String} {t : T} (param : (x, t, BindMode.ref) ∈ b.params) :
    EntriesTyped.FrozenBinding tc s rt start.act x t ∧
    EntriesTyped.FrozenBinding tc s rt start.act (entryName x) t := by
  obtain ⟨h, z, arg, copy, sel, shape, position⟩ :=
    inherited_selection formed typed kept roots decl args param
  exact ⟨position.binding (roots _ _ (.arg arg)) sel shape,
    position.binding (roots _ _ (.arg copy)) sel shape⟩

/-- Supply both classes of starting routes directly from the original
entry. All reference holders are initially valid, even for unused formals. -/
theorem frame_positions {b : Body T} {s : Store} {rt : Root → Option T}
    {support : String → Held → Prop}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    (args : EntryInputs tc s rt b start.act start.args support) :
    EntriesTyped.FramePositions tc s rt b start.act (entryState b) := by
  refine EntriesTyped.BindingsAt.entry (b := b) (check := EntriesTyped.BindingPosition tc s rt start.act)
    (by rw [← args.names]; exact formed.args) ?_
  intro x t param
  obtain ⟨h, z, arg, copy, sel, shape, _⟩ := inherited_selection formed typed kept roots decl args param
  have position := entry_positions formed typed kept roots decl x t param h arg z sel
  exact ⟨⟨h, z, roots _ _ (.arg arg), sel, shape, position⟩,
    ⟨h, z, roots _ _ (.arg copy), sel, shape, position⟩⟩

theorem frozen_frame {b : Body T} {s : Store} {rt : Root → Option T}
    {support : String → Held → Prop}
    (formed : start.Formed) (typed : StartTyped tc (some b) constants start callerTy objectTy)
    (kept : FrozenKept b start)
    (roots : ∀ r h, start.Holds r h → s.root? r = some h)
    (decl : ∀ x v, (x, v) ∈ start.caller → rt (.binding ([], 0) x) = some (callerTy x))
    (args : EntryInputs tc s rt b start.act start.args support) :
    EntriesTyped.FrameBindings tc s rt b start.act (entryState b) :=
  (frame_positions formed typed kept roots decl args).bindings

/-- Supply the entry frame and its typed positions from one argument
list. The caller keeps the original handle. Its address need not occur
in the selectors of the argument or its saved copy. -/
theorem external_entry [Code C P] {c : C} {b : Body T} {rt : Root → Option T}
    (typed : StartTyped tc (some b) constants (Code.entryStart c) callerTy objectTy)
    (kept : FrozenKept b (Code.entryStart c))
    (decl : ∀ x v, (x, v) ∈ (Code.entryStart c).caller → rt (.binding ([], 0) x) = some (callerTy x))
    (args : EntryInputs tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start c : Machine P).store.get? a) = true))
    (val : Valuation) :
    EntryAnchors.InitialFrame tc val (Machine.start c : Machine P).store
      (Machine.start c : Machine P).trace rt b (Code.entryStart c) ∧
    EntriesTyped.FrameBindings tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (entryState b) ∧
    ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      ∃ h z, (x, h) ∈ (Code.entryStart c).args ∧ (entryName x, h) ∈ (Code.entryStart c).args ∧
        h.sel? = some z ∧ argSelection tc (startStore constants (Code.entryStart c))
          (startRootTy constants callerTy objectTy) b x t z = true ∧
        EntryAnchors.Supports b (Code.entryStart c) (Machine.start c : Machine P).store x h ∧
        EntryAnchors.TypedSelection tc b (Code.entryStart c) x (Machine.start c : Machine P).store rt t z := by
  have roots := fun r h (held : (Code.entryStart c).Holds r h) =>
    Machine.start_root?_of_holds (c := c) (record := true) held
  have supported := (EntryInputs.external (c := c) args kept).1
  refine ⟨StartState.external_frame c args kept val,
    frozen_frame (Code.entryStart_formed c) typed kept roots decl supported, ?_⟩
  intro x t param
  obtain ⟨h, z, arg, copy, sel, _, position⟩ :=
    inherited_selection (Code.entryStart_formed c) typed kept roots decl supported param
  exact ⟨h, z, arg, copy, sel, typed.selection rfl param arg sel,
    supported.values.selectors x t param h arg, position⟩

/-- Check each occurrence, even if another path also names this object. -/
theorem start_occurrence (formed : start.Formed)
    (types : EntryCreationTypes start nodes objectTy initial) {t : T} {v : Owned}
    (value : startValue tc start.objects objectTy t v = true)
    (inside : ∀ o ∈ v.handles, o ∈ start.handles)
    {o : ObjId} {u : ObjKind × T} (mem : (o, u) ∈ typedHandles tc t v) :
    start.Created nodes.object o u := by
  obtain ⟨l, e, at_, ty, _, obj⟩ := HandleTypes.mem_typed.mp mem
  obtain ⟨i, rfl, lt⟩ := formed.known o (inside o (path_handles at_ List.mem_cons_self))
  let x := start.objects[i]
  have get : start.objects[i]? = some x := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp value).2 l (HandleTypes.mem_paths l v at_)
  simp only [at_, ty] at checked
  have eq := start_kind get obj checked
  subst u
  exact ⟨i, x, rfl, get, rfl, types.read i x get⟩

/-- The caller's declarations and the argument checks fill the ownership
entry for the same choice of types as the creation history. -/
theorem entry_objects [Code C P] {c : C} {prog : OwnProgram T}
    (typed : StartTyped tc prog[0]? constants (Code.entryStart (P := P) c) callerTy objectTy)
    (types : EntryCreationTypes (Code.entryStart c) nodes objectTy initial)
    (read : ∀ x v, (x, v) ∈ (Code.entryStart c).caller → nodes.caller x = some (callerTy x))
    (names : ∀ b, prog[0]? = some b → (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames) :
    EntryObjects c tc prog nodes where
  objects i x get := ⟨_, types.read i x get, startValue_fits (typed.objects i x get).1, (typed.objects i x get).2⟩
  heldByCaller x t v decl mem o u held := by
    obtain rfl := Option.some.inj (decl.symm.trans (read x v mem))
    exact start_occurrence (Code.entryStart_formed c) types (typed.caller x v mem).1
      (fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, v), mem, h⟩))) held
  heldByObjects i t x decl get o u held := by
    obtain rfl := Option.some.inj (decl.symm.trans (types.read i x get))
    exact start_occurrence (Code.entryStart_formed c) types (typed.objects i x get).1
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? get, h⟩))) held
  heldByArgs o u held := by
    obtain ⟨⟨t, x, h⟩, pair, mem⟩ := List.mem_flatMap.mp held
    cases h with
    | ref | range => cases mem
    | owned v =>
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp pair
      obtain ⟨param, arg⟩ := List.getElem?_zip_eq_some.mp at_
      cases found : prog[0]? with
      | none => simp [paramTys, found] at param
      | some b =>
        simp only [paramTys, found, Option.map_some, Option.getD_some, List.getElem?_map] at param
        obtain ⟨⟨y, ty, mode⟩, get, rfl⟩ := Option.map_eq_some_iff.mp param
        have name := congrArg (fun l : List String => l[i]?) (names b found)
        have lt := (List.getElem?_eq_some_iff.mp get).1
        simp only [Body.boundNames, List.getElem?_append_left (by simpa using lt : i < (b.params.map Prod.fst).length),
          List.getElem?_map, arg, get, Option.map_some] at name
        obtain rfl : x = y := Option.some.inj name
        have bound := List.mem_of_getElem? arg
        cases mode with
        | ref =>
          have sel := typed.refs b found _ _ (List.mem_of_getElem? get) _ bound
          cases sel
        | own =>
          obtain ⟨w, here, value⟩ := typed.args b found _ _ (List.mem_of_getElem? get)
          obtain rfl : v = w := Held.owned.inj (Option.some.inj ((EntryStart.lookup_of_mem (Code.entryStart_formed c).args bound).symm.trans
            (EntryStart.lookup_of_mem (Code.entryStart_formed c).args here)))
          exact start_occurrence (Code.entryStart_formed c) types value
            (fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, bound, h⟩)) mem

end Entry

theorem held_type (held : EntryHandleTypes tc start initial callerTy objectTy entry)
    {o : ObjId} (mem : o ∈ start.handles) :
    ∃ h k t, tc.object h = some (k, t) ∧ (o, k, t) ∈ initial := by
  suffices ∃ v t u, (o, u) ∈ typedHandles tc t v ∧ (o, u) ∈ initial by
    obtain ⟨v, t, ⟨k, u⟩, atTy, was⟩ := this
    obtain ⟨_, h, _, _, _, obj⟩ := HandleTypes.mem_typed.mp atTy
    exact ⟨h, k, u, obj, was⟩
  rcases List.mem_append.mp mem with args | rest
  · obtain ⟨⟨x, h⟩, hx, got⟩ := List.mem_flatMap.mp args
    cases h with
    | owned v =>
      obtain ⟨_, t, _, _, all⟩ := held.args x v hx
      exact ⟨v, t, all o got⟩
    | _ => cases got
  rcases List.mem_append.mp rest with caller | objects
  · obtain ⟨⟨x, v⟩, hx, got⟩ := List.mem_flatMap.mp caller
    exact ⟨v, callerTy x, held.caller x v hx o got⟩
  · obtain ⟨x, hx, got⟩ := List.mem_flatMap.mp objects
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨x.value, objectTy i, held.objects i x hi o got⟩

theorem entry_word (agree : HandleTypeAgreement tc table number valid decision)
    (formed : start.Formed) (held : EntryHandleTypes tc start initial callerTy objectTy entry)
    (types : EntryCreationTypes start nodes objectTy initial) {i : Nat} {x : StartObject}
    (get : start.objects[i]? = some x) (word : x.kind = .word) : objectTy i = decision := by
  obtain ⟨count, pos⟩ := formed.counted i x get
  rw [count] at pos
  obtain ⟨h, k, t, names, mem⟩ := held_type held (List.count_pos_iff.mp pos)
  obtain ⟨j, y, found, eq, rfl, rfl⟩ := (types.listed _ _ _).mp mem
  cases eq
  obtain rfl := Option.some.inj (get.symm.trans found)
  rw [word] at names
  exact agree.word _ _ names

variable [Code C P] [DecidableEq T] {c : C}

theorem entry_frozen (agree : HandleTypeAgreement tc table number valid decision)
    {v : Owned} {t : T} (checked : FrozenTypeCases table number valid t)
    (typed : startValue tc (Code.entryStart (P := P) c).objects objectTy t v = true) :
    (Machine.start c : Machine P).holdsShared (.owned v) = false := by
  apply frozen agree checked
  rintro o p atp ⟨ob, found, kind⟩
  obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_obj?_some found
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp typed).2 p (HandleTypes.mem_paths p v atp)
  cases path : typeAtPath tc t v p with
  | none => simp [atp, path] at test
  | some u =>
    have k : x.kind = .shared := kind
    have state : tc.state u = some (objectTy i) := by
      simpa [atp, path, startHandle, get, k] using test
    exact ⟨u, rfl, by rw [state]; rfl⟩

/-- The value restriction at invocation, independent of the types chosen
for the caller. It applies even to objects kept only by the caller. -/
def FrozenContents (s : EntryStart) : Prop :=
  ∀ (i : Nat) (x : StartObject), s.objects[i]? = some x → x.kind = .frozen →
    ∀ o ∈ x.value.handles, ∀ (j : Nat) (y : StartObject),
      o = ([], j) → s.objects[j]? = some y → y.kind ≠ .shared

theorem FrozenContents.excludes (safe : FrozenContents (Code.entryStart (P := P) c))
    {i : Nat} {x : StartObject} (get : (Code.entryStart c).objects[i]? = some x)
    (frozen : x.kind = .frozen) :
    (Machine.start c : Machine P).holdsShared (.owned x.value) = false := by
  apply List.any_eq_false.mpr
  intro o mem
  cases found : (Machine.start c : Machine P).obj? o with
  | none => simp
  | some ob =>
    obtain ⟨j, y, eq, atIndex, rfl⟩ := Machine.start_obj?_some found
    simpa using safe i x get frozen o mem j y eq atIndex

/-- One-word objects have no handles by their actual declaration and
positive count. Only frozen contents need the invocation restriction. -/
theorem initial_frozen (agree : HandleTypeAgreement tc table number valid decision)
    {ct : String → T} {ot : Nat → T} {H : CreationList T}
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc entry constants (Code.entryStart (P := P) c) ct ot)
    (types : EntryCreationTypes (Code.entryStart c) nodes ot H)
    (held : EntryHandleTypes tc (Code.entryStart c) H ct ot entry)
    (safe : FrozenContents (Code.entryStart c)) :
    FrozenHoldsNoShared (Machine.start c : Machine P) := by
  rintro r h lookup ⟨o, root⟩
  rcases Machine.start_root?_some lookup with source | ⟨_, _, _, eq, _⟩
  · rcases root with frozen | word
    · obtain ⟨i, x, _, get, kind, rfl⟩ := source.objectRoot (k := .frozen) (o := o) frozen
      exact safe.excludes get kind
    · obtain ⟨i, x, _, get, kind, rfl⟩ := source.objectRoot (k := .word) (o := o) word
      have fit := startValue_fits (typed.objects i x get).1
      rw [entry_word agree (Code.entryStart_formed c) held types get kind] at fit
      simp [Machine.holdsShared, Held.handleList, decision_empty agree fit]
  · rw [eq] at root
    rcases root with frozen | word <;> contradiction

theorem chosen_lists (law : LawfulCells tc) (agree : HandleTypeAgreement tc table number valid decision)
    {ct : String → T} {ot : Nat → T} {H : CreationList T}
    (formed : (Code.entryStart (P := P) c).Formed)
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc entry constants (Code.entryStart c) ct ot)
    (types : EntryCreationTypes (Code.entryStart c) nodes ot H)
    (held : EntryHandleTypes tc (Code.entryStart c) H ct ot entry)
    (checked : ∀ (i : Nat) (x : StartObject), (Code.entryStart c).objects[i]? = some x → x.kind = .frozen →
      (Machine.start c : Machine P).holdsShared (.owned x.value) = false)
    (i : Nat) (x : StartObject) (get : (Code.entryStart c).objects[i]? = some x) :
    match x.kind with
    | .shared => True
    | .frozen => (x.walk x.value).Perm x.value.handles ∧
        (Machine.start c : Machine P).holdsShared (.owned x.value) = false
    | .word => x.value.handles = [] ∧ ∀ w : Owned, w.handles = [] → x.walk w = [] := by
  obtain ⟨value, walk⟩ := typed.objects i x get
  have fit := startValue_fits value
  have walks := derivedWalksListHandles T tc (ot i)
  rw [walk]
  split
  · trivial
  · rename_i frozen
    exact ⟨walks.1 law _ fit, checked i x get frozen⟩
  · rename_i word
    rw [entry_word agree formed held types get word] at fit
    exact ⟨decision_empty agree fit, walks.2⟩

/-- The caller checks the creation for the same typing that gives the
derived walks. Nothing about those checks is added to StartFormed. -/
theorem start_lists (law : LawfulCells tc) (agree : HandleTypeAgreement tc table number valid decision)
    {meets : (Nat → T) → Prop}
    {constants : List (String × T × Owned)}
    (formed : StartFormed tc entry (Code.entryStart (P := P) c) meets constants)
    (source : ∃ ct ot H, StartTyped tc entry constants (Code.entryStart c) ct ot ∧ meets ot ∧
      EntryCreationTypes (Code.entryStart c) nodes ot H ∧
        EntryHandleTypes tc (Code.entryStart c) H ct ot entry ∧
        ∀ i x, (Code.entryStart c).objects[i]? = some x → x.kind = .frozen →
          FrozenTypeCases table number valid (ot i))
    (i : Nat) (x : StartObject) (get : (Code.entryStart c).objects[i]? = some x) :
    match x.kind with
    | .shared => True
    | .frozen => (x.walk x.value).Perm x.value.handles ∧
        (Machine.start c : Machine P).holdsShared (.owned x.value) = false
    | .word => x.value.handles = [] ∧ ∀ w : Owned, w.handles = [] → x.walk w = [] := by
  obtain ⟨_, _, _, typed, _, types, held, checked⟩ := source
  exact chosen_lists law agree formed.formed typed types held
    (fun j y found kind => entry_frozen agree (checked j y found kind) (typed.objects j y found).1) i x get

end HandleOrigin

private theorem argument_lookup {x : String} {v : Held} :
    ∀ {args : List (String × Held)}, (args.map Prod.fst).Nodup →
      (x, v) ∈ args → args.lookup x = some v
  | [], _, h => by cases h
  | (_, _) :: _, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simp [List.lookup]
    · rw [List.lookup_cons]
      split
      · rename_i same
        exact False.elim (nd.1 (List.mem_map.mpr ⟨(x, v), mem, beq_iff_eq.mp same⟩))
      · exact argument_lookup nd.2 mem

/-- The start checks the original names. The machine reads the saved
copies. Pair them at each row entry before comparing their write lists. -/
theorem entry_writes_eq_start [Code C P] {c : C} {prog : OwnProgram T} {b : Body T}
    (rows : rowsOnRefParams prog = true) (entry : prog[0]? = some b)
    (names : (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart c).args = true) :
    writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act =
      startWrites b (Code.entryStart c) := by
  rw [writeEntryPlaces, startWrites, List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun e mem => ?_)
  obtain ⟨_, param⟩ := rowParameter rows (List.mem_of_getElem? entry) mem
  obtain ⟨v, direct, copy, _⟩ := entry_pair names copies param
  have root : (Machine.start c : Machine P).store.root?
      (.binding (Code.entryStart c).act (entryName e.path.param)) = some v :=
    Machine.start_arg copy
  simp only [root, argument_lookup (Code.entryStart_formed c).args direct]

/-- A declared write observes a physical ancestor of the machine place.
The observation must be a written part, not just support for finding it. -/
def EntryWriteObserved (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) (q : Place) : Prop :=
  let params := (entryFrame σ sig a).roots
  let st := entryRoots σ sig
  ∃ name d, (name, d) ∈ st.known ∧
    ∃ e ty, params.find? (fun x => x.name == d.parameter) = some e ∧ σ.referent e.ty = some ty ∧
    ∃ row ∈ d.writes,
      let eval := frozenIndex st a.entry (params.map fun v => (entryVerName v.name, some v.held)) d
      ∃ y ∈ observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents a.entry e.held)
          (match e.held with | .range .. => true | _ => false),
        y.support = false ∧ ∃ p, physicalObservation e.held y = some p ∧ p.covers q = true

private theorem filtered {α β γ : Type} {f : α → γ → β} {g : α → Option γ} {l : List α} {y : α} {p : γ}
    (mem : y ∈ l) (some_ : g y = some p) : f y p ∈ l.filterMap fun x => (g x).map (f x) :=
  List.mem_filterMap.mpr ⟨y, mem, by rw [some_]; rfl⟩

/-- Use the actual parameter lookup at the arrival. Only the path from
the declared row to the observation depends on the particular selection. -/
theorem EntryWriteObserved.of_row {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    {x : String} {ty : σ.Ty} {pl q : Place} {h : Held} {row : RowRegion}
    (formed : sig.formed = true) (meets : EntryMeets σ sig a) (param : (x, ty, true) ∈ sig.params)
    (position : a.place x = some pl) (value : a.store.get? pl = some h)
    (write : (x, row) ∈ σ.rowWrites sig.fn)
    (path : ∀ t base, σ.referent ty = some t →
      captureTyped σ t (sig.ranges.lookup x) a.entry base h = true →
      let d := formalReads σ sig x
      let eval := frozenIndex (entryRoots σ sig) a.entry
        ((entryFrame σ sig a).roots.map fun v => (entryVerName v.name, some v.held)) d
      ∃ y ∈ observePath σ (fun n => eval (.name n)) (row.region eval) [] t (captureContents a.entry h)
          (match h with | .range .. => true | _ => false),
        y.support = false ∧ ∃ p, physicalObservation h y = some p ∧ p.covers q = true) :
    EntryWriteObserved σ sig a q := by
  obtain ⟨loc, v, atLoc, get, _, _, valid⟩ := meets.1 x ty true param
  rw [position] at atLoc
  cases atLoc
  rw [value] at get
  cases get
  obtain ⟨_, base, t, _, referent, capture⟩ := valid rfl
  have lookup := StateProof.entryFrame_lookup formed param position value
  refine ⟨referentName x, formalReads σ sig x, (StateProof.entry_formal formed param).1,
    { name := x, root := pl.root, held := h, ty }, t, lookup, referent, row, ?_, ?_⟩
  · exact List.mem_filterMap.mpr ⟨(x, row), write, by simp⟩
  · have seen := path t base referent capture
    cases h <;> exact seen

/-- Whole writes select the reference itself or every captured range
element. The indices are those of the capture, including repeated values. -/
theorem EntryWriteObserved.whole {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    {x : String} {ty : σ.Ty} {pl q : Place} {h : Held}
    (formed : sig.formed = true) (meets : EntryMeets σ sig a) (param : (x, ty, true) ∈ sig.params)
    (position : a.place x = some pl) (value : a.store.get? pl = some h)
    (write : (x, { path := [] }) ∈ σ.rowWrites sig.fn)
    (target : q ∈ h.targets.getD []) : EntryWriteObserved σ sig a q := by
  apply EntryWriteObserved.of_row formed meets param position value write
  intro t base _ capture d eval
  cases h with
  | owned => cases target
  | ref r ks =>
    have eq : q = r := List.mem_singleton.mp target
    subst r
    change ∃ y ∈ observePath σ (fun n => eval (.name n)) [] [] t (ownedAt a.entry q) false,
      y.support = false ∧ ∃ p, physicalObservation (.ref q ks) y = some p ∧ p.covers q = true
    cases el : σ.element t <;> cases data : ownedAt a.entry q <;>
      simp [observePath, physicalObservation, ov_covers_refl]
  | range b es ks =>
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp (show q ∈ es from target)
    cases el : σ.element t with
    | none => simp [captureTyped, el] at capture
    | some u =>
      have inside : i ∈ List.range (projectRange a.entry es).partCount := by
        rw [List.mem_range, StateProof.projectRange_count]
        exact (List.getElem?_eq_some_iff.mp get).1
      let data := projectRange a.entry es
      change ∃ y ∈ observePath σ (fun n => eval (.name n)) [] [] t (some data) true,
        y.support = false ∧ ∃ p, physicalObservation (.range b es ks) y = some p ∧ p.covers q = true
      have projected : observePath σ (fun n => eval (.name n)) [] [] t (some data) true =
          (List.range data.partCount).map fun i =>
            { path := [] ++ [i], value := data.at? [i],
              typed := (data.at? [i]).all fun w => typedHeld σ (.owned w) u } := by
        rw [observePath] <;> first | exact el | rfl
      rw [projected]
      refine ⟨_, List.mem_map.mpr ⟨i, inside, rfl⟩, rfl, q, ?_, ov_covers_refl q⟩
      simp [physicalObservation, get]

/-- Follow the row into the comparison result, retaining its write flag
and its place through both list traversals and the physical projection. -/
theorem EntryWriteObserved.compared {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    {q : Place} {parts : List ComparedPart} (seen : EntryWriteObserved σ sig a q)
    (result : comparisonParts σ sig a.entry (entryFrame σ sig a).roots = some parts) :
    ∃ p ∈ parts, p.writes = true ∧ p.place.covers q = true := by
  obtain ⟨name, d, known, e, ty, found, ref, row, written, y, observed, direct, p, physical, cover⟩ := seen
  unfold comparisonParts at result
  obtain ⟨groups, mapped, done⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨group, member, step⟩ := (mapM_some_each mapped).2 (name, d) known
  obtain ⟨v, lookup, step⟩ := Option.bind_eq_some_iff.mp step
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain ⟨t, referent, step⟩ := Option.bind_eq_some_iff.mp step
  obtain rfl := Option.some.inj (referent.symm.trans ref)
  obtain ⟨rows, rowMap, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨contracts, _, finish⟩ := Option.bind_eq_some_iff.mp step
  have listed : row ∈ d.rows := List.mem_append_right _ written
  obtain ⟨items, inside, locate⟩ := (mapM_some_each rowMap).2 row listed
  obtain ⟨_, _, located⟩ := Option.bind_eq_some_iff.mp locate
  have out : groups.flatten = parts := Option.some.inj done
  have inner : (rows ++ contracts).flatten = group := Option.some.inj finish
  have seen : ∃ z ∈ items, z.writes = true ∧ z.place.covers q = true := by
    rw [← Option.some.inj located]
    exact ⟨_, filtered observed physical, by simp [direct, written], cover⟩
  obtain ⟨z, among, writes, covers⟩ := seen
  rw [← out]
  refine ⟨z, List.mem_flatten.mpr ⟨group, member, ?_⟩, writes, covers⟩
  rw [← inner]
  exact List.mem_flatten.mpr ⟨items, List.mem_append_left _ inside, among⟩

/-- A physical write from any declared region excludes both readonly
roots, even when the static row stops above the selected place. -/
theorem EntryWriteObserved.excludes {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    {q : Place} (seen : EntryWriteObserved σ sig a q)
    (meets : EntryMeets σ sig a) (readonly : WritesNoFrozen σ sig a) :
    (∀ x, q.root ≠ .constant x) ∧ ∀ o, q.root ≠ .frozen o := by
  cases result : comparisonParts σ sig a.entry (entryFrame σ sig a).roots with
  | none =>
    have apart := meets.2.1
    simp [comparedApart, result] at apart
  | some parts =>
    obtain ⟨p, listed, flag, cover⟩ := seen.compared result
    rw [(ov_covers_iff.mp cover).1]
    exact readonly parts result p listed flag

/-- Recover the exact static selection when a readonly root occurs in
the entry list. It must come from a partial declaration, with no
physical write observed anywhere on that root at entry. This gives no
permission to write after a change of tag or window length. -/
theorem entry_readonly_source [Code C P] {c : C} {prog : OwnProgram T} {b : Body T}
    {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    (rows : rowsOnRefParams prog = true) (entry : prog[0]? = some b)
    (names : (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart c).args = true)
    (meets : EntryMeets σ sig a) (readonly : WritesNoFrozen σ sig a)
    (formed : sig.formed = true) (now : a.store = (Machine.start c : Machine P).store)
    (bindings : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      a.place x = some (Place.binding (Code.entryStart c).act x) ∧ ∃ u, (x, u, true) ∈ sig.params)
    {q : Place} (written : q ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act)
    (immutable : (∃ x, q.root = .constant x) ∨ ∃ o, q.root = .frozen o) :
    (∀ r : Place, q.root = r.root → ¬ EntryWriteObserved σ sig a r) ∧
    ∃ e ∈ b.row, (e.cat == .writes) = true ∧
      (e.path.param, { path := [] }) ∉ σ.rowWrites sig.fn ∧
      ∃ h, (e.path.param, h) ∈ (Code.entryStart c).args ∧ q ∈ heldRowPlaces e.path (some h) := by
  have absent : ∀ r : Place, q.root = r.root → ¬ EntryWriteObserved σ sig a r := by
    intro r same seen
    obtain ⟨constant, frozen⟩ := seen.excludes meets readonly
    rw [same] at immutable
    rcases immutable with ⟨x, eq⟩ | ⟨o, eq⟩
    · exact constant x eq
    · exact frozen o eq
  refine ⟨absent, ?_⟩
  rw [entry_writes_eq_start (c := c) rows entry names copies] at written
  unfold startWrites at written
  obtain ⟨e, mem, selected⟩ := List.mem_flatMap.mp written
  split at selected
  · rename_i writes
    obtain ⟨t, param⟩ := rowParameter rows (List.mem_of_getElem? entry) mem
    obtain ⟨h, direct, _, _⟩ := entry_pair names copies param
    rw [argument_lookup (Code.entryStart_formed c).args direct] at selected
    refine ⟨e, mem, writes, ?_, h, direct, selected⟩
    intro whole
    obtain ⟨place, u, declared⟩ := bindings _ t param
    have value : a.store.get? (Place.binding (Code.entryStart c).act e.path.param) = some h := by
      rw [now]
      exact Machine.start_arg direct
    obtain ⟨r, target, eq⟩ := heldRowPlaces_target selected
    exact absent r ((congrArg Place.root eq).trans rfl) (EntryWriteObserved.whole formed meets declared place value whole target)
  · cases selected

/-- Transfer the entry comparison to actual machine writes. The reader
must match each written row place to a declared observation. An empty
range has no such place, so this gives no conclusion about its base. -/
theorem entry_writes_readonly [Code C P] {c : C} {prog : OwnProgram T} {b : Body T}
    {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}
    (rows : rowsOnRefParams prog = true) (entry : prog[0]? = some b)
    (names : (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart c).args = true)
    (meets : EntryMeets σ sig a) (readonly : WritesNoFrozen σ sig a)
    (observed : ∀ q ∈ startWrites b (Code.entryStart c), EntryWriteObserved σ sig a q)
    {q : Place} (written : q ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act) :
    (∀ x, q.root ≠ .constant x) ∧ ∀ o, q.root ≠ .frozen o := by
  rw [entry_writes_eq_start (c := c) rows entry names copies] at written
  cases result : comparisonParts σ sig a.entry (entryFrame σ sig a).roots with
  | none =>
    have apart := meets.2.1
    simp [comparedApart, result] at apart
  | some parts =>
    obtain ⟨p, mem, writes, cover⟩ := (observed q written).compared result
    rw [(ov_covers_iff.mp cover).1]
    exact readonly parts result p mem writes

/-- Keep the same caller handle and address type through edits below
the entry writes. The source's clearance is available for a used
parameter, independently of whether the selected range is empty. -/
theorem HandleOrigin.caller_chain [DecidableEq T] {tc : TypeCells T} {rt : Root → Option T}
    {s t : Store} {limits : StoreEdits.Limits} {b : Body T} {start : EntryStart}
    {q : Place} {k : ObjId} {e : T}
    (chain : StoreEdits.Chain limits tc rt s t) (kept : limits.kept q)
    (under : ∀ p ∈ limits.under, ∃ w ∈ startWrites b start, w.covers p = true)
    (free : ∀ w ∈ startWrites b start, w.covers q = false)
    (live : s.get? q = some (.owned (.handle k))) (address : RowEdit.addressTy tc s rt q = some e) :
    t.get? q = some (.owned (.handle k)) ∧ RowEdit.addressTy tc t rt q = some e := by
  refine ⟨chain.leaf kept ?_ live ?_, (chain.address kept).trans address⟩
  · intro p mem
    obtain ⟨w, listed, cover⟩ := under p mem
    exact Bool.eq_false_iff.mpr fun hit => by
      have no := free w listed
      rw [ov_covers_trans cover hit] at no
      cases no
  · intro a head
    cases head
    rfl

namespace HandleOrigin

private theorem spared_edits {s t : Store} {q : Place} {k : ObjId} {chosen : Place → Prop}
    {tc : TypeCells T} {rt : Root → Option T} {e : T}
    (edits : FrameStep.Edits (WritesUnder.Under chosen) q.root s t)
    (free : ∀ w, chosen w → w.covers q = false)
    (live : s.get? q = some (.owned (.handle k))) (address : RowEdit.addressTy tc s rt q = some e) :
    t.get? q = some (.owned (.handle k)) ∧ RowEdit.addressTy tc t rt q = some e := by
  induction edits with
  | refl => exact ⟨live, address⟩
  | same _ eq ih =>
    exact ⟨(FrameStep.get?_of_root (q := q) eq).trans ih.1,
      (RowOperands.addressTy_congr (q := q) (tc := tc) (rt := rt) eq rfl).trans ih.2⟩
  | @put a b p value _ under _ put ih =>
    obtain ⟨w, chosen, cover⟩ := under
    have off : p.covers q ≠ true := by
      intro hit
      have no := free w chosen
      rw [ov_covers_trans cover hit] at no
      cases no
    have edit : RowKept.Edit a b p := .inr ⟨value, put⟩
    have head := edit.head off
    rw [ih.1] at head
    have stable : ∀ z, RowKept.SameHead (some (.owned (.handle k))) z →
        z = some (.owned (.handle k)) := by
      intro z same
      cases same
      rfl
    exact ⟨stable _ head, (RowEdit.addressTy_put (q := q) (tc := tc) (rt := rt)
      put (fun hit => (off hit).elim)).trans ih.2⟩

/-- At each live machine along an entry call, writes in the caller
binding are under the entry's saved writes. Transport the particular
source path, including its address type, even across calls above it. -/
theorem caller_prefix [Code C P] [DecidableEq T] {R : SeqRun C P T} {n : Machine P}
    {b : Body T} {x : String} {v : Owned} {q : Place} {k : ObjId} {e : T} {rt : Root → Option T}
    (body : R.prog[0]? = some b) (reach : R.Reached n) (running : n.ended = none)
    (path : R.PassesAbove [] 0 (Machine.start R.code) n)
    (caller : (x, v) ∈ (Code.entryStart (P := P) R.code).caller)
    (root : q.root = .binding ([], 0) x)
    (free : ∀ w ∈ startWrites b (Code.entryStart R.code), w.covers q = false)
    (atPath : v.at? q.path = some (.handle k))
    (address : RowEdit.addressTy R.tc (Machine.start R.code : Machine P).store rt q = some e) :
    n.store.get? q = some (.owned (.handle k)) ∧ RowEdit.addressTy R.tc n.store rt q = some e := by
  have initial : R.Reached (Machine.start R.code) := reach.earlier reach.2.2.1.start reach.2.2.1.2
  have args := (StartState.realized initial.1).args b body
  have writes := entry_writes_eq_start (c := R.code) (CallWrites.reached_rows initial) body args.names args.copies
  have name : x ∈ (Code.entryStart (P := P) R.code).caller.map Prod.fst := List.mem_map_of_mem caller
  have old : (CallWrites.starting initial.2.2.1 b).Old q.root := by
    rw [root]
    change R.order.home [] = R.order.home (Code.entryStart (P := P) R.code).act.1 ∧
      R.order.rank ([], 0) < R.order.rank (Code.entryStart (P := P) R.code).act
    rw [EntryStart.act_of_caller name]
    exact ⟨rfl, initial.2.2.1.lawful.rises [] Nat.zero_lt_one (.inr initial.2.2.1.root)⟩
  have standing : CallWrites.Standing q.root (Machine.start R.code : Machine P).store := by
    intro act y eq
    rw [root] at eq
    cases eq
    exact EntryStart.caller_mem_acts name
  obtain ⟨_, edits, _⟩ := (CallWrites.start_begun initial body).under.moves initial.2.2.1
    path reach (fun _ => running) old standing
  have live : (Machine.start R.code : Machine P).store.get? q = some (.owned (.handle k)) := by
    have held : (Machine.start R.code : Machine P).store.root? q.root = some (.owned v) := by
      rw [root]
      exact Machine.start_root?_of_holds (.caller caller)
    cases loc : q.path with
    | nil =>
      rw [loc] at atPath
      change some v = some (.handle k) at atPath
      rw [Option.some.inj atPath] at held
      simpa only [Store.get?, loc] using held
    | cons i rest =>
      rw [loc] at atPath
      simp only [Store.get?, loc, held, atPath, Option.map_some]
  refine spared_edits edits ?_ live address
  intro w chosen
  apply free w
  rw [← writes]
  exact chosen

end HandleOrigin

/-- Match the binding name before using its value. Different parameters
may receive equal references and have different uses in the row. -/
private theorem reference_parameter {start : EntryStart} {b : Body T}
    (formed : start.Formed) (names : start.args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b start.args = true)
    (owned : ∀ x t, (x, t, BindMode.own) ∈ b.params → ∃ v, (x, Held.owned v) ∈ start.args)
    {x : String} {h : Held} (arg : (x, h) ∈ start.args) (ref : h.targets.isSome = true) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ start.args := by
  have bound : x ∈ b.boundNames := by
    rw [← names]
    exact List.mem_map_of_mem arg
  have unique := EntryStart.lookup_of_mem formed.args arg
  rcases bound_name_cases bound with ⟨t, own⟩ | ⟨y, t, param, which⟩
  · obtain ⟨v, mem⟩ := owned x t own
    have eq := Option.some.inj (unique.symm.trans (EntryStart.lookup_of_mem formed.args mem))
    subst h
    cases ref
  · obtain ⟨v, direct, copy, _⟩ := entry_pair names copies param
    have same : (x, v) ∈ start.args := which.elim (fun e => e.symm ▸ direct) (fun e => e.symm ▸ copy)
    have eq := Option.some.inj (unique.symm.trans (EntryStart.lookup_of_mem formed.args same))
    subst v
    exact ⟨y, t, param, which, direct⟩

/-- The entry-frame supplier for an externally backed argument. The
lookup is at the saved name in the actual machine, including empty ranges. -/
theorem EntryRealized.saved_parameter [Code C P] [DecidableEq T] {c : C} {tc : TypeCells T}
    {prog : OwnProgram T} {nodes : NodeMap P T} {b : Body T}
    (real : EntryRealized c tc prog nodes) (entry : prog[0]? = some b)
    {x : String} {h : Held}
    (get : (Machine.start c : Machine P).store.root?
      (.binding (Code.entryStart c).act (entryName x)) = some h)
    (ref : h.targets.isSome = true) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (entryName x = y ∨ entryName x = entryName y) ∧
      (y, h) ∈ (Code.entryStart c).args := by
  have args := real.args b entry
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp ref
  have arg := (StartState.reference get targets).2.1
  refine reference_parameter (Code.entryStart_formed c) args.names args.copies ?_ arg ref
  intro name ty own
  obtain ⟨v, mem, _⟩ := args.values.owned name ty own
  exact ⟨v, mem⟩

/-- Recover the actual parameter even when the binding is its entry copy.
The caller protects the handle against the row's writes exactly when that
row uses the parameter. An empty range still has its base in the support. -/
theorem StartFormed.frozen_source {tc : TypeCells T} [DecidableEq T] {b : Body T}
    {start : EntryStart} {meets : (Nat → T) → Prop}
    {constants : List (String × T × Owned)} (formed : StartFormed tc (some b) start meets constants)
    (names : start.args.map Prod.fst = b.boundNames) (copies : entriesPaired b start.args = true)
    {x : String} {h : Held} (arg : (x, h) ∈ start.args) (ref : h.targets.isSome = true)
    {p : Place} (part : p ∈ h.targets.getD [] ∨ p ∈ h.support.places) {o : ObjId}
    (root : p.root = .frozen o) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ start.args ∧
      HandleKept start (if b.inRow y then startWrites b start else []) o := by
  obtain ⟨_, _, typed, _⟩ := formed.typed
  have owned : ∀ x t, (x, t, BindMode.own) ∈ b.params → ∃ v, (x, Held.owned v) ∈ start.args := by
    intro name ty own
    obtain ⟨v, mem, _⟩ := typed.args b rfl name ty own
    exact ⟨v, mem⟩
  obtain ⟨y, t, param, which, direct⟩ := reference_parameter formed.formed names copies owned arg ref
  exact ⟨y, t, param, which, direct, formed.kept b rfl y t h param direct p part o root⟩

/-- The entry selection uses the declared object and constant types.
Keep the key address checks with it. Existence of the key descriptor
in the running store is a separate obligation. -/
theorem StartTyped.declared_selection {tc : TypeCells T} [DecidableEq T] {b : Body T}
    {start : EntryStart} {ct : String → T} {ot : Nat → T} {constants : List (String × T × Owned)}
    (typed : StartTyped tc (some b) constants start ct ot)
    {x : String} {t : T} {h : Held}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args) :
    (∃ z, h.sel? = some z ∧
      argSelection tc (startStore constants start) (startRootTy constants ct ot) b x t z = true) ∧
    ∀ q ∈ h.selectors,
      (RowEdit.addressTy tc (startStore constants start) (startRootTy constants ct ot) q).any tc.keySet = true := by
  have check := typed.refs b rfl x t param h arg
  unfold startSelects at check
  obtain ⟨selection, keys⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨(Option.any_eq_true _ _).mp selection, List.all_eq_true.mp keys⟩

/-- Entry placement checks the storage even when there is no selected slot. -/
theorem StartTyped.declared_range {tc : TypeCells T} [DecidableEq T] {b : Body T}
    {start : EntryStart} {ct : String → T} {ot : Nat → T}
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc (some b) constants start ct ot)
    {x : String} {t : T} {base : RunBase} {es ks : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, Held.range base es ks) ∈ start.args) :
    RowEdit.selectionTyped tc (startStore constants start) (startRootTy constants ct ot) t (.elems base es) = true := by
  obtain ⟨z, found, selected⟩ := (typed.declared_selection param arg).1
  change some (Sel.elems base es) = some z at found
  obtain rfl := Option.some.inj found
  simp only [argSelection, RowEdit.selectionPlaced, Bool.or_false] at selected
  rcases Bool.or_eq_true_iff.mp selected with direct | readonly
  · exact direct
  · exact (Bool.and_eq_true_iff.mp readonly).2

/-- A constant range needs a declaration paired with an installed value.
The entry comparison alone need not observe any of its elements. -/
theorem StartTyped.constant_range {tc : TypeCells T} [DecidableEq T] {b : Body T}
    {start : EntryStart} {ct : String → T} {ot : Nat → T}
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc (some b) constants start ct ot)
    {x name : String} {t : T} {base : RunBase} {es ks : List Place}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, Held.range base es ks) ∈ start.args)
    (root : base.root = .constant name) :
    ∃ u v, (name, u, v) ∈ constants ∧ startRootTy constants ct ot base.root = some u := by
  cases found : constants.find? (·.1 == name) with
  | none =>
    have selected := typed.declared_range param arg
    simp [RowEdit.selectionTyped, RowEdit.storageAt, RowEdit.addressTy, root, startRootTy, found] at selected
  | some item =>
    have eq : item.1 = name := by
      have test := List.find?_some found
      simpa using test
    refine ⟨item.2.1, item.2.2, ?_, ?_⟩
    · rw [← eq]
      exact List.mem_of_find?_eq_some found
    · simp [root, startRootTy, found]

/-- A range keeps its base even when it selects no elements. The reference
check uses the declared object typing, and the retention check uses the
original parameter's row membership, independently of the element list. -/
theorem StartTyped.frozen_range {tc : TypeCells T} [DecidableEq T] {b : Body T}
    {start : EntryStart} {ct : String → T} {ot : Nat → T}
    {constants : List (String × T × Owned)}
    (typed : StartTyped tc (some b) constants start ct ot) (kept : FrozenKept b start)
    {x : String} {t : T} {base : RunBase} {es ks : List Place} {o : ObjId}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, Held.range base es ks) ∈ start.args)
    (root : base.root = .frozen o) :
    RowEdit.selectionTyped tc (startStore constants start) (startRootTy constants ct ot) t (.elems base es) = true ∧
    HandleKept start (if b.inRow x then startWrites b start else []) o := by
  exact ⟨typed.declared_range param arg, kept x t _ param arg base.toPlace (.inr List.mem_cons_self) o root⟩

/-- A frozen place of an entry argument has both a registered creation
and a source at the original parameter. Use the object projection so this
also applies before building the entry stack invariant. -/
theorem EntryObjects.frozen_argument [Code C P] [DecidableEq T] {c : C} {tc : TypeCells T}
    {prog : OwnProgram T} {nodes : NodeMap P T} {b : Body T} {meets : (Nat → T) → Prop}
    (objects : EntryObjects c tc prog nodes) (entry : prog[0]? = some b)
    {constants : List (String × T × Owned)} (formed : StartFormed tc prog[0]? (Code.entryStart c) meets constants)
    (names : (Code.entryStart c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart c).args = true)
    {x : String} {h : Held} (arg : (x, h) ∈ (Code.entryStart c).args) (ref : h.targets.isSome = true)
    {p : Place} (part : p ∈ h.targets.getD [] ∨ p ∈ h.support.places) {o : ObjId}
    (root : p.root = .frozen o) :
    (∃ obj, (Machine.start c : Machine P).obj? o = some obj ∧ obj.kind = .frozen) ∧
    (∃ u, (o, ObjKind.frozen, u) ∈ (Code.entryStart c).creations nodes.object) ∧
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧
      (y, h) ∈ (Code.entryStart c).args ∧
      HandleKept (Code.entryStart c) (if b.inRow y then startWrites b (Code.entryStart c) else []) o := by
  rw [entry] at formed
  have source := formed.frozen_source names copies arg ref part root
  have admits := formed.formed.refs _ arg p part
  rw [root] at admits
  obtain ⟨i, a, rfl, get, kind⟩ := admits
  obtain ⟨u, decl, _⟩ := objects.objects i a get
  exact ⟨⟨_, Machine.start_obj?_of_get get, kind⟩,
    ⟨u, EntryStart.mem_creations.mpr ⟨i, a, rfl, get, kind.symm, decl⟩⟩, source⟩

end Kernel
