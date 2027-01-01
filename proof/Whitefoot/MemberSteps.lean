module

public import Whitefoot.MemberView
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.RowsAlong

/-!
# What a machine's other steps are in the source's reading of it

`Machine.asSource` changes the names of a store's roots and of a trace's
events. This file proves that the parts of a machine's step that no row makes
do not depend on those names: whether a place covers another or overlaps it, a
release a strand owes (`release_asSource`), and whether a reference is valid
(`refValid_asSource`). From a member's own binding of a reference on, the
event reading must agree with the store exchange on those events. This
condition need not hold across nested copies. Completion of an
atomic statement ends references by the strand that holds them [SHARE-2].
The reading gives the member's to the strand that reached the site, so we
exclude completions by those two strands alone. No statement of a member of
a derived site is atomic (`member_atomless`, `SourceSitesFormed.lean`).

`viewNames_member` says when the exchanges of several running members, each of
another reaching activation, are one member's after the others', which is the
form `MemberAt.sourceRow_run` takes.
-/

@[expose] public section


namespace Kernel

variable {g : Root → Root}

/-! ## Places -/

theorem beq_names (inj : ∀ a b, g a = g b → a = b) (a b : Root) : (g a == g b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨inj a b, congrArg g⟩

theorem Place.covers_renamed (inj : ∀ a b, g a = g b → a = b) (p q : Place) :
    (p.renamed g).covers (q.renamed g) = p.covers q := by
  simp only [Place.covers, Place.renamed, beq_names inj]

theorem Place.overlaps_renamed (inj : ∀ a b, g a = g b → a = b) (p q : Place) :
    (p.renamed g).overlaps (q.renamed g) = p.overlaps q := by
  simp only [Place.overlaps, Place.covers_renamed inj]

/-! ## Stores -/

namespace Store

theorem root?_renamed (inj : ∀ a b, g a = g b → a = b) (s : Store) (r : Root) :
    (s.renamed g).root? (g r) = (s.root? r).map (Held.renamed g) := by
  obtain ⟨roots, acts⟩ := s
  simp only [Store.root?, Store.renamed]
  induction roots with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, beq_names inj]
    cases x.1 == r with
    | true => rfl
    | false => exact ih

theorem get?_renamed (inj : ∀ a b, g a = g b → a = b) (s : Store) (p : Place) :
    (s.renamed g).get? (p.renamed g) = (s.get? p).map (Held.renamed g) := by
  obtain ⟨r, path⟩ := p
  have e := s.root?_renamed inj r
  cases path with
  | nil => simpa only [Store.get?, Place.renamed] using e
  | cons i is =>
    simp only [Store.get?, Place.renamed, e]
    cases s.root? r with
    | none => rfl
    | some v =>
      cases v with
      | owned v =>
        simp only [Option.map_some, Held.renamed]
        cases v.at? (i :: is) <;> rfl
      | ref _ _ => rfl
      | range _ _ _ => rfl

theorem setRoot_renamed (inj : ∀ a b, g a = g b → a = b) (s : Store) (r : Root) (w : Option Held) :
    (s.renamed g).setRoot (g r) (w.map (Held.renamed g)) = (s.setRoot r w).renamed g := by
  have rest : ∀ xs : List (Root × Held),
      (xs.map fun x => (g x.1, x.2.renamed g)).filter (·.1 != g r) =
        (xs.filter (·.1 != r)).map fun x => (g x.1, x.2.renamed g) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons, bne, beq_names inj]
      cases x.1 == r with
      | true => exact ih
      | false => exact congrArg ((g x.1, x.2.renamed g) :: ·) ih
  cases w with
  | none => simp only [Store.setRoot, Store.renamed, Option.map_none, rest]
  | some h => simp only [Store.setRoot, Store.renamed, Option.map_some, rest, List.map_cons]

theorem put_renamed (inj : ∀ a b, g a = g b → a = b) (s : Store) (p : Place) (w : Option Held) :
    (s.renamed g).put (p.renamed g) (w.map (Held.renamed g)) = (s.put p w).map (Store.renamed g) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact congrArg some (s.setRoot_renamed inj r w)
  | cons i is =>
    have back : ∀ v, (s.renamed g).setRoot (g r) (some (.owned v)) = (s.setRoot r (some (.owned v))).renamed g :=
      fun v => s.setRoot_renamed inj r (some (.owned v))
    simp only [Store.put, Place.renamed, s.root?_renamed inj r]
    cases s.root? r with
    | none => cases w <;> rfl
    | some old =>
      cases old with
      | ref _ _ => cases w <;> rfl
      | range _ _ _ => cases w <;> rfl
      | owned v =>
        cases w with
        | none =>
          simp only [Option.map_some, Option.map_none, Held.renamed]
          cases v.setAt (i :: is) none with
          | none => rfl
          | some v' => exact congrArg some (back v')
        | some x =>
          cases x with
          | ref _ _ => rfl
          | range _ _ _ => rfl
          | owned x =>
            simp only [Option.map_some, Held.renamed]
            cases v.setAt (i :: is) (some x) with
            | none => rfl
            | some v' => exact congrArg some (back v')

/-- A store is its reading under other names, where a binding exists under
the one name as under the other. -/
theorem named (inj : ∀ a b, g a = g b → a = b) {ok : Held → Prop} {s : Store}
    (live : ∀ r, s.rootExists (g r) = s.rootExists r) (held : ∀ r h, s.root? r = some h → ok h) :
    NamedAs g ok s (s.renamed g) where
  root r := s.root?_renamed inj r
  live r := by
    rw [← live r]
    cases g r <;> rfl
  held := held

end Store

/-- The exchange of an activation's bindings with others' keeps which bindings
exist, where those activations exist together. -/
theorem swapOwner_live {s : Store} {act : ActId} {owner : String → ActId} (here : s.acts.contains act = true)
    (there : ∀ n, s.acts.contains (owner n) = true) (r : Root) :
    s.rootExists (swapOwner act owner r) = s.rootExists r := by
  cases r with
  | binding a n =>
    unfold swapOwner
    dsimp only
    split
    · rename_i e
      subst e
      exact (there n).trans here.symm
    · split
      · rename_i e
        subst e
        exact here.trans (there n).symm
      · rfl
  | _ => rfl

/-! ## Events -/

/-- A record of a row and the event it makes have the same names. -/
theorem RowEvent.renamed_toEvKind (g : Root → Root) (e : RowEvent) :
    (e.renamed g).toEvKind = e.toEvKind.renamed g := by
  cases e <;> rfl

/-- The roots a value names. -/
def Held.rootsNamed : Held → List Root
  | .owned _ => []
  | .ref p ks => p.root :: ks.map (·.root)
  | .range b es ks => b.toPlace.root :: (es.map (·.root) ++ ks.map (·.root))

/-- The roots a record names. -/
def EvKind.rootsNamed : EvKind → List Root
  | .access a => a.place.root :: a.deferred
  | .window b => b.holders ++ (b.operands.map (·.root) ++ b.changes.map (·.base.root))
  | .refBind r ts b => r :: (ts.map (·.root) ++ (b.base.toList.map (·.toPlace.root) ++ b.selectors.map (·.root)))
  | .scopeEnd rs => rs
  | .hostNow _ _ _ outcome writes accesses =>
    outcome.rootsNamed ++ (writes.flatMap Held.rootsNamed ++ accesses.flatMap (fun a => a.place.root :: a.deferred))
  | .hostProduce _ outcome writes => outcome.rootsNamed ++ writes.flatMap Held.rootsNamed
  | _ => []

section Agree

variable {f : Root → Root}

private theorem place_agree {p : Place} (h : f p.root = g p.root) : p.renamed f = p.renamed g := by
  simp only [Place.renamed, h]

private theorem places_agree {ps : List Place} (h : ∀ r ∈ ps.map (·.root), f r = g r) :
    ps.map (Place.renamed f) = ps.map (Place.renamed g) :=
  List.map_congr_left fun _ hp => place_agree (h _ (List.mem_map_of_mem hp))

theorem Held.renamed_agree {h : Held} (same : ∀ r ∈ h.rootsNamed, f r = g r) : h.renamed f = h.renamed g := by
  cases h with
  | owned v => rfl
  | ref p ks =>
    simp only [Held.rootsNamed, List.forall_mem_cons] at same
    simp only [Held.renamed, place_agree same.1, places_agree same.2]
  | range b es ks =>
    simp only [Held.rootsNamed, List.forall_mem_cons, List.forall_mem_append] at same
    simp only [Held.renamed, place_agree same.1, places_agree same.2.1, places_agree same.2.2]

private theorem helds_agree {hs : List Held} (same : ∀ r ∈ hs.flatMap Held.rootsNamed, f r = g r) :
    hs.map (Held.renamed f) = hs.map (Held.renamed g) :=
  List.map_congr_left fun h hh => Held.renamed_agree fun r hr => same r (List.mem_flatMap.mpr ⟨h, hh, hr⟩)

/-- Two changes of names that agree at the roots a record names give the same
record. -/
theorem EvKind.renamed_agree {k : EvKind} (same : ∀ r ∈ k.rootsNamed, f r = g r) : k.renamed f = k.renamed g := by
  cases k with
  | access a =>
    simp only [EvKind.rootsNamed, List.forall_mem_cons] at same
    simp only [EvKind.renamed, EvKind.renameRoots, Access.renamed, place_agree same.1, List.map_congr_left same.2]
  | window b =>
    simp only [EvKind.rootsNamed, List.forall_mem_append] at same
    have changes : b.changes.map (WindowExtent.renamed f) = b.changes.map (WindowExtent.renamed g) :=
      List.map_congr_left fun w hw => by
        have eq : f w.base.root = g w.base.root := same.2.2 _ (List.mem_map_of_mem hw)
        simp only [WindowExtent.renamed, place_agree eq]
    simp only [EvKind.renamed, EvKind.renameRoots, WindowBoundary.renamed, List.map_congr_left same.1,
      places_agree same.2.1, changes]
  | refBind r ts b =>
    obtain ⟨base, ks⟩ := b
    simp only [EvKind.rootsNamed, List.forall_mem_cons, List.forall_mem_append] at same
    obtain ⟨root, targets, run, selectors⟩ := same
    simp only [EvKind.renamed, EvKind.renameRoots, root, places_agree targets, places_agree selectors]
    cases base with
    | none => rfl
    | some x =>
      have at_ : f x.toPlace.root = g x.toPlace.root := run _ (by simp)
      simp only [Option.map_some, place_agree at_]
  | scopeEnd rs => exact congrArg EvKind.scopeEnd (List.map_congr_left same)
  | hostNow fn args call outcome writes accesses =>
    simp only [EvKind.rootsNamed, List.forall_mem_append] at same
    have third : accesses.map (Access.renamed f) = accesses.map (Access.renamed g) :=
      List.map_congr_left fun a ha => by
        have hs : ∀ r ∈ a.place.root :: a.deferred, f r = g r :=
          fun r hr => same.2.2 r (List.mem_flatMap.mpr ⟨a, ha, hr⟩)
        simp only [List.forall_mem_cons] at hs
        simp only [Access.renamed, place_agree hs.1, List.map_congr_left hs.2]
    simp only [EvKind.renamed, EvKind.renameRoots, Held.renamed_agree same.1, helds_agree same.2.1, third]
  | hostProduce call outcome writes =>
    simp only [EvKind.rootsNamed, List.forall_mem_append] at same
    simp only [EvKind.renamed, EvKind.renameRoots, Held.renamed_agree same.1, helds_agree same.2]
  | _ => rfl

end Agree

/-- A sufficient condition for agreement over the same list of frames: each member's
reading of it changes the roots it names as the member's exchange does, and
a private launch binding needs no change of its root. -/
def EventSeen (copied : Bool) : List (ActId × MemberAt) → Event → Prop
  | [], _ => True
  | (own, w) :: rest, e =>
    (∀ r ts b, e.kind = .refBind r ts b → (if copied then r else w.asBase own r) = w.asBase own r) ∧
      (∀ r ∈ e.kind.rootsNamed, w.asBase own r = w.exchange own r) ∧
      EventSeen copied rest (e.renamed (w.exchange own))

theorem MemberAt.asBaseEvent_renamed (w : MemberAt) (own : ActId) {copied : Bool} {e : Event}
    (own_ : ∀ r ts b, e.kind = .refBind r ts b → (if copied then r else w.asBase own r) = w.asBase own r) :
    w.asBaseEvent own copied e = e.renamed (w.asBase own) := by
  obtain ⟨s, k, o, h⟩ := e
  cases k with
  | refBind r ts b =>
    have eq := own_ r ts b rfl
    cases copied
    · rfl
    · change r = w.asBase own r at eq
      simp only [MemberAt.asBaseEvent, Event.renameRoots, Event.renamed, EvKind.renamed,
        EvKind.renameRoots, ite_true, id_eq]
      rw [← eq]
  | _ => rfl

private theorem place_comp (h f : Root → Root) (p : Place) : (p.renamed f).renamed h = p.renamed (h ∘ f) := rfl

private theorem places_comp (h f : Root → Root) (ps : List Place) :
    (ps.map (Place.renamed f)).map (Place.renamed h) = ps.map (Place.renamed (h ∘ f)) := by
  rw [List.map_map]
  rfl

theorem Held.renamed_comp (h f : Root → Root) (v : Held) : (v.renamed f).renamed h = v.renamed (h ∘ f) := by
  cases v with
  | owned v => rfl
  | ref p ks => simp only [Held.renamed, place_comp, places_comp]
  | range b es ks => simp only [Held.renamed, place_comp, places_comp]

theorem Event.renameRoots_comp (h f k b : Root → Root) (e : Event) :
    (e.renameRoots f b).renameRoots h k = e.renameRoots (h ∘ f) (k ∘ b) := by
  have helds : ∀ hs : List Held, (hs.map (Held.renamed f)).map (Held.renamed h) = hs.map (Held.renamed (h ∘ f)) := by
    intro hs
    rw [List.map_map]
    exact List.map_congr_left fun v _ => v.renamed_comp h f
  have accs : ∀ as : List Access, (as.map (Access.renamed f)).map (Access.renamed h) =
      as.map (Access.renamed (h ∘ f)) := by
    intro as
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by simp only [Function.comp_apply, Access.renamed, place_comp, List.map_map]
  obtain ⟨s, k, o, by_⟩ := e
  cases k with
  | access a => simp only [Event.renameRoots, EvKind.renameRoots, Access.renamed, place_comp, List.map_map]
  | window w =>
    simp only [Event.renameRoots, EvKind.renameRoots, WindowBoundary.renamed, List.map_map]
    rfl
  | refBind r ts b =>
    obtain ⟨base, ks⟩ := b
    simp only [Event.renameRoots, EvKind.renameRoots, places_comp]
    cases base <;> rfl
  | scopeEnd rs =>
    simp only [Event.renameRoots, EvKind.renameRoots, List.map_map]
  | hostNow fn args call outcome writes accesses =>
    simp only [Event.renameRoots, EvKind.renameRoots, Held.renamed_comp, helds, accs]
  | hostProduce call outcome writes =>
    simp only [Event.renameRoots, EvKind.renameRoots, Held.renamed_comp, helds]
  | _ => rfl

theorem Event.renamed_comp (h f : Root → Root) (e : Event) : (e.renamed f).renamed h = e.renamed (h ∘ f) :=
  Event.renameRoots_comp h f h f e

private theorem event_id (e : Event) : e.renameRoots id id = e := by
  have places : ∀ ps : List Place, ps.map (Place.renamed id) = ps := fun ps => List.map_id' ps
  have helds : ∀ hs : List Held, hs.map (Held.renamed id) = hs := fun hs =>
    (List.map_congr_left fun v _ => Held.renamed_id v).trans (List.map_id' hs)
  obtain ⟨s, k, o, by_⟩ := e
  cases k with
  | access a => simp only [Event.renameRoots, EvKind.renameRoots, Access.renamed, Place.renamed_id, List.map_id]
  | window w =>
    have changes : w.changes.map (WindowExtent.renamed id) = w.changes := List.map_id' _
    simp only [Event.renameRoots, EvKind.renameRoots, WindowBoundary.renamed, List.map_id, places, changes]
  | refBind r ts b =>
    obtain ⟨base, ks⟩ := b
    simp only [Event.renameRoots, EvKind.renameRoots, places]
    cases base <;> rfl
  | scopeEnd rs => simp only [Event.renameRoots, EvKind.renameRoots, List.map_id]
  | hostNow fn args call outcome writes accesses =>
    have accs : accesses.map (Access.renamed id) = accesses := by
      have eq : Access.renamed id = id := by
        funext a
        simp only [Access.renamed, Place.renamed_id, List.map_id, id_eq]
      rw [eq, List.map_id]
    simp only [Event.renameRoots, EvKind.renameRoots, Held.renamed_id, helds, accs]
  | hostProduce call outcome writes => simp only [Event.renameRoots, EvKind.renameRoots, Held.renamed_id, helds]
  | _ => rfl

private theorem viewEvent_cons (copied : Bool) (own : ActId) (w : MemberAt)
    (rest : List (ActId × MemberAt)) (e : Event) :
    viewEvent copied ((own, w) :: rest) e = viewEvent copied rest (w.asBaseEvent own copied e) := by
  cases rest with
  | nil => cases copied <;> rfl
  | cons x xs =>
    let h := historyNames (x :: xs)
    cases copied
    · exact (Event.renameRoots_comp h (w.asBase own) h (w.asBase own) e).symm
    · exact (Event.renameRoots_comp h (w.asBase own) id id e).symm

/-- The single traversal reads each event as successive frame readings in
stack order, with the launch classification fixed at the original event. -/
theorem viewEvent_fold (copied : Bool) (xs : List (ActId × MemberAt)) (e : Event) :
    viewEvent copied xs e = xs.foldl (fun d x => x.2.asBaseEvent x.1 copied d) e := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨own, w⟩ := x
    rw [viewEvent_cons, List.foldl_cons, ih]

/-- Under `EventSeen`, reading an event agrees with exchanging the same
list of members. The store may use a shorter list. -/
theorem viewEvent_renamed {copied : Bool} : ∀ {xs : List (ActId × MemberAt)} {e : Event}, EventSeen copied xs e →
    viewEvent copied xs e = e.renamed (viewNames xs)
  | [], e, _ => (event_id e).symm
  | (own, w) :: rest, e, seen => by
    obtain ⟨mine, agree, more⟩ := seen
    have here : w.asBaseEvent own copied e = e.renamed (w.exchange own) := by
      rw [w.asBaseEvent_renamed own mine]
      exact congrArg (fun k => { e with kind := k }) (EvKind.renamed_agree agree)
    rw [viewEvent_cons, here, viewEvent_renamed more, Event.renamed_comp, viewNames]

/-- A member's reading and its exchange agree at what the member's rows name,
and at every binding neither moves. They differ at the member's own binding of
a name it has from outside and at the reaching activation's of one the member
declares, which no row of the member names. -/
theorem MemberAt.asBase_exchange (w : MemberAt) (own : ActId) {a : ActId} {n : String}
    (names : a = w.home own n ∨ (a ≠ own ∧ a ≠ w.owner own n ∧ a ≠ w.base)) :
    w.asBase own (.binding a n) = w.exchange own (.binding a n) := by
  rcases names with e | ⟨own_, owner, base⟩
  · subst e
    by_cases b : w.home own n = w.base <;> simp [MemberAt.asBase, MemberAt.exchange, swapOwner, b]
  · by_cases h : a = w.home own n
    · subst h
      simp [MemberAt.asBase, MemberAt.exchange, swapOwner, base]
    · simp [MemberAt.asBase, MemberAt.exchange, swapOwner, own_, owner, base, h]

/-! ## A release a strand owes -/

/-- A machine under other names: its store's roots and its trace's events. -/
def Machine.named {P : Type} (m : Machine P) (g : Root → Root) (F : Event → Event) : Machine P :=
  { m with store := m.store.renamed g, trace := m.trace.map F }

section Releases

variable {P : Type} {F : Event → Event}

theorem Machine.named_emit (m : Machine P) (s : StrandId) (ks ks' : List EvKind)
    (events : ∀ o, (ks.map fun k => F { strand := s, kind := k, origin := o }) =
      ks'.map fun k => { strand := s, kind := k, origin := o })
    (ended : ks'.foldl Machine.noteBindingEvent m.endedBindings = ks.foldl Machine.noteBindingEvent m.endedBindings)
    (windows : ks'.foldl Machine.noteMemberWindow m.memberWindows = ks.foldl Machine.noteMemberWindow m.memberWindows) :
    (m.named g F).emit s ks' = (m.emit s ks).named g F := by
  have origin : (m.named g F).originOf s = m.originOf s := rfl
  unfold Machine.emit
  rw [origin]
  cases h : m.record with
  | true =>
    simp only [h, ite_true, Machine.named, Machine.noteBindings, windows, ended, Array.map_append, List.map_toArray,
      List.map_map, Function.comp_def, events]
  | false =>
    simp only [h, Bool.false_eq_true, ite_false, Machine.named, Machine.noteBindings, windows, ended]

/-- How a trace's events are read where a strand releases what a place holds:
the consumption of the place is that of the place under its other name, and
what names no root is as it was. -/
structure ReleaseSeen (g : Root → Root) (F : Event → Event) (s : StrandId) (p : Place) : Prop where
  consumed : ∀ o, F { strand := s, kind := .access { kind := .consume, place := p }, origin := o } =
    { strand := s, kind := .access { kind := .consume, place := p.renamed g }, origin := o }
  freed : ∀ n o, F { strand := s, kind := .free n, origin := o } = { strand := s, kind := .free n, origin := o }
  handle : ∀ x o, F { strand := s, kind := .handleEnd x, origin := o } =
    { strand := s, kind := .handleEnd x, origin := o }

private theorem endHandle_named {s : StrandId} {p : Place} (seen : ReleaseSeen g F s p) (m : Machine P) (o : ObjId) :
    endHandle (m.named g F) s o none = (endHandle m s o none).map fun x => (x.1.named g F, x.2) := by
  have obj : (m.named g F).obj? o = m.obj? o := rfl
  unfold endHandle
  rw [obj]
  cases m.obj? o with
  | none => rfl
  | some ob =>
    dsimp only
    split
    · rfl
    · have set_ : (m.named g F).setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 } =
          (m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).named g F := rfl
      rw [set_, Machine.named_emit _ s [.handleEnd o] [.handleEnd o] (fun x => congrArg (· :: []) (seen.handle o x)) rfl rfl]
      split <;> rfl

private theorem endHandles_named {s : StrandId} {p : Place} (seen : ReleaseSeen g F s p) :
    ∀ (os : List ObjId) (m : Machine P),
      endHandles (m.named g F) s os = (endHandles m s os).map fun x => (x.1.named g F, x.2)
  | [], _ => rfl
  | o :: os, m => by
    simp only [endHandles, endHandle_named seen]
    cases endHandle m s o none with
    | error e => rfl
    | ok x =>
      obtain ⟨m', q⟩ := x
      simp only [Except.map, endHandles_named seen os m']
      cases endHandles m' s os with
      | error e => rfl
      | ok y => rfl

/-- The release of what a place holds is the release of what the place holds
under its other name [STOR-3]. -/
theorem release_named (inj : ∀ a b, g a = g b → a = b) {s : StrandId} {p : Place} (seen : ReleaseSeen g F s p)
    (walk : Owned → List ObjId) (m : Machine P) :
    release walk (m.named g F) s (p.renamed g) = (release walk m s p).map fun x => (x.1.named g F, x.2) := by
  have get : (m.named g F).store.get? (p.renamed g) = (m.store.get? p).map (Held.renamed g) :=
    m.store.get?_renamed inj p
  have put : (m.named g F).store.put (p.renamed g) none = (m.store.put p none).map (Store.renamed g) :=
    m.store.put_renamed inj p none
  unfold release
  rw [get, put]
  cases m.store.get? p with
  | none => rfl
  | some h =>
    cases m.store.put p none with
    | none => rfl
    | some store =>
      have one : Machine.emit { m.named g F with store := store.renamed g } s
            [.access { kind := .consume, place := p.renamed g }] =
          (Machine.emit { m with store } s [.access { kind := .consume, place := p }]).named g F :=
        Machine.named_emit { m with store } s _ _ (fun o => congrArg (· :: []) (seen.consumed o)) rfl rfl
      cases h with
      | ref _ _ => exact congrArg (fun x => Except.ok (x, [])) one
      | range _ _ _ => exact congrArg (fun x => Except.ok (x, [])) one
      | owned v =>
        simp only [Option.map_some, Held.renamed]
        rw [one]
        split
        · exact endHandles_named seen _ _
        · rw [Machine.named_emit _ s [.free v.allocations] [.free v.allocations]
            (fun o => congrArg (· :: []) (seen.freed _ o)) rfl rfl]
          exact endHandles_named seen _ _

end Releases

private theorem viewEvent_plain {copied : Bool} : ∀ (xs : List (ActId × MemberAt)) {e : Event},
    (∀ (w : MemberAt) own, w.asBaseEvent own copied e = e) → viewEvent copied xs e = e
  | [], _, _ => rfl
  | (own, w) :: rest, e, plain => by
    rw [viewEvent_cons, plain w own]
    exact viewEvent_plain rest plain

/-- The release a strand owes of a place is, in the source's reading of the
machine, that of the place the source names, where the history and store agree on
the root of the released place. -/
theorem release_asSource (walk : Owned → List ObjId) (m : Machine SourcePt) (s : StrandId) (p : Place)
    (seen : historyNames m.historyMembers p.root = viewNames m.running p.root) :
    release walk m.asSource s (p.renamed (viewNames m.running)) =
      (release walk m s p).map fun x => (x.1.named (viewNames m.running) (m.readEvent m.historyMembers), x.2) :=
  release_named (F := m.readEvent m.historyMembers) (viewNames_injective m.running)
    { consumed := fun o => by
        have place := place_agree (p := p) seen
        rw [← place]
        cases m.historyMembers <;> rfl
      freed := fun _ _ => viewEvent_plain (copied := false) m.historyMembers fun _ _ => rfl
      handle := fun _ _ => viewEvent_plain (copied := false) m.historyMembers fun _ _ => rfl } walk m

/-! ## The validity of a reference -/

namespace MemberValid

abbrev survives := survivesWith (fun _ => none)

def support (g : Root → Root) (b : RefSupport) : RefSupport :=
  ⟨b.base.map fun x => ⟨x.toPlace.renamed g, x.start⟩, b.selectors.map (Place.renamed g)⟩

theorem support_places (b : RefSupport) : (support g b).places = b.places.map (Place.renamed g) := by
  obtain ⟨base, ks⟩ := b
  cases base <;> simp [RefSupport.places, support]

private theorem any_renamed (ps : List Place) {f f' : Place → Bool} (h : ∀ p, f' (p.renamed g) = f p) :
    (ps.map (Place.renamed g)).any f' = ps.any f := by
  rw [List.any_map]
  exact congrArg (fun F => List.any ps F) (funext h)

private theorem contains_renamed (inj : ∀ a b, g a = g b → a = b) (rs : List Root) (r : Root) :
    (rs.map g).contains (g r) = rs.contains r := by
  induction rs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.contains_cons, beq_names inj, ih]

private theorem window_renamed (inj : ∀ a b, g a = g b → a = b)
    (w : WindowBoundary) (r : Root) (ts : List Place) (b : RefSupport) :
    (w.renamed g).ends (g r) (ts.map (Place.renamed g)) (support g b) = w.ends r ts b := by
  have equal : ∀ p q : Place, (p.renamed g == q.renamed g) = (p == q) := by
    intro p q
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      have roots := inj p.root q.root (congrArg Place.root h)
      have paths : p.path = q.path := by
        have same := congrArg Place.path h
        exact same
      cases p; cases q
      rw [Place.mk.injEq]
      exact ⟨roots, paths⟩
    · exact congrArg (Place.renamed g)
  have matchBase : ∀ (o : Option Place) (p : Place),
      (o.map (Place.renamed g) == some (p.renamed g)) = (o == some p) := by
    intro o p
    cases o with
    | none => rfl
    | some q => rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.map_some, Option.some.injEq,
        Option.some.injEq, ← beq_iff_eq, equal, beq_iff_eq]
  have inside : ∀ (o : Option Place) (p : Place),
      (o.map (Place.renamed g)).any (fun q => intoWindowAt q (p.renamed g)) =
        o.any (fun q => intoWindowAt q p) := by
    intro o p
    cases o <;> simp [Option.any, intoWindowAt, Place.renamed, beq_names inj]
  have lost : ∀ (x : WindowExtent) (p : Place), (x.renamed g).lost (p.renamed g) = x.lost p := by
    intro x p
    simp only [WindowExtent.lost, WindowExtent.renamed, intoWindowAt, Place.renamed, beq_names inj] <;> rfl
  have atPlace : ∀ p : Place, (w.renamed g).endsAt (p.renamed g) = w.endsAt p := by
    intro p
    have ops : ∀ o : WinOp, o.invalidation (w.renamed g).operands (p.renamed g) = o.invalidation w.operands p := by
      intro o
      simp only [WinOp.invalidation, WindowBoundary.renamed, List.length_map, List.getElem?_map, inside]
    have marks : (w.renamed g).changes.any (fun x => x.lost (p.renamed g)) = w.changes.any fun x => x.lost p := by
      simp only [WindowBoundary.renamed, List.any_map, Function.comp_def, lost]
    unfold WindowBoundary.endsAt
    rw [marks]
    simp only [ops] <;> rfl
  have lostRun : ∀ (y : WindowExtent) (x : RunBase),
      (y.renamed g).lostRun ⟨x.toPlace.renamed g, x.start⟩ ts.length = y.lostRun x ts.length := by
    intro y x
    unfold WindowExtent.lostRun
    rw [lost]
    change (_ || (y.base.renamed g == x.toPlace.renamed g && _)) = _
    rw [equal] <;> rfl
  have atRun : ∀ x : RunBase,
      (w.renamed g).endsRun ⟨x.toPlace.renamed g, x.start⟩ ts.length = w.endsRun x ts.length := by
    intro x
    unfold WindowBoundary.endsRun
    rw [atPlace]
    cases op : w.operation <;>
      simp [WindowBoundary.renamed, op, Option.any, List.any_map, Function.comp_def, matchBase, lostRun]
  unfold WindowBoundary.ends
  have holders : (w.renamed g).holders.contains (g r) = w.holders.contains r :=
    contains_renamed inj _ _
  rw [holders, any_renamed ts atPlace]
  obtain ⟨base, selectors⟩ := b
  cases base <;> simp only [support, any_renamed selectors atPlace, List.length_map,
    Option.map_none, Option.map_some, Option.any, atRun]

private theorem atomic_of_renamed {k : EvKind} {o : ObjId} (h : k.renamed g = .atomicEnd o) :
    k = .atomicEnd o := by
  cases k with
  | atomicEnd _ => exact h
  | _ => cases h

/-- The strand that completes an atomic statement is neither the holder's
strand in the machine nor its strand in the source's reading. -/
def OtherCompletion (g : Root → Root) (r : Root) (e : Event) : Prop :=
  ∀ o, e.kind = .atomicEnd o → r.strand? ≠ some e.strand ∧ (g r).strand? ≠ some e.strand

theorem survives_renamed (inj : ∀ a b, g a = g b → a = b) (r : Root) (ts : List Place) (b : RefSupport) {e : Event}
    (calm : OtherCompletion g r e) :
    survives (g r) (ts.map (Place.renamed g)) (support g b) (e.renamed g) = survives r ts b e := by
  have here : completesState r ts b e = false :=
    Creation.completes_other fun o h => (calm o h).1
  have there : completesState (g r) (ts.map (Place.renamed g)) (support g b) (e.renamed g) = false :=
    Creation.completes_other fun o h => (calm o (atomic_of_renamed (g := g) (k := e.kind) h)).2
  unfold survives survivesWith
  rw [here, there]
  have write : ∀ w : Place,
      ((ts.map (Place.renamed g)).any (invalidates machineRel (.write (w.renamed g))) =
        ts.any (invalidates machineRel (.write w))) ∧
      (support g b).endedBy (.write (w.renamed g)) = b.endedBy (.write w) := by
    intro w
    refine ⟨any_renamed ts fun p => ?_, ?_⟩
    · simp only [invalidates, machineRel, Place.renamed, beq_names inj]
    · simp only [RefSupport.endedBy, support_places]
      refine any_renamed _ fun p => ?_
      simp only [rangePathEnds, invalidates, rangePathRel, Place.covers_renamed inj]
  have consume : ∀ w : Place,
      ((ts.map (Place.renamed g)).any (invalidates machineRel (.consume (w.renamed g))) =
        ts.any (invalidates machineRel (.consume w))) ∧
      (support g b).endedBy (.consume (w.renamed g)) = b.endedBy (.consume w) := by
    intro w
    refine ⟨any_renamed ts fun p => ?_, ?_⟩
    · simp only [invalidates, machineRel, Place.covers_renamed inj]
    · simp only [RefSupport.endedBy, support_places]
      refine any_renamed _ fun p => ?_
      simp only [rangePathEnds, invalidates, rangePathRel, Place.covers_renamed inj]
  have scope : ∀ rs : List Root,
      ((ts.map (Place.renamed g)).any (invalidates machineRel (.scopeEnd (rs.map g))) =
        ts.any (invalidates machineRel (.scopeEnd rs))) ∧
      (support g b).endedBy (.scopeEnd (rs.map g)) = b.endedBy (.scopeEnd rs) := by
    intro rs
    refine ⟨any_renamed ts fun p => ?_, ?_⟩
    · simp only [invalidates, machineRel, Place.renamed, List.any_map, Function.comp_def, beq_names inj]
    · simp only [RefSupport.endedBy, support_places]
      refine any_renamed _ fun p => ?_
      simp only [rangePathEnds, invalidates, rangePathRel, Place.renamed, List.any_map, Function.comp_def,
        beq_names inj]
  have both : ∀ {a a' c c' d d' : Bool}, (a' = a ∧ c' = c) → d' = d →
      (!false && (!a' && !c' && !d')) = (!false && (!a && !c && !d)) := by
    rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ rfl
    rfl
  obtain ⟨s, k, o, by_⟩ := e
  cases k with
  | access a =>
    obtain ⟨kind, place, claim, mark, deferred⟩ := a
    have written := both (write place) (rfl : false = false)
    have consumed := both (consume place) (rfl : false = false)
    cases kind with
    | read => rfl
    | write => exact written
    | consume =>
      cases mark with
      | true => exact written
      | false =>
        simp only [Event.renamed, EvKind.renamed, EvKind.renameRoots, Access.renamed,
          invEvOf, contains_renamed inj, Bool.false_or]
        cases h : deferred.contains r
        · exact consumed
        · exact written
  | window w =>
    have holders : (w.renamed g).holders.contains (g r) = w.holders.contains r :=
      contains_renamed inj _ _
    simp only [Event.renamed, EvKind.renamed, EvKind.renameRoots, invEvOf, holders,
      window_renamed inj]
    cases w.holders.contains r <;>
      simp [RefSupport.endedBy, support_places, List.any_map, Function.comp_def, invalidates] <;> rfl
  | scopeEnd rs =>
    have ended := both (scope rs) (contains_renamed inj rs r)
    exact ended
  | _ => rfl

private theorem last_other {t : History} {e : Event} {r : Root} (other : ∀ us c, e.kind ≠ .refBind r us c) :
    lastBind (t.push e) r = lastBind t r := by
  rw [Creation.last_push]
  split
  · rename_i q us c kind
    refine ite_eq_right fun h => ?_
    rw [beq_iff_eq] at h
    subst h
    exact other us c kind
  · rfl

private theorem last_bound {t : History} {e : Event} {r : Root} {us : List Place} {c : RefSupport}
    (kind : e.kind = .refBind r us c) : lastBind (t.push e) r = some (t.size, us, c) := by
  rw [Creation.last_push, kind]
  exact ite_eq_left (beq_self_eq_true r)

private theorem other_renamed (inj : ∀ a b, g a = g b → a = b) {e : Event} {r : Root}
    (other : ∀ us c, e.kind ≠ .refBind r us c) : ∀ us c, (e.renamed g).kind ≠ .refBind (g r) us c := by
  obtain ⟨s, k, o, by_⟩ := e
  cases k with
  | refBind q vs d =>
    intro us c h
    have same : g q = g r := by
      simp only [Event.renamed, EvKind.renamed, EvKind.renameRoots, EvKind.refBind.injEq] at h
      exact h.1
    cases inj q r same
    exact other vs d rfl
  | _ => exact fun _ _ h => nomatch h

/-- Two traces in which root `r` and root `g r` were bound at the same place
last, the one's reference the other's under the other names, and are valid
alike, stay so with events and the same events under the other names. -/
theorem valid_append (inj : ∀ a b, g a = g b → a = b) {r : Root} : ∀ (new : List Event) (t t' : History) (k : Nat)
    (ts : List Place) (b : RefSupport), t'.size = t.size → lastBind t r = some (k, ts, b) →
    lastBind t' (g r) = some (k, ts.map (Place.renamed g), support g b) → refValid t' (g r) = refValid t r →
    (∀ e ∈ new, OtherCompletion g r e) →
    refValid (t' ++ (new.map (Event.renamed g)).toArray) (g r) = refValid (t ++ new.toArray) r
  | [], t, t', _, _, _, _, _, _, valid, _ => by simpa using valid
  | e :: new, t, t', k, ts, b, size, last, last', valid, calm => by
    rw [List.map_cons, ConsumeKeeps.append_cons_toArray, ConsumeKeeps.append_cons_toArray]
    have size' : (t'.push (e.renamed g)).size = (t.push e).size := by simp only [Array.size_push, size]
    have rest := fun x hx => calm x (List.mem_cons_of_mem _ hx)
    by_cases binds : ∃ us c, e.kind = .refBind r us c
    · obtain ⟨us, c, kind⟩ := binds
      have kind' : (e.renamed g).kind = .refBind (g r) (us.map (Place.renamed g)) (support g c) := by
        simp only [Event.renamed, kind, EvKind.renamed, EvKind.renameRoots, support]
      refine valid_append inj new _ _ t.size us c size' (last_bound kind) (size ▸ last_bound kind') ?_ rest
      rw [Kernel.refValid_push_bind _ _ kind, Kernel.refValid_push_bind _ _ kind']
    · have other : ∀ us c, e.kind ≠ .refBind r us c := fun us c h => binds ⟨us, c, h⟩
      have same := last_other (t := t) other
      have same' := last_other (t := t') (other_renamed inj other)
      refine valid_append inj new _ _ k ts b size' (same.trans last) (same'.trans last') ?_ rest
      rw [OtherSteps.valid_push_same last same, OtherSteps.valid_push_same last' same', valid]
      exact congrArg (fun v => refValid t r && v) (survives_renamed inj r ts b (calm e List.mem_cons_self))

end MemberValid

/-- A reference is valid in a trace read by `F` exactly where it is in the
trace, on two conditions. From its last binding on, `F` gives each event under
other names, whatever it makes of the events before. Any atomic statement
completed after that binding belongs to another strand in both readings. -/
theorem refValid_named (inj : ∀ a b, g a = g b → a = b) {F : Event → Event} {before : History} {bound : Event}
    {after : List Event} {r : Root} {ts : List Place} {b : RefSupport} (kind : bound.kind = .refBind r ts b)
    (seen : ∀ e ∈ bound :: after, F e = e.renamed g) (calm : ∀ e ∈ after, MemberValid.OtherCompletion g r e) :
    refValid ((before.push bound ++ after.toArray).map F) (g r) = refValid (before.push bound ++ after.toArray) r := by
  have split_ : (before.push bound ++ after.toArray).map F =
      (before.map F).push (bound.renamed g) ++ (after.map (Event.renamed g)).toArray := by
    have tail : after.toArray.map F = (after.map (Event.renamed g)).toArray := by
      rw [List.map_toArray, List.map_congr_left fun e he => seen e (List.mem_cons_of_mem _ he)]
    rw [Array.map_append, Array.map_push, seen bound List.mem_cons_self, tail]
  have kind' : (bound.renamed g).kind = .refBind (g r) (ts.map (Place.renamed g)) (MemberValid.support g b) := by
    simp only [Event.renamed, kind, EvKind.renamed, EvKind.renameRoots, MemberValid.support]
  have last : lastBind (before.push bound) r = some (before.size, ts, b) := by
    rw [Creation.last_push, kind]
    exact ite_eq_left (beq_self_eq_true r)
  have last' : lastBind ((before.map F).push (bound.renamed g)) (g r) =
      some (before.size, ts.map (Place.renamed g), MemberValid.support g b) := by
    rw [Creation.last_push, kind', Array.size_map]
    exact ite_eq_left (beq_self_eq_true (g r))
  rw [split_]
  refine MemberValid.valid_append inj after _ _ before.size ts b ?_ last last' ?_ calm
  · simp only [Array.size_push, Array.size_map]
  · rw [Kernel.refValid_push_bind _ _ kind, Kernel.refValid_push_bind _ _ kind']

/-- A reference a member bound is valid where the source's statements read it
exactly where it is in the machine [REF-2, PAR-1]. From that binding on, the
events use the store's names. Atomic statements completed by other strands
can appear anywhere in the trace. -/
theorem refValid_asSource (m : Machine SourcePt) {before : History} {bound : Event} {after : List Event} {r : Root}
    {ts : List Place} {b : RefSupport} (trace : m.trace = before.push bound ++ after.toArray)
    (kind : bound.kind = .refBind r ts b)
    (seen : ∀ e ∈ bound :: after, m.readEvent m.historyMembers e = e.renamed (viewNames m.running))
    (calm : ∀ e ∈ after, MemberValid.OtherCompletion (viewNames m.running) r e) :
    refValid m.asSource.trace (viewNames m.running r) = refValid m.trace r := by
  show refValid (m.trace.map (m.readEvent m.historyMembers)) (viewNames m.running r) = _
  rw [trace]
  exact refValid_named (F := m.readEvent m.historyMembers) (viewNames_injective m.running) kind seen calm

/-! ## Several members at once -/

/-- Two exchanges that move different bindings commute. -/
theorem swapOwner_commute {a b : ActId} {o o' : String → ActId}
    (apart : ∀ n, a ≠ b ∧ a ≠ o' n ∧ o n ≠ b ∧ o n ≠ o' n) (r : Root) :
    swapOwner a o (swapOwner b o' r) = swapOwner b o' (swapOwner a o r) := by
  cases r with
  | binding x n =>
    obtain ⟨h1, h2, h3, h4⟩ := apart n
    by_cases e1 : x = a
    · subst e1
      simp [swapOwner, h1, h2, h3, h4]
    · by_cases e2 : x = o n
      · subst e2
        simp [swapOwner, e1, h1, h2, h3, h4]
      · by_cases e3 : x = b
        · subst e3
          simp [swapOwner, h1.symm, h2.symm, h3.symm, h4.symm]
        · by_cases e4 : x = o' n
          · subst e4
            simp [swapOwner, e3, h1.symm, h2.symm, h3.symm, h4.symm]
          · simp [swapOwner, e1, e2, e3, e4]
  | _ => rfl

/-- A member and another, whose exchanges move different bindings. -/
def MemberAt.ApartFrom (w : MemberAt) (own : ActId) (y : ActId × MemberAt) : Prop :=
  ∀ n, w.base ≠ y.2.base ∧ w.base ≠ y.2.home y.1 n ∧ w.home own n ≠ y.2.base ∧ w.home own n ≠ y.2.home y.1 n

theorem viewNames_append (xs ys : List (ActId × MemberAt)) :
    viewNames (xs ++ ys) = viewNames ys ∘ viewNames xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show viewNames (xs ++ ys) ∘ x.2.exchange x.1 = _
    rw [ih]
    rfl

/-- The names of a store where several members run are one member's exchange
and then what the others change, which moves no binding of the activation that
reached its site. -/
theorem viewNames_member {xs ys : List (ActId × MemberAt)} {own : ActId} {w : MemberAt}
    (apart : ∀ y ∈ xs ++ ys, w.ApartFrom own y) :
    viewNames (xs ++ (own, w) :: ys) = viewNames (xs ++ ys) ∘ w.exchange own ∧
      ∀ n, viewNames (xs ++ ys) (.binding w.base n) = .binding w.base n := by
  constructor
  · have pass : ∀ zs : List (ActId × MemberAt), (∀ y ∈ zs, w.ApartFrom own y) →
        w.exchange own ∘ viewNames zs = viewNames zs ∘ w.exchange own := by
      intro zs
      induction zs with
      | nil => exact fun _ => rfl
      | cons z zs ih =>
        obtain ⟨o, v⟩ := z
        intro h
        funext r
        have rest := congrFun (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (v.exchange o r)
        have here := swapOwner_commute (h (o, v) List.mem_cons_self) r
        simp only [Function.comp, viewNames] at rest ⊢
        rw [rest]
        exact congrArg (viewNames zs) here
    rw [viewNames_append, viewNames_append]
    show viewNames ys ∘ (w.exchange own ∘ viewNames xs) = _
    rw [pass xs fun y hy => apart y (List.mem_append_left _ hy)]
    rfl
  · generalize xs ++ ys = zs at apart
    intro n
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨h1, h2, _, _⟩ := apart z List.mem_cons_self n
      have here : z.2.exchange z.1 (.binding w.base n) = .binding w.base n := by
        simp [MemberAt.exchange, swapOwner, h1, h2]
      show viewNames zs (z.2.exchange z.1 (.binding w.base n)) = _
      rw [here]
      exact ih fun y hy => apart y (List.mem_cons_of_mem _ hy)

/-! ## A member's row in the reading -/

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- A value the member may hold: it names no binding as the member's own that
the member has from outside. -/
theorem sound_of (h : Root → Root) {v : Held}
    (names : ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own) :
    Sound (h ∘ w.exchange own) (h ∘ w.inBase own) v := by
  refine Held.renamed_agree fun r hr => congrArg h ?_
  cases r with
  | binding a n =>
    by_cases e : a = own
    · subst e
      have home := names n hr
      by_cases b : a = w.base
      · simp [exchange, swapOwner, inBase, home, ← b]
      · simp [exchange, swapOwner, inBase, home, b]
    · by_cases e' : a = w.home own n
      · by_cases b : a = w.base
        · simp [exchange, swapOwner, inBase, ← e', ← b]
        · simp [exchange, swapOwner, inBase, ← e', b]
      · simp only [exchange, swapOwner, inBase, e, e', false_or, ite_false]
  | _ => rfl

/-- The step a running member's own row makes is, in the source's reading of
the machine, the step of the source's row in the activation that reached the
site. The activations the running members move exist, their exchanges move
different bindings, and no value held names a binding the member has from
outside as the member's own. -/
theorem sourceRow_asSource {m : Machine SourcePt} {xs ys : List (ActId × MemberAt)}
    (running : m.running = xs ++ (own, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom own y)
    (live : ∀ r, m.store.rootExists (viewNames m.running r) = m.store.rootExists r)
    (held : ∀ r v, m.store.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    {prm : RowParams} (rd : RowsAlong.ReaderFollows prm) (src : Source) (info : PosLookup) (pt : SourcePt)
    {R : StrandReach} (inOrder : R.redirect = []) :
    ResultAlong (viewNames m.running) (Sound (viewNames m.running) (viewNames (xs ++ ys) ∘ w.inBase own))
      (Refused (RowsAlong.ControlAlong (viewNames (xs ++ ys) ∘ w.inBase own)))
      (w.Ends own (RowsAlong.ControlAlong (viewNames (xs ++ ys) ∘ w.inBase own)))
      (execRow R (w.row own (sourceRowOf prm src info pt own)) m.store [])
      (execRow R (sourceRowOf prm src info pt w.base) m.asSource.store []) := by
  obtain ⟨names, still⟩ := viewNames_member apart
  have all : viewNames m.running = viewNames (xs ++ ys) ∘ w.exchange own := by rw [running, names]
  have seen : NamedAs (viewNames m.running) (Sound (viewNames m.running) (viewNames (xs ++ ys) ∘ w.inBase own))
      m.store m.asSource.store :=
    Store.named (viewNames_injective m.running) live fun r v at_ => by
      rw [all]
      exact w.sound_of own _ (held r v at_)
  rw [all] at seen ⊢
  exact w.sourceRow_run own (viewNames_rootMap _) (viewNames_injective _) still rd src info pt inOrder [] seen

end MemberAt

-- The axioms the theorems depend on, printed where they are built.
#print axioms Place.covers_renamed
#print axioms Place.overlaps_renamed
#print axioms RowsAlong.callee_run
#print axioms viewEvent_fold
#print axioms release_asSource
#print axioms refValid_asSource
#print axioms MemberAt.sourceRow_asSource

end Kernel
