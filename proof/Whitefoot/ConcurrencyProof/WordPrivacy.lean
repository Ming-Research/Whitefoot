module

public import Whitefoot.ConcurrencyProof.WordCalls
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.MemberHolders
public import Whitefoot.ReadProgram.ComponentsProof

/-! # Decision cells created below a member stay below it [PAR-1, SHARE-3]

A handle leaves a member through a declared boundary of one of its calls.
The type of that boundary leads, through parts and through the states of
the objects it holds handles of, to every cell that leaves with it. The
boundary graph follows the same types, so a member whose calls reach no
one-word cell keeps each cell it creates, and each object whose state
holds one. An atomic statement of the member would hold such an object
from outside it when the member runs in order, and it waits [WAIT-1]. -/

@[expose] public section


namespace Kernel.WordOrigins

open RootChanges HandleTypes

section Types
variable {T Q : Type} {tc : TypeCells T} {J : Judges Q} {calls : List BNode} {node : T → Nat → Prop}

theorem Leads.next {a b : BNode} (leads : Leads J calls a) (edge : b ∈ J.next a) : Leads J calls b := by
  obtain ⟨x, mem, rfl | path⟩ := leads
  · exact ⟨x, mem, .inr (.single edge)⟩
  · exact ⟨x, mem, .inr (.tail path edge)⟩

theorem start_reach {a : BNode} (mem : a ∈ calls) : a ∈ J.reach calls := by
  unfold Judges.reach
  have keep : ∀ (ns : List Nat) (xs : List BNode), a ∈ xs →
      a ∈ ns.foldl (fun seen _ =>
        seen ++ ((seen.flatMap J.next).filter fun n => !seen.contains n).eraseDups) xs := by
    intro ns
    induction ns with
    | nil => exact fun _ h => h
    | cons _ _ ih => exact fun xs h => ih _ (List.mem_append_left _ h)
  exact keep _ _ (List.mem_eraseDups.mpr mem)

theorem Leads.reached {b : BNode} (listed : ∀ x y, y ∈ J.next x → x ∈ J.nodes)
    (leads : Leads J calls b) : b ∈ J.reach calls := by
  obtain ⟨x, mem, rfl | path⟩ := leads
  · exact start_reach mem
  · exact ReadProgram.boundary_reach J calls listed mem path

theorem TypeNodes.inside (nodes : TypeNodes tc J node) {t u : T} (path : TypeReaches tc t u) :
    ∀ i, node t i → Leads J calls (.type i) → ∃ j, node u j ∧ Leads J calls (.type j) := by
  induction path with
  | refl t => exact fun i at_ leads => ⟨i, at_, leads⟩
  | step plain mem _ ih =>
    intro i at_ leads
    obtain ⟨j, next, edge⟩ := nodes.part _ i _ at_ plain mem
    exact ih j next (leads.next edge)

/-- A boundary type that leads to a one-word cell makes the calls reach
one. -/
theorem TypeNodes.reaches (nodes : TypeNodes tc J node) {t : T} (carries : CarriesWord tc t) :
    ∀ i, node t i → Leads J calls (.type i) → J.reachesWord calls = true := by
  obtain ⟨u, s, path, object⟩ := carries
  induction path with
  | part path =>
    intro i at_ leads
    obtain ⟨j, here, leads⟩ := nodes.inside path i at_ leads
    exact List.any_eq_true.mpr ⟨.type j, leads.reached nodes.listed, nodes.word _ j s here object⟩
  | state path holds ne _ ih =>
    intro i at_ leads
    obtain ⟨j, here, leads⟩ := nodes.inside path i at_ leads
    obtain ⟨l, next, edge⟩ := nodes.state _ j _ _ here holds ne
    exact ih object l next (leads.next edge)

end Types

section Containers

private theorem countP_less {α : Type} {p q : α → Bool} {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, q x = true → p x = true) → a ∈ l → p a = true → q a = false →
      l.countP q < l.countP p
  | [], _, mem, _, _ => by cases mem
  | b :: l, le, mem, yes, no => by
    have rest : l.countP q ≤ l.countP p :=
      List.countP_mono_left fun x hx => le x (List.mem_cons_of_mem _ hx)
    rw [List.countP_cons, List.countP_cons]
    by_cases eq : a = b
    · subst eq
      simp only [yes, no]
      simp
      omega
    · have less := countP_less (fun x hx => le x (List.mem_cons_of_mem _ hx))
        ((List.mem_cons.mp mem).resolve_left eq) yes no
      have head := le b List.mem_cons_self
      cases hq : q b with
      | false => simp; omega
      | true => simp [head hq]; omega

/-- A property that passes from an object to one whose state holds its
handle holds of all of its containers, and the containers are closed. -/
theorem containers {s : Store} {o : ObjId} {H : ObjId → Prop} (base : H o)
    (up : ∀ r h t u, (r, h) ∈ s.roots → objectOf r = some u → t ∈ h.handleList → H t → H u) :
    o ∈ s.handleContainers o ∧ (∀ t ∈ s.handleContainers o, H t) ∧
      ∀ r h t u, (r, h) ∈ s.roots → objectOf r = some u → t ∈ h.handleList →
        t ∈ s.handleContainers o → u ∈ s.handleContainers o := by
  let unseen : List ObjId → Root × Held → Bool := fun seen e =>
    match objectOf e.1 with
    | some u => !seen.contains u
    | none => false
  have go : ∀ (n : Nat) (seen : List ObjId), s.roots.countP (unseen seen) ≤ n → (∀ t ∈ seen, H t) →
      (∀ t ∈ seen, t ∈ Store.handleContainers.grow s seen n) ∧
      (∀ t ∈ Store.handleContainers.grow s seen n, H t) ∧
      ∀ r h t u, (r, h) ∈ s.roots → objectOf r = some u → t ∈ h.handleList →
        t ∈ Store.handleContainers.grow s seen n → u ∈ Store.handleContainers.grow s seen n := by
    intro n
    induction n with
    | zero =>
      intro seen few all
      refine ⟨fun _ h => h, all, ?_⟩
      intro r h t u root object _ _
      have none := List.countP_eq_zero.mp (Nat.le_zero.mp few) _ root
      change u ∈ seen
      simpa [unseen, object] using none
    | succ n ih =>
      intro seen few all
      obtain ⟨next, listed⟩ : ∃ next : List ObjId, next = s.roots.filterMap fun (r, h) =>
          match r with
          | .state t | .frozen t | .word t =>
            if !seen.contains t && h.handleList.any seen.contains then some t else none
          | _ => none := ⟨_, rfl⟩
      have round : Store.handleContainers.grow s seen (n + 1) =
          if next.isEmpty then seen else Store.handleContainers.grow s (next ++ seen) n := by
        rw [listed]
        rfl
      have more : ∀ u, u ∈ next ↔ ∃ r h, (r, h) ∈ s.roots ∧ objectOf r = some u ∧ u ∉ seen ∧
            ∃ t ∈ h.handleList, t ∈ seen := by
        intro u
        rw [listed]
        constructor
        · intro mem
          obtain ⟨⟨r, h⟩, root, eq⟩ := List.mem_filterMap.mp mem
          cases r with
          | binding | constant => simp at eq
          | state v | frozen v | word v =>
            dsimp only at eq
            split at eq
            · rename_i ok
              cases eq
              obtain ⟨new, some_⟩ := Bool.and_eq_true_iff.mp ok
              obtain ⟨t, has, old⟩ := List.any_eq_true.mp some_
              exact ⟨_, h, root, rfl, by simpa using new, t, has, List.contains_iff_mem.mp old⟩
            · cases eq
        · rintro ⟨r, h, root, object, new, t, has, old⟩
          refine List.mem_filterMap.mpr ⟨(r, h), root, ?_⟩
          cases r <;> cases object
          all_goals
            simp only [Option.ite_none_right_eq_some, and_true, Bool.and_eq_true, Bool.not_eq_true',
              List.any_eq_true, List.contains_iff_mem]
            exact ⟨by simpa using new, t, has, old⟩
      rw [round]
      split
      · rename_i empty
        refine ⟨fun _ h => h, all, ?_⟩
        intro r h t u root object has old
        refine Classical.byContradiction fun new => ?_
        have mem := (more u).mpr ⟨r, h, root, object, new, t, has, old⟩
        rw [List.isEmpty_iff.mp empty] at mem
        cases mem
      · rename_i some_
        obtain ⟨keep, hold, closed⟩ := ih (next ++ seen) (by
          obtain ⟨u, mem⟩ := List.exists_mem_of_ne_nil next fun nil => some_ (List.isEmpty_iff.mpr nil)
          obtain ⟨r, h, root, object, new, _⟩ := (more u).mp mem
          refine Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ few)
          refine countP_less (a := (r, h)) ?_ root ?_ ?_
          · intro e _ yes
            cases of : objectOf e.1 with
            | none => simp [unseen, of] at yes
            | some v =>
              simp only [unseen, of, Bool.not_eq_true'] at yes ⊢
              refine Bool.eq_false_iff.mpr fun old => ?_
              exact Bool.eq_false_iff.mp yes (List.contains_iff_mem.mpr
                (List.mem_append_right _ (List.contains_iff_mem.mp old)))
          · simp only [unseen, object, Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr fun old => new (List.contains_iff_mem.mp old)
          · simp only [unseen, object, Bool.not_eq_false']
            exact List.contains_iff_mem.mpr (List.mem_append_left _ mem)) (by
          intro u mem
          rcases List.mem_append.mp mem with new | old
          · obtain ⟨r, h, root, object, _, t, has, seen'⟩ := (more u).mp new
            exact up r h t u root object has (all t seen')
          · exact all u old)
        exact ⟨fun t h => keep t (List.mem_append_right _ h), hold, closed⟩
  obtain ⟨keep, hold, closed⟩ := go s.roots.length [o] List.countP_le_length
    fun t mem => List.mem_singleton.mp mem ▸ base
  exact ⟨keep o (List.mem_singleton.mpr rfl), hold, closed⟩

end Containers

variable {C P T Q : Type} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}
  {m n last : Machine P} {o t : ObjId} {J : Judges Q} {calls : List BNode} {node : T → Nat → Prop}
  {y : StrandId} {H : CreationList T}

/-- Nothing outside `y` holds a one-word cell created below it, or an object
whose state leads to one, and no strand outside it was started within a
statement on one. -/
structure Confined (tc : TypeCells T) (m : Machine P) (y : StrandId) (H : CreationList T) : Prop where
  held : ∀ t : ObjId, y <+: t.1 → Marked tc m H t ∨ m.obj? t = none → ¬ Outside m y t
  within : ∀ t : ObjId, y <+: t.1 → Marked tc m H t ∨ m.obj? t = none →
    ∀ st ∈ m.strands, ¬ y <+: st.id → t ∉ st.within

variable [Code C P] {c : C} {env : Env} {src : StepSource} {V : Views Q} {k : MemberKey}

/-- An atomic statement of member `y` is a waiting step that its view tells. -/
theorem begins_waits (rows : WaitingRowsIn c V env last) (on : StepOn c env last m n src)
    (begun : ∃ e ∈ stepEvents m n, e.kind = .atomicBegin t) (under : y <+: m.originOf src.concerns)
    (member : (y, k) ∈ m.members) : ((V k.origin k.site).member k.index).mayWait = true := by
  obtain ⟨e, mem, kind⟩ := begun
  obtain ⟨_, low, hit⟩ := HandleOrder.step_index mem
  obtain ⟨s, x, before, rfl, look, here, _⟩ := HandleOrder.origin (o := t) on.before on.step low hit
    (by simp [kind, EvKind.usesObject, EvKind.objectUse])
  have from_ := here.src
  rw [kind] at from_
  cases from_ with
  | idle no => have bad := no t; simp [EvKind.usesObject, EvKind.objectUse] at bad
  | begin ran _ _ =>
    refine rows m x _ _ _ _ _ y k ⟨on.before, .step _ _ _ _ on.step on.after⟩
      (List.mem_of_find?_eq_some look) ran.mode ran.owes ran.frames ran.row rfl member ?_
    have eq : m.originOf s = x.origin := by
      simp [Machine.originOf, look]
    rw [show StepSource.concerns (.strand s) = s from rfl, eq] at under
    simpa only [Strand.origin, ran.frames] using under

/-- A mark at the successor of a step is there before it, unless the step
created the object. -/
theorem marked_before {G : CreationList T} (types : CreationTypesAt m H) (after : CreationTypesAt n G)
    (path : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (grows : G = H ∨ ∃ o k s, m.obj? o = none ∧ G = (o, k, s) :: H)
    (mark : Marked tc n G t ∨ n.obj? t = none) : Marked tc m H t ∨ m.obj? t = none := by
  cases found : m.obj? t with
  | none => exact .inr rfl
  | some ob =>
    left
    rcases mark with (⟨z, also, word⟩ | ⟨k, s, mem, ne, carries⟩) | gone
    · left
      have life := (OtherStep.Inv.step (OtherStep.Inv.path path (OtherStep.Inv.start c)) step).life t
      rw [found, also] at life
      exact ⟨ob, found, life.1.symm.trans word⟩
    · right
      rcases grows with rfl | ⟨o, k', s', fresh, rfl⟩
      · exact ⟨k, s, mem, ne, carries⟩
      rcases List.mem_cons.mp mem with eq | old
      · cases eq
        rw [found] at fresh
        cases fresh
      · exact ⟨k, s, old, ne, carries⟩
    · exact absurd gone (OwnedCleanup.kept_some path step (by rw [found]; simp))

theorem Exports.held {track : Machine P → CreationList T → Prop}
    (X : Exports c env last y k tc track J calls node) (nodes : TypeNodes tc J node)
    (silent : J.reachesWord calls = false) (rows : WaitingRowsIn c V env last)
    (still : ((V k.origin k.site).member k.index).mayWait = false)
    (on : StepOn c env last m n src) {G : CreationList T} (tracked : track n G)
    (types : CreationTypesAt n G) (under : y <+: t.1) (was : ¬ Outside m y t)
    (mark : Marked tc n G t ∨ n.obj? t = none) : ¬ Outside n y t := by
  rintro (stored | ⟨s, held, out⟩)
  · obtain ⟨b, i, u, ⟨k', s⟩, at_, leads, path, object, listed⟩ :=
      X.leaves m n src on t under was stored G tracked types
    obtain ⟨z, found, kind⟩ := types.kinds t k' s listed
    have carries : CarriesWord tc b := by
      rcases mark with (⟨z', also, word⟩ | ⟨k₀, s₀, mem, ne, w, s', path', cell⟩) | gone
      · cases Option.some.inj (found.symm.trans also)
        obtain rfl : k' = .word := kind.symm.trans word
        exact ⟨u, s, .part path, object⟩
      · cases types.once t _ _ listed mem
        exact ⟨w, s', .state path object ne path', cell⟩
      · rw [found] at gone
        cases gone
    rw [nodes.reaches carries i at_ leads] at silent
    cases silent
  · rcases HandleSteps.statements_gain on.before on.step held with old | ⟨_, begun⟩
    · exact was (.inr ⟨s, old, out⟩)
    obtain ⟨origin, member⟩ := X.begins m n src on t under was begun
    rw [begins_waits rows on begun origin member] at still
    cases still

/-- A strand started within a statement on `t` was started below a strand
that holds `t`. -/
private theorem born_within {x X st : Strand P} {s : StrandId} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (look : m.strand? s = some x) (next : n.strand? s = some X)
    (same : HeldLive.Same x X) (born : HeldLive.Born x X st) (mem : t ∈ st.within) :
    ∃ z, n.heldAt t (.statement z) = true ∧ z <+: st.id := by
  cases member : st.member with
  | false =>
    rw [born.outer member] at mem
    cases mem
  | true =>
    obtain ⟨_, unfinished, _, _, within, _⟩ := born.starter member
    rw [within] at mem
    have after := reach.tail step
    obtain ⟨z, hz, holds, pre⟩ := (Invariants.Tree.reached after).holder _ X (Nat.lt_succ_self _)
      (List.mem_of_find?_eq_some next) unfinished t mem
    refine ⟨z.id, HandleSteps.statement_iff.mpr
      ⟨z, strand?_of_nodup (strandIds_nodup after) hz, .inl holds⟩, ?_⟩
    have above : x.id <+: x.origin := by
      unfold Strand.origin
      split
      · rename_i f _ frames
        exact (((Launch.reachedValid reach).strands x (List.mem_of_find?_eq_some look)).2 f
          (by rw [frames]; exact List.mem_cons_self)).2
      · exact Ordinary.prefixSelf _
    obtain ⟨_, id⟩ := born.child
    rw [same.id] at pre
    rw [id]
    exact ov_prefix_trans (ov_prefix_trans pre above) ⟨_, rfl⟩

/-- No handle is under a member at the start. -/
theorem confined_start (made : HandlesNotMade c env last) (path : Reaches c env (Machine.start c) last)
    (ne : y ≠ []) (H : CreationList T) : Confined tc (Machine.start c : Machine P) y H := by
  have none_ : ∀ t : ObjId, y <+: t.1 → (Machine.start c : Machine P).obj? t = none := by
    intro t under
    refine Classical.byContradiction fun there => ?_
    obtain ⟨e, mem, _, org⟩ := Machine.start_created there
    rw [← org, (Machine.start_event mem).2.1] at under
    exact ne (List.prefix_nil.mp under)
  have one : ∀ st ∈ (Machine.start c : Machine P).strands, st.within = [] ∧ st.holding = [] ∧
      st.mode = .run ∧ st.result = none := by
    intro st mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · rintro t under _ ((⟨p, held, _⟩ | ⟨st, mem, _, v, result, _⟩ | ⟨_, hs, ended, _⟩) | ⟨s, held, _⟩)
    · have leaf : HandleLeaves.Leaf (Machine.start c : Machine P).store t p := by
        unfold HandleLeaves.Leaf
        exact of_decide_eq_true held
      exact (OwnedCleanup.recorded_passed made _ ⟨.refl _, path⟩).store.held t leaf.held (none_ t under)
    · rw [(one st mem).2.2.2] at result
      cases result
    · cases ended
    · obtain ⟨st, look, holds⟩ := HandleSteps.statement_iff.mp held
      obtain ⟨_, holding, mode, _⟩ := one st (List.mem_of_find?_eq_some look)
      rcases holds with holds | begun
      · rw [holding] at holds
        cases holds
      · rw [mode] at begun
        cases begun
  · intro t _ _ st mem _
    rw [(one st mem).1]
    exact List.not_mem_nil

/-- The confinement of a silent member's cells persists along the run,
with the types of the creations at that cut. -/
theorem Exports.confined {track : Machine P → CreationList T → Prop} {initial : CreationList T}
    (R : Registry c env last tc rootTy track initial) (made : HandlesNotMade c env last)
    (X : Exports c env last y k tc track J calls node) (nodes : TypeNodes tc J node)
    (silent : J.reachesWord calls = false) (rows : WaitingRowsIn c V env last)
    (still : ((V k.origin k.site).member k.index).mayWait = false) (ne : y ≠ [])
    (path : PassesThrough c env last m) :
    ∃ H, track m H ∧ CreationTypesAt m H ∧ Confined tc m y H := by
  refine SerialJoins.along (last := last)
    (I := fun u => ∃ H, track u H ∧ CreationTypesAt u H ∧ Confined tc u y H) ?_ path.1 (.refl _)
    ⟨initial, R.history.first, R.first,
      confined_start made (Lineage.append path.1 path.2) ne initial⟩ path.2
  rintro u v s before step after ⟨H, recorded, types, conf⟩
  have on : StepOn c env last u v s := ⟨before, step, after⟩
  obtain ⟨G, tracked, listed, grows⟩ : ∃ G, track v G ∧ CreationTypesAt v G ∧
      (G = H ∨ ∃ o k s, u.obj? o = none ∧ G = (o, k, s) :: H) := by
    have kept := types.kept before step
    rcases R.history.next u v s before step after H recorded types with same | ⟨o, k, w, fresh, kind, new⟩
    · exact ⟨H, same, kept, .inl rfl⟩
    have absent : ∀ a, (o, a) ∉ H := by
      rintro ⟨q, b⟩ mem
      obtain ⟨_, found, _⟩ := types.kinds o q b mem
      rw [fresh] at found
      cases found
    refine ⟨_, new, ⟨?_, ?_⟩, .inr ⟨o, k, w, fresh, rfl⟩⟩
    · intro x a b left right
      rcases List.mem_cons.mp left with eq | old
      · cases eq
        rcases List.mem_cons.mp right with eq | old
        · cases eq
          rfl
        · exact (absent _ old).elim
      · rcases List.mem_cons.mp right with eq | other
        · cases eq
          exact (absent _ old).elim
        · exact kept.once x a b old other
    · intro x q b mem
      rcases List.mem_cons.mp mem with eq | old
      · cases eq
        exact kind
      · exact kept.kinds x q b old
  have held : ∀ t : ObjId, y <+: t.1 → Marked tc v G t ∨ v.obj? t = none → ¬ Outside v y t :=
    fun t under mark => X.held nodes silent rows still on tracked listed under
      (conf.held t under (marked_before types listed before step grows mark)) mark
  refine ⟨G, tracked, listed, held, ?_⟩
  intro t under mark st mem out has
  have old := conf.within t under (marked_before types listed before step grows mark)
  rcases HeldLive.stepRecords step with ⟨x, X', look, _, next, follows, all⟩ | same
  · rcases all st mem with was | rfl | born
    · exact old st was out has
    · rw [follows.same.within] at has
      rw [follows.same.id] at out
      exact old x (List.mem_of_find?_eq_some look) out has
    · obtain ⟨z, holds, pre⟩ := born_within before step look next follows.same born.toBorn has
      exact held t under mark (.inr ⟨z, holds, fun above => out (ov_prefix_trans above pre)⟩)
  · exact old st (same ▸ mem) out has

/-- Every object that leads to a cell of the member is private to it. -/
theorem Confined.private (conf : Confined tc m y H) (reach : Reaches c env (Machine.start c) m)
    (types : CreationTypesAt m H) (roots : HandleOrigin.RootEvidence tc rootTy m H)
    (states : StatesTyped rootTy m H) (word : KindIs m o .word) (under : y <+: o.1) :
    m.privateWord y (.word o) = true := by
  have nodup := (reachableWellFormed C P c env m reach).2.1
  have inside : ∀ (r : Root) (h : Held) (t : ObjId), (r, h) ∈ m.store.roots → t ∈ h.handleList →
      y <+: t.1 → Marked tc m H t → OwnRoot y r := by
    intro r h t root has below mark
    have get : m.store.get? ⟨r, []⟩ = some h := Store.root?_of_mem nodup root
    obtain ⟨q, cover, held⟩ := HandlePlaces.handle_place get has
    have same : r = q.root := (ov_covers_iff.mp cover).1.symm
    refine Classical.byContradiction fun out => ?_
    exact conf.held t below (.inl mark) (.inl (.inl ⟨q, held, same ▸ out⟩))
  obtain ⟨own, all, closed⟩ := containers (s := m.store) (o := o)
    (H := fun t => y <+: t.1 ∧ Marked tc m H t) ⟨under, .inl word⟩ (by
      rintro r h t u root object has ⟨below, mark⟩
      have owned := inside r h t root has below mark
      have get : m.store.root? r = some h := Store.root?_of_mem nodup root
      refine ⟨?_, ?_⟩
      · cases r <;> cases object
        all_goals exact List.isPrefixOf_iff_prefix.mp owned
      obtain ⟨k, s, w, listed, ne, decl, rfl⟩ := states r u h object get (List.ne_nil_of_mem has)
      refine .inr ⟨k, s, listed, ne, ?_⟩
      obtain ⟨q, cover, held⟩ := HandlePlaces.handle_place (p := ⟨r, []⟩) get has
      obtain ⟨same, _⟩ := ov_covers_iff.mp cover
      have leaf : m.store.get? q = some (.owned (.handle t)) := of_decide_eq_true held
      obtain ⟨w', stored, atLeaf⟩ := rel_get?_owned (s := m.store) (r := q.root) (path := q.path) leaf
      have eq : r = q.root := same.symm
      rw [← eq] at stored
      cases Option.some.inj (stored.symm.trans get)
      rcases roots r s w decl get with empty | ⟨objects, good, holes, shape⟩
      · exact (bare_of_handles empty _ _ atLeaf).elim
      obtain ⟨a, ty, handle⟩ := shape.path get atLeaf
      have path := SourceHandles.reaches _ _ _ _ _ (Nat.le_refl _) ty
      obtain ⟨⟨k', s'⟩, object'⟩ := objects a path handle
      have here := good.root get t (k', s') (mem_typed.mpr ⟨_, _, atLeaf, ty, handle, object'⟩)
      obtain ⟨z, found, kind⟩ := types.kinds t k' s' here
      rcases mark with ⟨z', also, word'⟩ | ⟨k₀, s₀, mem, ne₀, x, s₁, carries, cell⟩
      · cases Option.some.inj (found.symm.trans also)
        obtain rfl : k' = .word := kind.symm.trans word'
        exact ⟨a, s', .part path, object'⟩
      · cases types.once t _ _ here mem
        exact ⟨x, s₁, .state path object' ne₀ carries, cell⟩)
  have isWord : (m.obj? o).any (·.kind == .word) = true := by
    obtain ⟨ob, found, kind⟩ := word
    simp [found, kind]
  simp only [Machine.privateWord, isWord, List.contains_iff_mem.mpr own, Bool.true_and]
  refine List.all_eq_true.mpr fun t mem => ?_
  obtain ⟨below, mark⟩ := all t mem
  have free := conf.held t below (.inl mark)
  have untold := conf.within t below (.inl mark)
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨List.isPrefixOf_iff_prefix.mpr below, List.all_eq_true.mpr ?_⟩, List.all_eq_true.mpr ?_⟩, ?_⟩
  · rintro ⟨r, h⟩ root
    cases has : h.handleList.contains t with
    | false => rfl
    | true =>
      have has := List.contains_iff_mem.mp has
      have owned := inside r h t root has below mark
      cases r with
      | binding => exact owned
      | constant => cases owned
      | state u | frozen u | word u => exact List.contains_iff_mem.mpr (closed _ h t u root rfl has mem)
  · intro st hst
    change (y.isPrefixOf st.id || !(st.reach.holding.contains t || st.mode.begun t ||
      st.result.any fun h => h.handleList.contains t)) = true
    cases pre : y.isPrefixOf st.id with
    | true => rfl
    | false =>
      have out : ¬ y <+: st.id := fun h => Bool.eq_false_iff.mp pre (List.isPrefixOf_iff_prefix.mpr h)
      have look := strand?_of_nodup (strandIds_nodup reach) hst
      have states' : ¬ HeldLive.Holds st t := fun h =>
        free (.inr ⟨st.id, HandleSteps.statement_iff.mpr ⟨st, look, h⟩, out⟩)
      have a : st.reach.holding.contains t = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        have h := List.contains_iff_mem.mp h
        unfold Strand.reach at h
        split at h
        · exact untold st hst out h
        · exact states' (.inl h)
      have b : st.mode.begun t = false := Bool.eq_false_iff.mpr fun h => states' (.inr h)
      have d : (st.result.any fun h => h.handleList.contains t) = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        obtain ⟨v, result, has⟩ := (Option.any_eq_true _ _).mp h
        exact free (.inl (.inr (.inl ⟨st, hst, out, v, result, List.contains_iff_mem.mp has⟩)))
      rw [a, b, d]
      rfl
  · cases host : m.endedByHost with
    | true => rfl
    | false =>
      have a : (m.ended.any fun hs => (hs.flatMap Held.handleList).contains t) = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        obtain ⟨hs, ended, has⟩ := (Option.any_eq_true _ _).mp h
        exact free (.inl (.inr (.inr ⟨host, hs, ended, List.contains_iff_mem.mp has⟩)))
      rw [a]
      rfl

/-- A member's strand is numbered below the frame that launched it. -/
theorem member_nonempty (reach : Reaches c env (Machine.start c) m) (member : (y, k) ∈ m.members) : y ≠ [] := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => ∀ y k, (y, k) ∈ m.members → y ≠ []) (fun _ _ mem => absurd mem List.not_mem_nil)
    ?_ reach y k member
  intro m n src _ old step y k mem
  rcases LaunchViews.stepAt_launches step with ⟨_, _, same⟩ | ⟨st, g, _, _, _, rfl, site, _⟩
  · exact old y k (same ▸ mem)
  have taken : stepBy c env m st.id = some n := step
  rcases CallProof.members_after_launch site taken mem with was | ⟨i, _, id_, _⟩
  · exact old y k was
  · rw [id_]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

theorem privateCreations {track : Machine P → CreationList T → Prop} {initial : CreationList T}
    (R : Registry c env last tc rootTy track initial) (made : HandlesNotMade c env last)
    (nodes : TypeNodes tc J node) (rows : WaitingRowsIn c V env last)
    (exports : MembersExport c env last tc track J V node) (path : PassesThrough c env last m) :
    PrivateCreations J V m := by
  intro y k member silent o word under
  have present : m.obj? o ≠ none := by
    obtain ⟨_, get, _⟩ := word
    simp [get]
  obtain ⟨still, X⟩ := exports y k (ObjectPlaces.keyOfObject path.1 path.2 member under present) silent
  obtain ⟨H, tracked, types, conf⟩ :=
    X.confined R made nodes silent rows still (member_nonempty path.1 member) path
  obtain ⟨roots, states⟩ := R.roots m path H tracked types
  exact conf.private path.1 types roots states word under

/-- Word access is told at each cut of an execution: the operands by
`Regions`, the creations by the types that leave each member. -/
theorem wordCalls {track : Machine P → CreationList T → Prop} {initial : CreationList T}
    (history : History c env last tc rootTy) (regions : Regions c env J V last tc rootTy)
    (R : Registry c env last tc rootTy track initial) (nodes : TypeNodes tc J node)
    (rows : WaitingRowsIn c V env last) (exports : MembersExport c env last tc track J V node)
    (path : PassesThrough c env last m) : wordCallsIn J V m = true :=
  calls_of_private history regions path (privateCreations R history.made nodes rows exports path)

/-- Word calls are told at each cut up to the end of one step from a
machine with no race. The handles are counted at the machines before that
end, so a proof by induction on the steps can use this to reach it. -/
theorem WordInputs.atEdge {T Q : Type} {code : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} {tc : TypeCells T} (I : WordInputs code env J views tc)
    {m n : Machine SourcePt} {src : StepSource} (past : Reaches code env (Machine.start code) m)
    (free : ¬ Race m.trace) (step : stepAt code env m src = some n) (places : RowsStayLocalIn code env n)
    (counted : ∀ u v s, StepOn code env n u v s → HandlesCountedIn u)
    (rows : WaitingRowsIn code (viewsAt code views n) env n) :
    ∀ u, PassesThrough code env n u → wordCallsIn J (viewsAt code views n) u = true := by
  obtain ⟨_, _, _, _, nodes, R, history, regions, exports⟩ := I.historyAt past free step places counted
  exact fun u path => wordCalls history regions R nodes rows exports path

/-- Word calls are told without the write typing and without the local
facts of the member simulation. -/
theorem WordInputs.words {T Q : Type} {code : Started SiteCode} {env : Env} {J : Judges Q}
    {views : SourcePt → SiteView Q} {tc : TypeCells T} (I : WordInputs code env J views tc)
    (places : RowsNameTheirPlaces (P := SourcePt) code env)
    (counted : HandlesAreCounted (P := SourcePt) code env)
    (rows : MembersWaitAsTold code env views) : WordCallsAreTold code env J views :=
  fun m n src past free step => I.atEdge past free step (places m n src past free step)
    (fun u _ _ on => counted m n src past free step u ⟨on.before, .step _ _ _ _ on.step on.after⟩)
    (rows m n src past free step)

#print axioms WordInputs.atEdge
#print axioms WordInputs.words
#print axioms privateCreations
#print axioms wordCalls

end Kernel.WordOrigins
