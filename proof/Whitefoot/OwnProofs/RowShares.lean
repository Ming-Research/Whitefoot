module

public import Whitefoot.OwnProofs.RowPop
public import Whitefoot.OwnProofs.RowEntryHolder
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.RowEntries
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.OwnProofs.WalkOrder

/-!
# Part L4, block D, part 5c4e. The node induction

The witnesses of a frame's reference variables are carried along a row's
accesses in order, under the map of target identities the frame had on entry.
At each event boundary every valid holder has a witness. Within an event the
access theorems (`RowEditShares`, `RowPopShares`) carry each holder that is
valid before the event, that the event writes no reference to and that has the
judgment's answers at the accesses so far (`Passes`); the binding theorem
(`RowBindingShares`) gives each holder the event binds. The selection of each
access's own location that `RowEditShares` takes is proved from the witnesses
carried to the access (`select_at`). An atomic begin's binder write keeps
every other witness and gives the binder its own (`begin_obligations`). The
three statements `RowBoundaryWitnesses`, `RowKeepsSharing` and
`RowCoversApart` follow at the boundaries, at the row's end and at an access
at a cover.
-/

@[expose] public section


namespace Kernel.RowShares

variable {kw : ReadWidths}

/-! ## Witnesses and shared targets -/

section Bridges
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s : Store}
  {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty}

/-- Each valid holder of a state whose targets are shared has a witness, or its
reference is into a frozen value. -/
theorem witness_of_shared (shared : targetsShared tc val s rt b act G a = true)
    {h : Holder Ty} (member : h ∈ a.holders) (valid : h.invalid = none) :
    HeldFrozen s act b h ∨ ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h := by
  have hit := List.all_eq_true.mp shared h member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases stored : s.root? (.binding act h.name) with
  | none => simp [stored] at hit
  | some held =>
    cases targets : held.targets with
    | none => simp [stored, targets] at hit
    | some ts =>
      simp only [stored, targets, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hit
      rcases hit with frozen | ⟨qualified, l, member, ⟨holds, typed⟩, below⟩
      · exact .inl ⟨held, stored, frozen⟩
      exact .inr ⟨⟨held, ts, l⟩, ⟨stored, targets, member, holds, qualified, typed⟩, below⟩

/-- A witness for each valid holder whose reference is into no frozen value gives
the shared targets. -/
theorem shared_of_witnesses
    (all : ∀ h ∈ a.holders, h.invalid = none →
      HeldFrozen s act b h ∨ ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h) :
    targetsShared tc val s rt b act G a = true := by
  apply List.all_eq_true.mpr
  intro h member
  cases hv : h.invalid with
  | some _ => simp
  | none =>
    rcases all h member hv with ⟨held, stored, inside, ref⟩ | ⟨w, ⟨root, places, loc, holds, qual, typed⟩, below⟩
    · cases held with
      | owned => cases inside
      | ref q ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
      | range q es ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
    simp only [Option.isSome_none, Bool.false_or, root, places, qual, Bool.true_and]
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    exact List.any_eq_true.mpr ⟨w.loc, loc, by simp only [holds, typed, below, Bool.true_and]⟩

end Bridges

/-! ## The stack's root types

`stackRootTy` reads the store only to find, for an object's state, the
binder of an atomic statement that holds a reference to it. A put below a
root finds an owned value there and leaves one, so it changes no such test,
and a put of a whole root changes only the tests of that root. -/

section RootTypes
variable {P Ty : Type} [DecidableEq Ty]

/-- A put changes its root alone, and below that root it finds an owned value
and leaves one. -/
theorem put_shape {s t : Store} {p : Place} {v : Option Held} (hp : s.put p v = some t) :
    ∃ w, t = s.setRoot p.root w ∧
      (p.path ≠ [] → (∃ v0, s.root? p.root = some (.owned v0)) ∧ ∃ v1, w = some (.owned v1)) := by
  obtain ⟨root, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at hp
    exact ⟨v, (Option.some.inj hp).symm, fun h => (h rfl).elim⟩
  | cons i path =>
    cases hs : s.root? root with
    | none => simp [Store.put, hs] at hp
    | some held =>
      cases held with
      | owned v0 =>
        cases v with
        | none =>
          cases hv : v0.setAt (i :: path) none with
          | none => simp [Store.put, hs, hv] at hp
          | some v1 =>
            simp [Store.put, hs, hv] at hp
            subst hp
            exact ⟨some (.owned v1), rfl, fun _ => ⟨⟨v0, rfl⟩, v1, rfl⟩⟩
        | some x =>
          cases x with
          | owned x =>
            cases hv : v0.setAt (i :: path) (some x) with
            | none => simp [Store.put, hs, hv] at hp
            | some v1 =>
              simp [Store.put, hs, hv] at hp
              subst hp
              exact ⟨some (.owned v1), rfl, fun _ => ⟨⟨v0, rfl⟩, v1, rfl⟩⟩
          | _ => simp [Store.put, hs] at hp
      | _ => simp [Store.put, hs] at hp

private theorem ref_test {s t : Store} {p : Place} {v : Option Held} (hp : s.put p v = some t)
    (r : Root) (q : Place) (apart : p.path = [] → p.root ≠ r) :
    (t.root? r == some (.ref q)) = (s.root? r == some (.ref q)) := by
  obtain ⟨w, ht, below⟩ := put_shape hp
  subst ht
  by_cases same : p.root = r
  · subst same
    obtain ⟨⟨v0, h0⟩, v1, rfl⟩ := below (fun empty => apart empty rfl)
    rw [Store.root?_setRoot_self, h0]
    all_goals first | rfl | simp
  · rw [Store.root?_setRoot_other s w (Ne.symm same)]

private theorem findSome_eq {α β : Type} {f g : α → Option β} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, same x (List.mem_cons.mpr (.inl rfl)),
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

private theorem find_eq {α : Type} {f g : α → Bool} (xs : List α)
    (same : ∀ x ∈ xs, f x = g x) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, same x (List.mem_cons.mpr (.inl rfl)),
      ih (fun y hm => same y (List.mem_cons_of_mem _ hm))]

omit [DecidableEq Ty] in
/-- A put keeps the declared types of the stack's roots unless it writes a
whole binding of an atomic statement of a frame. -/
theorem stackRootTy_put {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {frames : List (Frame P)}
    {s t : Store} {p : Place} {v : Option Held} (hp : s.put p v = some t)
    (apart : p.path = [] → ∀ g ∈ frames, ∀ b, ((nodeOf g.point).bind fun (fn, _) => prog[fn]?) = some b →
      ∀ n ∈ b.atomicBinders, p.root ≠ .binding g.act n) :
    stackRootTy prog nodeOf frames t = stackRootTy prog nodeOf frames s := by
  funext r
  cases r <;> try rfl
  case state o =>
    unfold stackRootTy
    apply findSome_eq
    intro g hg
    try dsimp only
    cases hb : (nodeOf g.point).bind fun (fn, _) => prog[fn]? with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      congr 1
      apply find_eq
      intro n atomic
      exact ref_test hp _ _ (fun empty => apart empty g hg b hb n atomic)

/-- An access that is not a read leaves the store as it was or puts at its place. -/
private theorem advance_put {r : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (step : RowAdvance r row s a added next t) (nr : a.kind ≠ .read) :
    t = s ∨ ∃ v, s.put a.place v = some t := by
  cases step with
  | read ha =>
    exfalso
    apply nr
    rw [ha]
  | consume _ _ _ hp => exact .inr ⟨none, hp⟩
  | write _ _ hp => exact .inr ⟨_, hp⟩
  | claim _ _ _ _ hp =>
    split at hp
    · exact .inl (Option.some.inj hp).symm
    · exact .inr ⟨_, hp⟩

end RootTypes

section Stack
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem ordered_pairwise {store : Store} :
    ∀ frames : List (Frame P), StackOrdered store frames → frames.Pairwise (fun g g' => g'.act ≠ g.act)
  | [], _ => List.Pairwise.nil
  | f :: rest, order => by
    refine List.Pairwise.cons ?_ (ordered_pairwise (store := store) rest ?_)
    · intro g hg
      have outside := order [] f rest rfl
      have older := List.all_eq_true.mp (Bool.and_eq_true_iff.mp outside).2 g hg
      simpa using (Bool.and_eq_true_iff.mp older).1
    · intro younger g older eq
      exact order (f :: younger) g older (by simp [eq])

private theorem pairwise_unique {frames : List (Frame P)}
    (pw : frames.Pairwise (fun g g' => g'.act ≠ g.act)) :
    ∀ g ∈ frames, ∀ g' ∈ frames, g.act = g'.act → g = g' := by
  induction pw with
  | nil => intro g hg; cases hg
  | @cons f rest head _ ih =>
    intro g hg g' hg' same
    rcases List.mem_cons.mp hg with first | later
    · rcases List.mem_cons.mp hg' with first' | later'
      · exact first.trans first'.symm
      · subst first
        exact absurd same.symm (head g' later')
    · rcases List.mem_cons.mp hg' with first' | later'
      · subst first'
        exact absurd same (head g later)
      · exact ih g later g' later' same

/-- Two frames of the running strand's stack with one activation are one
frame [EXEC-2]. -/
theorem frames_unique (d : RowRun C P Ty) :
    ∀ g ∈ d.st.frames, ∀ g' ∈ d.st.frames, g.act = g'.act → g = g' :=
  pairwise_unique (ordered_pairwise _
    ((waitingStackOrder C P Ty d.R d.m d.reached).1 d.st (List.mem_of_find?_eq_some d.running.2.2.1)))

theorem frame_mem (d : RowRun C P Ty) : d.f ∈ d.st.frames := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  rw [frames]
  simp

theorem frame_body (d : RowRun C P Ty) :
    ((d.R.nodeOf d.f.point).bind fun (fn, _) => d.R.prog[fn]?) = some d.b := by
  simp [d.point, d.body]

private theorem frame_body_eq (d : RowRun C P Ty) {b : Body Ty}
    (hb : ((d.R.nodeOf d.f.point).bind fun (fn, _) => d.R.prog[fn]?) = some b) : b = d.b :=
  Option.some.inj (hb.symm.trans (frame_body d))

/-- The binders of an atomic statement of any function of the program are
reference variables. -/
private theorem binder_ref (d : RowRun C P Ty) {fn : Nat} {b : Body Ty} (hb : d.R.prog[fn]? = some b)
    {x : String} (hx : x ∈ b.atomicBinders) : ∃ t, b.decl? x = some (t, .ref) := by
  obtain ⟨node, hn, ev, hev, begun⟩ := Body.mem_atomicBinders.mp hx
  obtain ⟨_, _, _, _, rfl, named⟩ := Ev.begin_of_begun begun
  obtain ⟨t, _, decl, _⟩ := Ev.begun_typed (callsTyped_at d.reached.1.2.2.2.1 hb hn hev).1 named
  exact ⟨t, decl⟩

/-- A binding of a frame that an atomic statement of the frame's function
binds has no declared type as a root. -/
private theorem typed_binder (d : RowRun C P Ty) {s : Store} {g : Frame P} {b : Body Ty} {n : String}
    {t : Ty} (hg : g ∈ d.st.frames)
    (hb : ((d.R.nodeOf g.point).bind fun (fn, _) => d.R.prog[fn]?) = some b) (hn : n ∈ b.atomicBinders)
    (typed : d.R.rootTy d.st.frames s (.binding g.act n) = some t) : False := by
  obtain ⟨fn, j, hnode, hprog⟩ : ∃ fn j, d.R.nodeOf g.point = some (fn, j) ∧ d.R.prog[fn]? = some b := by
    cases hp : d.R.nodeOf g.point with
    | none => simp [hp] at hb
    | some pt =>
      obtain ⟨fn, j⟩ := pt
      exact ⟨fn, j, rfl, by simpa [hp] using hb⟩
  obtain ⟨t', decl⟩ := binder_ref d hprog hn
  simp only [SeqRun.rootTy, stackRootTy] at typed
  cases hf : d.st.frames.find? (·.act == g.act) with
  | none =>
    have away := List.find?_eq_none.mp hf g hg
    simp at away
  | some h =>
    have hact : h.act = g.act := by simpa using List.find?_some hf
    obtain rfl := frames_unique d h (List.mem_of_find?_eq_some hf) g hg hact
    simp [hf, hnode, hprog, decl] at typed

/-- A typed address that is a whole root is no binder of an atomic statement
of any frame. -/
theorem typed_apart (d : RowRun C P Ty) {s : Store} {q : Place} {t : Ty}
    (typed : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q = some t) :
    q.path = [] → ∀ g ∈ d.st.frames, ∀ b, ((d.R.nodeOf g.point).bind fun (fn, _) => d.R.prog[fn]?) = some b →
      ∀ n ∈ b.atomicBinders, q.root ≠ .binding g.act n := by
  intro _ g hg b hb n hn eq
  unfold RowEdit.addressTy at typed
  rw [eq] at typed
  cases hr : d.R.rootTy d.st.frames s (.binding g.act n) with
  | none => simp [hr] at typed
  | some _ => exact typed_binder d hg hb hn hr

/-- An access that is not a read keeps the stack's root types unless it
writes a whole binder of an atomic statement. -/
theorem roots_kept (d : RowRun C P Ty) {x : RowAccess d} (nr : x.access.kind ≠ .read)
    (apart : x.access.place.path = [] → ∀ g ∈ d.st.frames, ∀ b,
      ((d.R.nodeOf g.point).bind fun (fn, _) => d.R.prog[fn]?) = some b →
      ∀ n ∈ b.atomicBinders, x.access.place.root ≠ .binding g.act n) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before := by
  rcases advance_put x.advance nr with same | ⟨v, put⟩
  · rw [same]
  · exact stackRootTy_put put apart

/-- An access that is not a read, at a typed address or at a whole binding an
event other than a begin writes, keeps the stack's root types: its place is no
binder of an atomic statement. -/
private theorem placed_roots_run {d : RowRun C P Ty} {x : RowAccess d} (nr : x.access.kind ≠ .read)
    {e : Ev Ty} (mem : e ∈ d.node.evs) (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard)
    (place : (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before)
        x.access.place = some t) ∨
      ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before := by
  apply roots_kept d nr
  rcases place with ⟨t, typed⟩ | ⟨y0, place, write⟩
  · exact typed_apart d typed
  · intro _ g hg b hb n hn eq
    rw [place] at eq
    have same : Root.binding d.f.act y0 = Root.binding g.act n := eq
    obtain ⟨act, name⟩ := Root.binding.inj same
    obtain rfl := frames_unique d d.f (frame_mem d) g hg act
    obtain rfl := frame_body_eq d hb
    exact RowEditAccess.binding_write_apart_run (d := d) mem notBegin write n hn name

theorem placed_roots {d : RowInput C P Ty} {x : RowAccess d.toRowRun} (nr : x.access.kind ≠ .read)
    {e : Ev Ty} (mem : e ∈ d.node.evs) (notBegin : ∀ y p guard, e ≠ .atomicBegin y p guard)
    (place : (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before)
        x.access.place = some t) ∨
      ∃ y0, x.access.place = Place.binding d.f.act y0 ∧ RowEditEvents.BindingWrite d.b e y0) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
  placed_roots_run nr mem notBegin place

/-- A write or a consumption of a whole untyped root that no reference is read
from keeps every selection whose known path takes no referent step: each place
the selection holds is typed from its root, so none lies under that one
(`untyped_root_apart`). Where the root types stay, it keeps the witness too. -/
theorem untyped_keeps {d : RowInput C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty} {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h)
    (hd : .deref ∉ w.loc.known.steps) (wf : rangesWellFormed x.before = true) (whole : x.access.place.path = [])
    (untyped : d.R.rootTy d.st.frames x.before x.access.place.root = none)
    (binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access) :
    x.KeepsPath h w ∧ ∀ G, w.loc.suffixResolved →
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h →
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.before) d.b h := by
  obtain ⟨typedT, typedB⟩ := RowEditAccess.targets_typed (h := h) known.2.1 known.2.2.2.2.1
  have apart := RowEditAccess.untyped_root_apart (w := w) (a := x.access.place)
    (tc := d.R.tc) (s := x.before) (rt := d.R.rootTy d.st.frames x.before) untyped typedT typedB
  have proper : ∀ q ∈ w.targets, machineRel.properPrefix x.access.place q = false :=
    fun q hq => (apart.1 q hq).1
  have tests : keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true := by
    cases hk : x.access.kind with
    | read => exact RowEditAccess.keeps_read hk _ _ _
    | write => exact RowEditAccess.keeps_write (.inl hk) w _ _ proper apart.2
    | consume =>
      cases hm : x.access.updateTarget with
      | true => exact RowEditAccess.keeps_write (.inr ⟨hk, hm⟩) w _ _ proper apart.2
      | false => exact RowEditAccess.keeps_consume hk hm w _ _ (fun q hq => (apart.1 q hq).2) apart.2
  have step := RowEdit.rowEditWalk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames x.before) d.b d.f.act d.strand
    (d.m.originOf d.strand) d.st.reach x.row x.next x.before x.after x.access x.added h w
    (RowEditAccess.lawful d) wf x.advance hd binds tests (RowEdit.known_outside known fun _ => rfl)
  exact ⟨⟨tests, (step.1 known (.inr (.inl whole))).1, RowEditClass.slot_words_kept (.inr (.inl whole)) proper apart.2⟩,
    fun G suffix witness => (step.2 G witness suffix (.inr (.inl whole))).2.2⟩

/-- A cell's word has no type from its root. -/
theorem word_untyped (d : RowInput C P Ty) (s : Store) {a : Access} (word : a.atWord = true) :
    d.R.rootTy d.st.frames s a.place.root = none := by
  obtain ⟨o, place⟩ := Access.word_of word
  rw [place]
  simp [SeqRun.rootTy, stackRootTy]

/-- An access of a cell's word keeps the stack's root types. -/
private theorem word_roots_run {d : RowRun C P Ty} {x : RowAccess d} (nr : x.access.kind ≠ .read)
    (word : x.access.atWord = true) : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
  roots_kept d nr fun _ _ _ _ _ _ _ eq => by
    obtain ⟨o, place⟩ := Access.word_of word
    rw [place] at eq
    cases eq

theorem word_roots {d : RowInput C P Ty} {x : RowAccess d.toRowRun} (nr : x.access.kind ≠ .read)
    (word : x.access.atWord = true) : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
  word_roots_run nr word

/-- An access of a cell's word is at no binding of an activation, so it writes
none that a reference is read from. -/
theorem word_binds {a : Access} (word : a.atWord = true) (act : ActId) (name : String) (r : SRoot) :
    RowEdit.bindingsKept act name r a := by
  obtain ⟨o, place⟩ := Access.word_of word
  refine .inr ⟨fun eq => ?_, ?_⟩
  · rw [place] at eq
    cases eq
  · cases r with
    | refParam | state =>
      intro eq
      rw [place] at eq
      cases eq
    | binding | constant => trivial

/-- An access of a cell's word keeps every selection and its witness [SHARE-3]:
no reference selects a word, and none is stored in one. -/
theorem word_keeps {d : RowInput C P Ty} {x : RowAccess d.toRowRun} {h : Holder Ty} {w : RowSelection Ty}
    (nr : x.access.kind ≠ .read) (word : x.access.atWord = true)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h)
    (hd : .deref ∉ w.loc.known.steps) (wf : rangesWellFormed x.before = true) :
    x.KeepsPath h w ∧ ∀ G, w.loc.suffixResolved →
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h →
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h := by
  obtain ⟨o, place⟩ := Access.word_of word
  rw [word_roots nr word]
  exact untyped_keeps known hd wf (by rw [place]) (word_untyped d _ word) (word_binds word _ _ _)

/-- The root types `RowEditShares` asks of an access that is not a read
(`RowEditAccess.Case.place_cases`). -/
theorem edit_roots {d : RowInput C P Ty} (k : RowEditAccess.Case d) (nr : k.x.access.kind ≠ .read) :
    d.R.rootTy d.st.frames k.x.after = d.R.rootTy d.st.frames k.x.before := by
  obtain ⟨evs, _, cert⟩ := k.certificate
  exact placed_roots nr k.event_mem (fun y p g he => nr (k.beginReads y p g he)) (k.place_cases cert nr)

/-- The root types `RowPopShares` asks of an end take's slot consumption, at
a typed address, and of its length write, below the window. -/
private theorem pop_roots_run {d : RowRun C P Ty} {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    {x : RowAccess d} {sa : SAccess Ty} (atEvent : x.atEvent pre (.pop p dest) sa)
    (nonread : sa.kind ≠ .read) (place : sa.place ≠ none) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before ∧
      ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n := by
  obtain ⟨k⟩ := d.take_accesses pre p dest post events s prior boundary
  rcases k.accesses x sa atEvent nonread place with take | shorten
  · obtain ⟨before, access⟩ := RowPop.matching_access_run (x := x) (z := k.take) (take.trans k.takeIndex.symm)
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
    replace typed := (k.take.edit_address (by rw [k.takeKind]; decide) _).symm.trans typed
    rw [← before, ← access] at typed
    have nr : x.access.kind ≠ .read := by rw [access, k.takeKind]; decide
    refine ⟨roots_kept d nr (typed_apart d typed), ?_⟩
    intro n hn eq
    exact typed_apart d typed ((congrArg Place.path eq).trans rfl) d.f (frame_mem d) d.b
      (frame_body d) n hn ((congrArg Place.root eq).trans rfl)
  · obtain ⟨_, access⟩ := RowPop.matching_access_run (x := x) (z := k.shorten) (shorten.trans k.shortenIndex.symm)
    have eq := (congrArg Access.place access).trans k.shortenPlace
    have nonempty : x.access.place.path ≠ [] := by rw [eq]; simp [Place.below]
    have nr : x.access.kind ≠ .read := by rw [access, k.shortenKind]; decide
    refine ⟨roots_kept d nr (fun empty => absurd empty nonempty), ?_⟩
    intro n _ hit
    exact nonempty ((congrArg Place.path hit).trans rfl)

/-- An end take's two edits have the same root types and touch no statement binder. -/
theorem pop_roots {d : RowInput C P Ty} {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} (atEvent : x.atEvent pre (.pop p dest) sa)
    (nonread : sa.kind ≠ .read) (place : sa.place ≠ none) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before ∧
      ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n :=
  pop_roots_run events boundary atEvent nonread place

/-- An access of a row whose node begins no atomic statement keeps the root
types, using the row's recorded accesses and their types. -/
theorem access_types_run (d : RowRun C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d) : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before := by
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
  by_cases word : x.access.atWord = true
  · exact word_roots_run read word
  rcases RowEditAccess.access_place_run x read (Bool.eq_false_iff.mpr word) with
    ⟨e, mem, place⟩ | ⟨pre', p, dest, post, sa, events, at', nonread, place⟩
  · refine placed_roots_run read mem (fun y p guard he => ?_) place
    have no := List.any_eq_false.mp noBegin e mem
    rw [he] at no
    exact no rfl
  · obtain ⟨u, prior', boundary⟩ := d.boundary_exists pre' ⟨_, events.symm⟩
    exact (pop_roots_run events boundary at' nonread place).1

/-- An access of a row whose node begins no atomic statement keeps the root
types. -/
theorem access_types (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
  access_types_run d.toRowRun noBegin x

/-- A row whose node begins no atomic statement has at each event boundary the
root types it started with. -/
theorem boundary_types (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    d.R.rootTy d.st.frames s = d.R.rootTy d.st.frames d.m.store :=
  d.toRowRun.boundary_invariant
    (Q := fun u => d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store) rfl
    (fun x before => (access_types d noBegin x).trans before) cut

end Stack

/-! ## The selection of an access's own location

An access at a written place selects, in the store before it, a location the
place's resolution holds: the place's own path where it goes through no
reference, and otherwise the extension of the location the witness of that
reference names (`place_selects`). An access of a whole binding selects the
binding (`binding_selects`). -/

section Selection
variable {Ty : Type} [DecidableEq Ty]

/-- A fresh resolution that succeeds takes no referent step: `parentFits`
refuses one. -/
private theorem fresh_no_deref {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty}
    (ss : List (StepR Ty)) (start : Option Sel) {y : Sel}
    (ok : ss.foldl (fun o a => o.bind fun z => RowEdit.freshStep tc val s rt z a) start = some y) :
    .deref ∉ ss := by
  have stays : ∀ xs : List (StepR Ty),
      xs.foldl (fun o a => o.bind fun z => RowEdit.freshStep tc val s rt z a) (none : Option Sel) = none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ h => exact h
  induction ss generalizing start with
  | nil => simp
  | cons a ss ih =>
    simp only [List.foldl_cons] at ok
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst eq
      have stuck : (start.bind fun z => RowEdit.freshStep tc val s rt z .deref) = none := by
        cases start with
        | none => rfl
        | some z => cases z <;> first | rfl | simp [RowEdit.freshStep, RowEdit.parentFits]
      rw [stuck, stays] at ok
      cases ok
    · exact ih _ ok mem

omit [DecidableEq Ty] in
/-- A place that goes through no reference resolves by its own steps. -/
private theorem unheld_resolution {c : Ctx Ty} {p : RPlace Ty} (hh : holderOf c p = none) (st : Store)
    (act : ActId) (step : Sel → StepR Ty → Option Sel) (refs : List (String × Option Sel)) :
    resolvePlaceWith step c.body st act refs p =
      p.steps.foldl (fun o a => o.bind fun x => step x a) (rootSel st act p.root) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding name =>
    cases steps with
    | nil => rfl
    | cons first rest =>
      cases first with
      | deref =>
        have notRef : c.body.isRef name = false := by simpa [holderOf] using hh
        simp [resolvePlaceWith, notRef]
      | _ => rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem direct_location {a : AState Ty} {p : RPlace Ty} (nd : .deref ∉ p.steps) :
    resolve a p = [.path p] := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding name =>
    cases steps with
    | nil => rfl
    | cons first rest => cases first <;> first | rfl | exact (nd List.mem_cons_self).elim
  | _ => rfl

/-- A whole binding selects the binding. -/
theorem binding_selects {tc : TypeCells Ty} {val : Valuation} {now : Store} {act : ActId}
    {G : TargetMap} (y : String) :
    (bindingLoc (Ty := Ty) y).selectsUnder tc val now act G (.one (Place.binding act y)) :=
  RowComparison.selects_of_selected (RowComparison.direct (G := G) (p := ⟨.binding y, []⟩) (by simp) rfl) trivial

/-- The location a witness names selects what its reference holds. -/
theorem holder_selected {tc : TypeCells Ty} {val : Valuation} {now : Store} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty} {h : Holder Ty} {w : RowSelection Ty}
    (good : Joins.Good (fun _ => True) a) (member : h ∈ a.holders) (hw : w.Witness tc val act G now rt b h) :
    ∃ old ks, now.root? (.binding act h.name) = some (old.capture ks) ∧ (old.capture ks).sel? = some old ∧
      RowComparison.Selected tc val now act G w.loc old ∧ w.loc.suffixResolved := by
  have below := hw.reads
  obtain ⟨⟨stored, targets, mem, holds, _, _⟩, _⟩ := hw
  have paths := good.holders.paths h member w.loc mem
  obtain ⟨old, ks, written, places, base⟩ :
      ∃ (old : Sel) (ks : List Place), w.held = old.capture ks ∧ old.places = w.targets ∧
        old.base? = w.held.base := by
    cases hh : w.held with
    | owned v => rw [hh] at targets; exact absurd targets (by simp [Held.targets])
    | ref z ks => rw [hh] at targets; exact ⟨.one z, ks, rfl, Option.some.inj targets, rfl⟩
    | range rb es ks => rw [hh] at targets; exact ⟨.elems rb es, ks, rfl, Option.some.inj targets, rfl⟩
  have oldSel : (old.capture ks).sel? = some old := by cases old <;> rfl
  have mapped : ∀ l : Loc Ty, l.readsBelow tc val now G w.held = true → ∀ (resolved : Joins.Resolved l)
      (holdsOld : locHolds tc val now act l old.places old.base? = true),
      RowComparison.Selected tc val now act G l old := by
    intro l reads resolved holdsOld
    refine ⟨resolved, holdsOld, ?_⟩
    cases l with
    | path => trivial
    | cover anchor id ss _ =>
      simp only [Loc.readsBelow] at reads
      cases hg : G id with
      | none => simp [hg] at reads
      | some z =>
        cases hs : stepsFrom tc val now z ss with
        | none => simp [hg, hs] at reads
        | some v =>
          simp only [hg, hs, Bool.and_eq_true] at reads
          exact ⟨z, hg, reads.1, v, hs, by simpa only [places, base, targets, Option.any_some] using reads.2⟩
  exact ⟨old, ks, by rw [stored, written], oldSel,
    mapped w.loc below paths.known (by rw [places, base]; exact holds), paths.suffix⟩

/-- A fresh resolution through a reference walks the steps written after its
referent step from what the reference's binding selects. -/
private theorem held_fold {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty}
    {act : ActId} {r : String} {steps : List (StepR Ty)} {old sel : Sel} {ks : List Place}
    {refs : List (String × Option Sel)} (ref : c.body.isRef r = true)
    (stored : now.root? (.binding act r) = some (old.capture ks))
    (lookup : refs.lookup r = none ∨ refs.lookup r = some (some old))
    (fresh : RowEdit.fresh c val entry now rt act refs ⟨.binding r, .deref :: steps⟩ = some sel) :
    steps.foldl (fun o b => o.bind fun x => RowEdit.freshStep c.tc val now rt x b) (some old) = some sel := by
  have oldSel : (old.capture ks).sel? = some old := by cases old <;> rfl
  rcases lookup with missing | captured
  · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, missing, stored, oldSel] using fresh
  · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, ref, captured] using fresh

/-- The selection of an access at a written place: a location of the place's
resolution in the state `a` selects, in the store `now`, what the place's
fresh resolution selects outside every frozen value, given the witness of the
reference the place goes through and the agreement of the records `refs` with
the store. A reference into a frozen value leads to places in frozen values
alone. -/
theorem place_selects {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt rt' : Root → Option Ty}
    {act : ActId} {G : TargetMap} {a : AState Ty} {p : RPlace Ty} {sel : Sel}
    {refs : List (String × Option Sel)}
    (good : Joins.Good (fun _ => True) a) (wf : rangesWellFormed now = true)
    (saved : ∀ name, rootSel now act (.refParam name) = rootSel entry act (.refParam name))
    (holder : ∀ r, holderOf c p = some r → ∃ h, a.holders.find? (·.name == r) = some h ∧
      (HeldFrozen now act c.body h ∨ ∃ w : RowSelection Ty, w.Witness c.tc val act G now rt c.body h))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      now.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry now rt' act refs p = some sel) {q : Place} (mem : q ∈ sel.places)
    (nf : q.root.isFrozen = false) :
    ∃ l ∈ resolve a p, l.selectsUnder c.tc val now act G sel := by
  cases hh : holderOf c p with
  | none =>
    have roots : rootSel (formationStore entry now act p.root) act p.root = rootSel now act p.root := by
      cases hr : p.root with
      | refParam name =>
        have set : rootSel (now.setRoot (.binding act (entryName name)) (entry.root? (.binding act (entryName name))))
            act (.refParam name) = rootSel entry act (.refParam name) := by
          simp only [rootSel, Store.root?_setRoot_self]
        simpa only [formationStore, hr] using set.trans (saved name).symm
      | _ => rfl
    unfold RowEdit.fresh at fresh
    rw [unheld_resolution hh, roots] at fresh
    have hd : .deref ∉ p.steps := fresh_no_deref _ _ fresh
    exact ⟨.path p, by simp [direct_location hd],
      RowComparison.selects_of_selected (RowComparison.direct hd (RowEdit.fresh_fold _ _ fresh)) trivial⟩
  | some r =>
    obtain ⟨h, found, shared⟩ := holder r hh
    have member := List.mem_of_find?_eq_some found
    have named : h.name = r := by simpa using List.find?_some found
    rcases shared with ⟨held, stored, inside, _⟩ | ⟨w, hw⟩
    · obtain ⟨z, eq, inside⟩ := RowBinding.frozen_start inside
      rw [named, eq] at stored
      obtain ⟨steps, rfl, ref⟩ := RowBinding.holder_shape hh
      have fold := held_fold ref stored (lookup _ _ _ rfl stored) fresh
      have sibs := RowBinding.stored_sibs wf stored
      have last := RowEdit.freshFold_frozen sibs inside fold
      have hz : stepsFrom c.tc val now z steps = some sel := RowEdit.fresh_fold _ _ fold
      have after := ov_sibs_fold (tc := c.tc) (val := val) wf steps sibs
      rw [(ov_stepsFrom hz (RowComparison.shaped hz)).1] at after
      rw [ov_place_frozen after mem, last] at nf
      cases nf
    obtain ⟨old, ks, stored, oldSel, selected, suffix⟩ := holder_selected good member hw
    rw [named] at stored
    obtain ⟨steps, rfl, ref⟩ := RowBinding.holder_shape hh
    have fold := held_fold ref stored (lookup _ _ _ rfl stored) fresh
    have nd := fresh_no_deref _ _ fold
    refine ⟨w.loc.extend steps, ?_,
      RowComparison.selects_of_selected (selected.extend nd (RowEdit.fresh_fold _ _ fold))
        (RowComparison.suffix_extend suffix nd)⟩
    simpa [resolve, found] using (List.mem_map.mpr ⟨w.loc, hw.1.2.2.1, rfl⟩ :
      w.loc.extend steps ∈ h.targets.map (·.extend steps))

end Selection

/-! ## The accesses of an event

A non-read access at a written place, other than an end take's window edits,
is at the place's resolution in the event's input state (`placed_event`).
Outside an assignment, an atomic update, an exchange and an end take, such an
access consumes one of the event's operands (`moved_event`), and an operand
the judgment lets an event consume goes through no reference
(`unheld_of_consumed`). -/

section Accesses
variable {Ty : Type} [DecidableEq Ty]

theorem split_or {α : Type} : ∀ {left right xs ys : List α} {sa : α},
    left ++ sa :: right = xs ++ ys → sa ∈ xs ∨ ∃ c', left = xs ++ c' ∧ ys = c' ++ sa :: right
  | left, right, [], ys, sa, h => .inr ⟨left, rfl, by simpa using h.symm⟩
  | [], right, x :: xs, ys, sa, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact .inl (by rw [h.1]; exact List.mem_cons_self)
  | l :: left, right, x :: xs, ys, sa, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_or h.2 with m | ⟨c', hl, hy⟩
    · exact .inl (List.mem_cons_of_mem _ m)
    · exact .inr ⟨c', by rw [h.1, hl]; rfl, hy⟩

/-- A non-read access at a written place is at the place's resolution in `a`. -/
def Placed (a : AState Ty) (sa : SAccess Ty) : Prop :=
  sa.kind ≠ .read → ∀ p, sa.place = some p → sa.locs = resolve a p

/-- A non-read access at a written place consumes one of the operands `ls`. -/
def MovedFrom (ls : List (Leaf Ty)) (sa : SAccess Ty) : Prop :=
  sa.kind ≠ .read → ∀ p, sa.place = some p → Leaf.use p .move ∈ ls

/-- Every access of a list has a property. -/
def AllOf (f : SAccess Ty → Prop) (xs : List (SAccess Ty)) : Prop := ∀ sa ∈ xs, f sa

omit [DecidableEq Ty] in
theorem AllOf.nil {f : SAccess Ty → Prop} : AllOf f [] := fun _ mem => by cases mem

omit [DecidableEq Ty] in
theorem AllOf.cons {f : SAccess Ty → Prop} {x : SAccess Ty} {xs : List (SAccess Ty)}
    (hx : f x) (hs : AllOf f xs) : AllOf f (x :: xs) := by
  intro sa mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact hx
  · exact hs sa mem

omit [DecidableEq Ty] in
theorem AllOf.append {f : SAccess Ty → Prop} {xs ys : List (SAccess Ty)} (hx : AllOf f xs)
    (hy : AllOf f ys) : AllOf f (xs ++ ys) := by
  intro sa mem
  rcases List.mem_append.mp mem with mem | mem
  · exact hx sa mem
  · exact hy sa mem

omit [DecidableEq Ty] in
theorem AllOf.flatMap {f : SAccess Ty → Prop} {α : Type} {xs : List α}
    {g : α → List (SAccess Ty)} (h : ∀ a ∈ xs, AllOf f (g a)) : AllOf f (xs.flatMap g) := by
  intro sa mem
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp mem
  exact h a ha sa mem

omit [DecidableEq Ty] in
theorem AllOf.map {f : SAccess Ty → Prop} {α : Type} {xs : List α} {g : α → SAccess Ty}
    (h : ∀ a ∈ xs, f (g a)) : AllOf f (xs.map g) := by
  intro sa mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact h a ha

omit [DecidableEq Ty] in
theorem AllOf.reads {f : SAccess Ty → Prop} (hf : ∀ sa : SAccess Ty, sa.kind = .read → f sa)
    {xs : List (SAccess Ty)} (h : RowEditEvents.AllRead xs) : AllOf f xs :=
  fun sa mem => hf sa (h sa mem)

omit [DecidableEq Ty] in
theorem placed_read {a : AState Ty} {sa : SAccess Ty} (h : sa.kind = .read) : Placed a sa :=
  fun nr => (nr h).elim

omit [DecidableEq Ty] in
theorem placed_none {a : AState Ty} {k : AccessKind} {ls : List (Loc Ty)} {u : Bool}
    {key : Option (Subject Ty)} : Placed a ⟨k, ls, u, none, key⟩ := fun _ _ h => by cases h

omit [DecidableEq Ty] in
theorem placed_at {a : AState Ty} {k : AccessKind} {u : Bool} {p : RPlace Ty}
    {key : Option (Subject Ty)} : Placed a ⟨k, resolve a p, u, some p, key⟩ := fun _ _ h => by cases h; rfl

omit [DecidableEq Ty] in
theorem moved_read {ls : List (Leaf Ty)} {sa : SAccess Ty} (h : sa.kind = .read) : MovedFrom ls sa :=
  fun nr => (nr h).elim

omit [DecidableEq Ty] in
theorem moved_none {ls : List (Leaf Ty)} {k : AccessKind} {locs : List (Loc Ty)} {u : Bool}
    {key : Option (Subject Ty)} : MovedFrom ls ⟨k, locs, u, none, key⟩ := fun _ _ h => by cases h

omit [DecidableEq Ty] in
theorem placed_resolve (c : Ctx Ty) (a st : AState Ty) (p : RPlace Ty) :
    AllOf (Placed a) (resolveAccesses kw c st p) :=
  AllOf.reads (fun _ h => placed_read h) (RowEditEvents.allRead_resolveAccesses c st p)

omit [DecidableEq Ty] in
theorem moved_resolve (c : Ctx Ty) (ls : List (Leaf Ty)) (st : AState Ty) (p : RPlace Ty) :
    AllOf (MovedFrom ls) (resolveAccesses kw c st p) :=
  AllOf.reads (fun _ h => moved_read h) (RowEditEvents.allRead_resolveAccesses c st p)

omit [DecidableEq Ty] in
theorem placed_valueRead (c : Ctx Ty) (a st : AState Ty) (p : RPlace Ty) : AllOf (Placed a) (valueRead kw c st p) :=
  fun _ h => placed_read (valueRead_read h)

omit [DecidableEq Ty] in
theorem moved_valueRead (c : Ctx Ty) (ls : List (Leaf Ty)) (st : AState Ty) (p : RPlace Ty) :
    AllOf (MovedFrom ls) (valueRead kw c st p) :=
  fun _ h => moved_read (valueRead_read h)

omit [DecidableEq Ty] in
theorem placed_leaf (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) : AllOf (Placed a) (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare =>
      simp only [leafAccesses]
      exact .append (placed_resolve c a a p) (placed_valueRead c a a p)
    | move =>
      simp only [leafAccesses]
      exact .append (placed_resolve c a a p) (.cons placed_at .nil)

omit [DecidableEq Ty] in
theorem moved_leaf (c : Ctx Ty) (a : AState Ty) {ls : List (Leaf Ty)} {l : Leaf Ty} (mem : l ∈ ls) :
    AllOf (MovedFrom ls) (leafAccesses kw c a l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare =>
      simp only [leafAccesses]
      exact .append (moved_resolve c ls a p) (moved_valueRead c ls a p)
    | move =>
      simp only [leafAccesses]
      exact .append (moved_resolve c ls a p) (.cons (fun _ q h => by cases h; exact mem) .nil)

omit [DecidableEq Ty] in
theorem moved_leaves (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) :
    AllOf (MovedFrom ls) (ls.flatMap (leafAccesses kw c a)) :=
  .flatMap fun _ hl => moved_leaf c a hl

/-- Outside an assignment and an end take, a non-read access at a written
place is at the place's resolution in the event's input. -/
theorem placed_other (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (na : ∀ p s, e ≠ .assign p s) (np : ∀ b x, e ≠ .pop b x) :
    AllOf (Placed a) (evAccesses kw c a k e) := by
  cases e with
  | assign p s => exact (na p s rfl).elim
  | pop b x => exact (np b x rfl).elim
  | call f args ws dest tail =>
    simp only [evAccesses]
    refine .flatMap fun arg _ => ?_
    cases arg with
    | own l => exact placed_leaf c a l
    | ref q => exact placed_resolve c a a q
  | update p f args ws =>
    simp only [evAccesses]
    refine .append (.append (placed_resolve c a a p) (.cons placed_at .nil)) (.flatMap fun arg _ => ?_)
    cases arg with
    | own l => exact placed_leaf c a l
    | ref q => exact placed_resolve c a a q
  | _ =>
    simp only [evAccesses]
    repeat' first
      | exact AllOf.nil
      | exact placed_resolve _ _ _ _
      | exact placed_valueRead _ _ _ _
      | exact placed_leaf _ _ _
      | exact placed_at
      | exact placed_none
      | exact placed_read rfl
      | exact (AllOf.flatMap fun l _ => placed_leaf _ _ l)
      | refine AllOf.append ?_ ?_
      | refine AllOf.cons ?_ ?_
      | (refine AllOf.map ?_; intro _ _)
      | (refine AllOf.flatMap ?_; intro _ _)
      | split

/-- A non-read access at a written place, other than an end take's window
edits, is at the place's resolution in the event's input. -/
theorem placed_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty) (clean : (evStep c a e).2 = []) :
    ∀ sa ∈ evAccesses kw c a k e, (∀ b x, e = .pop b x → sa.kind = .read ∨ sa.place = none) → Placed a sa := by
  intro sa hs pop
  by_cases ha : ∃ p s, e = .assign p s
  · obtain ⟨p, s, rfl⟩ := ha
    obtain ⟨cleanU, _, _, _⟩ := RowEditEvents.assign_shape c a p s clean
    obtain ⟨evsU, sU, _⟩ := RowEditEvents.useLeaves_steps c a s.leaves cleanU
    simp only [evAccesses, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · obtain ⟨l, _, m⟩ := List.mem_flatMap.mp hs
      exact placed_leaf c a l sa m
    · exact placed_resolve c a _ p sa hs
    · split at hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with hs | hs
        · subst hs; exact placed_read rfl
        · subst hs; exact placed_none
      · simp at hs
    · subst hs
      intro _ q hq
      cases hq
      exact sU.resolve_eq _
  by_cases hp : ∃ b x, e = .pop b x
  · obtain ⟨b, x, rfl⟩ := hp
    intro nr q hq
    rcases pop b x rfl with r | n
    · exact (nr r).elim
    · rw [n] at hq; cases hq
  exact placed_other c a k e (fun p s h => ha ⟨p, s, h⟩) (fun b x h => hp ⟨b, x, h⟩) sa hs

/-- Outside an assignment, an atomic update, an exchange and an end take, a
non-read access at a written place consumes one of the event's operands. -/
theorem moved_event (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (na : ∀ p s, e ≠ .assign p s) (nu : ∀ p f args ws, e ≠ .update p f args ws)
    (ns : ∀ p q, e ≠ .swap p q) (np : ∀ b x, e ≠ .pop b x) :
    AllOf (MovedFrom e.operands) (evAccesses kw c a k e) := by
  cases e with
  | assign p s => exact (na p s rfl).elim
  | update p f args ws => exact (nu p f args ws rfl).elim
  | swap p q => exact (ns p q rfl).elim
  | pop b x => exact (np b x rfl).elim
  | init x s =>
    simp only [evAccesses, Ev.operands]
    exact .append (moved_leaves c a _) (.cons moved_none .nil)
  | share x s t =>
    simp only [evAccesses, Ev.operands]
    exact moved_leaves c a _
  | start f args dest =>
    simp only [evAccesses, Ev.operands]
    exact moved_leaves c a _
  | ret s r =>
    simp only [evAccesses, Ev.operands]
    exact moved_leaves c a _
  | select l v bs cov =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (moved_leaf c a (List.mem_singleton_self l)) (.map fun _ _ => moved_none)) ?_
    split
    · exact .map fun _ _ => moved_none
    · exact .nil
  | destructure l bs cov =>
    simp only [evAccesses, Ev.operands]
    refine .append (.append (moved_leaf c a (List.mem_singleton_self l)) (.map fun _ _ => moved_none)) ?_
    split
    · exact .map fun _ _ => moved_none
    · exact .nil
  | call f args ws dest tail =>
    simp only [evAccesses, Ev.operands]
    refine .flatMap fun arg mem => ?_
    cases arg with
    | own l => exact moved_leaf c a (List.mem_filterMap.mpr ⟨.own l, mem, rfl⟩)
    | ref q => exact moved_resolve c _ a q
  | _ =>
    simp only [evAccesses]
    repeat' first
      | exact AllOf.nil
      | exact moved_resolve _ _ _ _
      | exact moved_valueRead _ _ _ _
      | exact moved_none
      | exact moved_read rfl
      | refine AllOf.append ?_ ?_
      | refine AllOf.cons ?_ ?_
      | (refine AllOf.map ?_; intro _ _)
      | (refine AllOf.flatMap ?_; intro _ _)
      | split

/-- A consumption the judgment admits goes through no reference: it is rooted
in an own-mode binding with no referent step, or in an object's state. -/
theorem unheld_of_consumed {c : Ctx Ty} {p : RPlace Ty} (ok : consumeRejection c p = none) :
    holderOf c p = none := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil => rfl
    | cons first rest =>
      cases first with
      | deref => simp [consumeRejection, ownRoot] at ok
      | _ => rfl
  | _ => rfl

/-- A use of a place through a reference the judgment admits finds the
reference valid. -/
theorem held_valid {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {r : String}
    (ok : accessRejection c st p = none) (hr : holderOf c p = some r) :
    ∃ h, st.holders.find? (·.name == r) = some h ∧ h.invalid = none := by
  replace ok := access_placed ok
  unfold placeRejection at ok
  split at ok
  · cases ok
  · simp only [hr] at ok
    cases hf : st.holders.find? (·.name == r) with
    | none => simp [hf] at ok
    | some h =>
      cases hv : h.invalid with
      | none => exact ⟨h, rfl, hv⟩
      | some why => simp [hf, hv] at ok

/-- An assignment through a reference finds it valid after the uses of its
operands. -/
theorem assign_held {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {s : Src Ty} {r : String}
    (clean : (evStep c a (.assign p s)).2 = []) (hr : holderOf c p = some r) :
    accessRejection c (useLeaves c a s.leaves).1 p = none := by
  revert clean
  unfold evStep
  rcases hU : useLeaves c a s.leaves with ⟨st, rs⟩
  dsimp only
  simp only [hU, hr, Option.isSome_some, ↓reduceIte]
  cases h : accessRejection c st p with
  | none => intro _; rfl
  | some r' => intro clean; simp at clean

theorem update_checked {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} (clean : (evStep c a (.update p f args ws)).2 = []) :
    accessRejection c a p = none := by
  cases h : accessRejection c a p with
  | none => rfl
  | some r => simp [evStep, h] at clean

theorem swap_checked {c : Ctx Ty} {a : AState Ty} {p q : RPlace Ty}
    (clean : (evStep c a (.swap p q)).2 = []) : accessRejection c a p = none := by
  apply swapOperandAccess
  cases h : swapOperandRejection c a p with
  | none => rfl
  | some r => simp [evStep, h] at clean

theorem swap_second_checked {c : Ctx Ty} {a : AState Ty} {p q : RPlace Ty}
    (clean : (evStep c a (.swap p q)).2 = []) : accessRejection c a q = none := by
  apply swapOperandAccess
  cases hp : swapOperandRejection c a p with
  | some r => simp [evStep, hp] at clean
  | none =>
    cases hq : swapOperandRejection c a q with
    | none => rfl
    | some r => simp [evStep, hp, hq] at clean

theorem nodeArgs_split (c : Ctx Ty) : ∀ (pre : List (Ev Ty)) (st : AState Ty) (e : Ev Ty)
    (post : List (Ev Ty)), nodeArgsApart c st (pre ++ e :: post) = true →
      argumentsApart c (pre.foldl (fun a d => (evStep c a d).1) st) e = true
  | [], st, e, post, h => by
    simp only [List.nil_append, nodeArgsApart, Bool.and_eq_true] at h
    exact h.1
  | x :: xs, st, e, post, h => by
    simp only [List.cons_append, nodeArgsApart, Bool.and_eq_true] at h
    exact nodeArgs_split c xs _ e post h.2

theorem answers_read {c : Ctx Ty} {h : Holder Ty} {sa : SAccess Ty} (read : sa.kind = .read) :
    ∀ l' ∈ sa.locs, ∀ reach, RowEditAccess.Answers c h sa l' reach :=
  fun _ _ _ => RowEditAccess.Answers.of_passed (evs := []) (by simp)
    (RowEditEvents.AnswersIn.of_read (e := .join) read)

omit [DecidableEq Ty] in
/-- A read passes every REF-2 test. -/
theorem tests_of_read {a : Access} (read : a.kind = .read) (strand origin : StrandId)
    (w : RowSelection Ty) : keepsPathTests strand origin a w = true := by
  simp [keepsPathTests, invEvOf, read]

/-- An event with a non-read access at a cover location writes no reference:
the events that do are reads of their operands followed by writes of whole
bindings, at path locations. -/
theorem refWrites_of_cover (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty)
    {left right : List (SAccess Ty)} {sa : SAccess Ty} (inside : evAccesses kw c st k e = left ++ sa :: right)
    (nonread : sa.kind ≠ .read) {a : RPlace Ty} {t : Nat × String} {suf : List (StepR Ty)} {crossed : PathCrossings}
    (cover : Loc.cover a t suf crossed ∈ sa.locs) : refWrites e = [] := by
  have mem : sa ∈ evAccesses kw c st k e := by rw [inside]; simp
  have path : ∀ x : String, sa.locs = [bindingLoc x] → False := by
    intro x hx
    rw [hx] at cover
    simp [bindingLoc] at cover
  cases e with
  | formRef r p =>
    simp only [evAccesses, List.mem_append, List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact (nonread (RowEditEvents.allRead_resolveAccesses c st p sa m)).elim
    · exact (path r rfl).elim
  | formEntries r m ks i =>
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (m' | m') | rfl | rfl
    · exact (nonread (RowEditEvents.allRead_resolveAccesses c st m sa m')).elim
    · exact (nonread (RowEditEvents.allRead_resolveAccesses c st ks sa m')).elim
    · exact (nonread rfl).elim
    · exact (path r rfl).elim
  | formRange r b lo hi =>
    simp only [evAccesses] at mem
    split at mem
    · simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with m | rfl
      · exact (nonread (RowEditEvents.allRead_resolveAccesses c st _ sa m)).elim
      · exact (path r rfl).elim
    · simp at mem
  | selectRef p v bs =>
    simp only [evAccesses, List.mem_append, List.mem_map] at mem
    rcases mem with m | ⟨⟨x, _⟩, _, rfl⟩
    · exact (nonread (RowEditEvents.allRead_resolveAccesses c st p sa m)).elim
    · exact (path x rfl).elim
  | atomicBegin x p g =>
    simp only [evAccesses, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨y, _, m | rfl⟩ | ⟨y, _, rfl⟩
    · exact (nonread (RowEditEvents.allRead_resolveAccesses c st y.2 sa m)).elim
    · exact (nonread rfl).elim
    · exact (path y.1 rfl).elim
  | _ => simp [refWrites, Ev.boundRefs, Ev.begun]

end Accesses

/-! ## Positions of accesses and records -/

section Positions
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- An access's REF-2 tests read only the reference its selection's binding
holds: the places it selects and a range's base. -/
theorem tests_of_selected {d : RowRun C P Ty} {h : Holder Ty} {s : Store} {es : List RowEvent}
    {w w' : RowSelection Ty} {G : TargetMap} (sel : RowSelected d h s es w)
    (hw : w'.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s (d.R.rootTy d.st.frames s) d.b h)
    (strand origin : StrandId) (a : Access) :
    keepsPathTests strand origin a w = keepsPathTests strand origin a w' := by
  have held : w.held = w'.held := Option.some.inj (sel.root.symm.trans hw.1.1)
  have targets : w.targets = w'.targets := by
    have places := sel.places
    rw [held, hw.1.2.1] at places
    exact (Option.some.inj places).symm
  unfold keepsPathTests
  rw [held, targets]

theorem accesses_le (d : RowRun C P Ty) (pre tail : List (Ev Ty)) :
    (d.captures pre).accesses ≤ (d.captures (pre ++ tail)).accesses := by
  obtain ⟨_, hn, _, splitAt⟩ := d.capturePositions pre
  obtain ⟨_, hn', _, _⟩ := d.capturePositions (pre ++ tail)
  rw [hn', splitAt tail, List.length_append, hn]
  omega

theorem accesses_event (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) :
    (d.captures (pre ++ [e])).accesses =
      (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [(d.capturePositions (pre ++ [e])).2.1, splitAt [e], hi, hn]
  simp [nodeAccessesFrom]

theorem input_append (d : RowRun C P Ty) (pre tail : List (Ev Ty)) :
    (d.captures (pre ++ tail)).input =
      tail.foldl (fun st e => (evStep d.context st e).1) (d.captures pre).input := by
  rw [(d.capturePositions (pre ++ tail)).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append]

/-- The static access an access of the event after `pre` is at is the one at
its index in the node's list. -/
theorem static_at {d : RowRun C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (events : d.node.evs = pre ++ e :: post)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[(d.captures pre).accesses + left.length]? = some sa := by
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [events, splitAt (e :: post), hi]
  simp only [nodeAccessesFrom]
  rw [inside, hn, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The static access `RowAccess.SharesCover` names is the one the access is
at, so it has a cover location. -/
theorem cover_static {d : RowRun C P Ty} {x : RowAccess d} {h : Holder Ty} {pre : List (Ev Ty)}
    {e : Ev Ty} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (cover : x.SharesCover h) :
    ∃ (a : RPlace Ty) (t : Nat × String) (suf : List (StepR Ty)) (crossed : PathCrossings),
      Loc.cover a t suf crossed ∈ sa.locs := by
  obtain ⟨post, left, right, events, inside, count⟩ := atEvent
  obtain ⟨pre1, e1, post1, left1, sa1, right1, events1, inside1, count1, a, _, t, suf, _, crossed, _, mem, _⟩ := cover
  have inside1' : evAccesses d.widths d.context (d.captures pre1).input pre1.length e1 = left1 ++ sa1 :: right1 := by
    rw [(d.capturePositions pre1).2.2.1]
    exact inside1
  have hn1 : (d.captures pre1).accesses = (nodeAccesses d.widths d.context d.input pre1).length :=
    (d.capturePositions pre1).2.1
  have count1' : (RowEvent.accesses x.prior).length = (nodeAccesses d.widths d.context d.input pre1).length +
    left1.length := count1
  have index : (d.captures pre1).accesses + left1.length = (d.captures pre).accesses + left.length := by
    omega
  have there := static_at events1 inside1'
  rw [index, static_at events inside] at there
  cases Option.some.inj there
  exact ⟨a, t, suf, crossed, mem⟩

/-- The records an access adds count one access. -/
theorem added_count {d : RowRun C P Ty} (v : RowAccess d) :
    (RowEvent.accesses (v.prior ++ v.added)).length = (RowEvent.accesses v.prior).length + 1 := by
  simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
  change (RowEvent.accesses v.prior).length + (RowEvent.accesses v.added).length = _
  rw [v.advance.one_access]
  rfl

end Positions

/-! ## Selections under one root

An atomic begin changes the stack's root types at state roots alone
(`stackRootTy`). A selection whose places and base lie under one root, and a
walk from it with no referent step, read the root types at that root only, so
a witness of a reference that selects no state reads none that the begin
changes. -/

section Rooted
variable {Ty : Type} [DecidableEq Ty]

/-- The root a selection's base, or its one place, lies under. -/
def selRoot : Sel → Root
  | .one q => q.root
  | .elems b _ => b.root

/-- Every place a selection holds, and its base, lies under root `r`. -/
def Rooted (r : Root) : Sel → Prop
  | .one q => q.root = r
  | .elems b es => b.root = r ∧ ∀ e ∈ es, e.root = r

theorem rooted_slots {r : Root} {b : RunBase} {es : List Place} (hb : b.root = r) (slots : SlotsOf b es) :
    Rooted r (.elems b es) :=
  ⟨hb, fun e he => by obtain ⟨k, rfl⟩ := slots e he; exact hb⟩

theorem wellFormed_rooted {z : Sel} (wf : z.wellFormed = true) : Rooted (selRoot z) z := by
  cases z with
  | one q => rfl
  | elems b es => exact rooted_slots rfl (ov_range_ok (r := b.root) (b := b) (es := es) (keys := []) wf).1

/-- A step other than a referent or a content step keeps a selection under its
root. -/
theorem selStep_rooted {tc : TypeCells Ty} {val : Valuation} {st : Store} {r : Root} {z y : Sel}
    {a : StepR Ty} (hz : Rooted r z) (nd : a ≠ .deref) (nc : a ≠ .content) (hs : selStep tc val st z a = some y) :
    Rooted r y := by
  cases z with
  | one q =>
    have hq : q.root = r := hz
    rcases ov_one_shape (tc := tc) (val := val) (st := st) q a nd nc with h | ⟨k, rest, h⟩ | ⟨_, es, h, slots⟩ <;>
      rw [h] at hs <;> cases hs
    · exact hq
    · exact rooted_slots hq slots
  | elems b es =>
    obtain ⟨hb, hes⟩ := hz
    rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es a nd with h | ⟨x, hx, h⟩ | ⟨es', sub, h⟩ |
        ⟨_, _, h⟩ <;>
      rw [h] at hs <;> cases hs
    · exact hes x hx
    · exact ⟨hb, fun e he => hes e (sub.subset he)⟩
    · exact hb

omit [DecidableEq Ty] in
theorem stuck_fold {tc : TypeCells Ty} {val : Valuation} {st : Store} :
    ∀ ss : List (StepR Ty), ss.foldl (ovStep tc val st) none = none
  | [] => rfl
  | _ :: ss => stuck_fold ss

/-- A walk with no referent or content step stays under the root it starts from. -/
theorem fold_rooted {tc : TypeCells Ty} {val : Valuation} {st : Store} {r : Root} (steps : List (StepR Ty))
    {z y : Sel} (hz : Rooted r z) (nd : .deref ∉ steps) (nc : .content ∉ steps)
    (h : steps.foldl (ovStep tc val st) (some z) = some y) : Rooted r y := by
  induction steps generalizing z with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact hz
  | cons a steps ih =>
    have ha : a ≠ .deref := fun eq => nd (eq ▸ List.mem_cons_self)
    have tail : .deref ∉ steps := fun m => nd (List.mem_cons_of_mem _ m)
    have hc : a ≠ .content := fun eq => nc (eq ▸ List.mem_cons_self)
    have rest : .content ∉ steps := fun m => nc (List.mem_cons_of_mem _ m)
    simp only [List.foldl_cons, ov_step_some] at h
    cases hs : selStep tc val st z a with
    | none => rw [hs, stuck_fold] at h; cases h
    | some w => rw [hs] at h; exact ih (selStep_rooted hz ha hc hs) tail rest h

/-- The start of a walk from a root is under one root where the store's
ranges hold slots of their bases. -/
theorem start_rooted {s : Store} {act : ActId} {root : SRoot} {z : Sel} (wf : rangesWellFormed s = true)
    (hz : rootSel s act root = some z) : Rooted (selRoot z) z := by
  cases z with
  | one q => rfl
  | elems b es =>
    cases root with
    | binding x => cases hz
    | constant c => cases hz
    | state x => simp only [rootSel] at hz; split at hz <;> cases hz
    | refParam x =>
      cases get : s.root? (.binding act (entryName x)) with
      | none => simp [rootSel, get] at hz
      | some held =>
        cases held with
        | owned v => simp [rootSel, get] at hz
        | ref q => simp [rootSel, get] at hz
        | range b' es' =>
          simp only [rootSel, get, Option.some.injEq, Sel.elems.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          exact rooted_slots rfl (ov_range_ok (List.all_eq_true.mp wf _ (ov_root?_mem get))).1

omit [DecidableEq Ty] in
/-- A target or base a walk's result captures lies under the walk's root. -/
theorem capture_root {r : Root} {walk : Sel} (hw : Rooted r walk) {steps : List (StepR Ty)}
    {ts : List Place} {base : Option RunBase} (cap : walk.matchesCapture steps ts base = true)
    {q : Place} (hq : q ∈ ts ∨ base.map RunBase.toPlace = some q) : q.root = r := by
  cases walk with
  | one p =>
    simp [Sel.matchesCapture] at cap
    obtain ⟨rfl, rfl⟩ := cap
    rcases hq with hq | hq
    · rw [List.mem_singleton.mp hq]
      exact hw
    · cases hq
  | elems b es =>
    obtain ⟨hb, hes⟩ := hw
    have parts := cap
    simp only [Sel.matchesCapture, Bool.and_eq_true] at parts
    have hbase : base = some b := beq_iff_eq.mp parts.2
    have hprefix := Sel.matchesCapture_prefix (x := .elems b ts) (walk := .elems b es) (steps := steps)
      (by rw [hbase] at cap; exact cap)
    rcases hq with hq | hq
    · exact hes q (hprefix.places_subset hq)
    · rw [hbase] at hq
      cases hq
      exact hb

/-- A target or base a selection encloses lies under the selection's root. -/
theorem enclosed_root {r : Root} {fin : Sel} (hf : Rooted r fin) {ts : List Place} {base : Option RunBase}
    (enc : Joins.Encloses (some fin) ts base) {q : Place} (hq : q ∈ ts ∨ base.map RunBase.toPlace = some q)
    (nf : q.root.isFrozen = false) : q.root = r := by
  have under : Joins.Under (some fin) q → q.root = r := by
    rintro ⟨p, hp, cover⟩
    rw [(ov_covers_iff.mp cover).1]
    cases fin with
    | one x =>
      rw [ov_cell_one.mp hp]
      exact hf
    | elems b es =>
      rcases ov_cell_elems.mp hp with hp | ⟨_, n, rfl⟩
      · exact hf.2 p hp
      · exact hf.1
  rcases hq with hq | hq
  · exact under (enc.1 q hq nf)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
    rcases enc.2 b hb nf with u | ⟨_, es, e, hp, _⟩
    · exact under u
    · cases e
      rw [← hp]
      exact hf.1

theorem not_enclosed {ts : List Place} {base : Option RunBase} {q : Place} (hq : q ∈ ts ∨ base.map RunBase.toPlace = some q)
    {st : Store} (enc : Joins.EnclosesIn st none ts base) : False := by
  have no (h : Joins.Covered st none q) : False := by
    rcases h with ⟨_, hp, _⟩ | ⟨_, hp, _⟩
    · exact ov_cell_none hp
    · exact ov_reach_none hp
  rcases hq with hq | hq
  · exact no (enc.1 q hq)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
    rcases enc.2 b hb with h | ⟨_, es, e, _, _⟩
    · exact no h
    · cases e

variable {tc : TypeCells Ty} {val : Valuation} {s u : Store} {rt rt' : Root → Option Ty}

omit [DecidableEq Ty] in
theorem address_rt {q : Place} (agree : rt' q.root = rt q.root) :
    RowEdit.addressTy tc s rt' q = RowEdit.addressTy tc s rt q := by
  simp only [RowEdit.addressTy, agree]

omit [DecidableEq Ty] in
theorem storage_rt {q : Place} (agree : rt' q.root = rt q.root) :
    RowEdit.storageAt tc s rt' q = RowEdit.storageAt tc s rt q := by
  simp only [RowEdit.storageAt, address_rt (tc := tc) (s := s) agree]

theorem slotBase_rt {r : Root} {z : Sel} (hz : Rooted r z) (agree : rt' r = rt r) (a : StepR Ty) :
    RowEdit.slotBase tc s rt' z a = RowEdit.slotBase tc s rt z a := by
  cases z with
  | one q =>
    have hq : rt' q.root = rt q.root := by rw [show q.root = r from hz]; exact agree
    simp only [RowEdit.slotBase, storage_rt (tc := tc) (s := s) hq, address_rt (tc := tc) (s := s) hq]
  | elems b es =>
    have hb : rt' b.root = rt b.root := by rw [hz.1]; exact agree
    simp only [RowEdit.slotBase, storage_rt (tc := tc) (s := s) hb]

/-- A walk under one root types its slot bases by that root's type alone. -/
theorem basesTyped_rt {r : Root} (agree : rt' r = rt r) (steps : List (StepR Ty)) {z : Sel} (hz : Rooted r z)
    (nd : .deref ∉ steps) (nc : .content ∉ steps) : basesTyped tc val s rt' (some z) steps = basesTyped tc val s rt (some z) steps := by
  induction steps generalizing z with
  | nil => rfl
  | cons a steps ih =>
    have ha : a ≠ .deref := fun eq => nd (eq ▸ List.mem_cons_self)
    have tail : .deref ∉ steps := fun m => nd (List.mem_cons_of_mem _ m)
    have hc : a ≠ .content := fun eq => nc (eq ▸ List.mem_cons_self)
    have rest : .content ∉ steps := fun m => nc (List.mem_cons_of_mem _ m)
    simp only [basesTyped, slotBase_rt (tc := tc) (s := s) hz agree a]
    cases hs : selStep tc val s z a with
    | none => cases steps <;> rfl
    | some y => rw [ih (selStep_rooted hz ha hc hs) tail rest]

theorem selectionTyped_rt {z : Sel} (agree : rt' (selRoot z) = rt (selRoot z)) (want : Ty) :
    RowEdit.selectionTyped tc s rt' want z = RowEdit.selectionTyped tc s rt want z := by
  cases z with
  | one q => simp only [RowEdit.selectionTyped, address_rt (tc := tc) (s := s) (q := q) agree]
  | elems b es => simp only [RowEdit.selectionTyped, storage_rt (tc := tc) (s := s) (q := b) agree]

omit [DecidableEq Ty] in
theorem word_rt {q : Place} (agree : rt' q.root = rt q.root) :
    RowEdit.wordPos tc s rt' q = RowEdit.wordPos tc s rt q :=
  wordPos_congr fun _ root => address_rt (by rw [root]; exact agree)

theorem selectionPlaced_rt {z : Sel} (agree : rt' (selRoot z) = rt (selRoot z)) (want : Ty) :
    RowEdit.selectionPlaced tc s rt' want z = RowEdit.selectionPlaced tc s rt want z := by
  unfold RowEdit.selectionPlaced
  rw [selectionTyped_rt (tc := tc) (s := s) agree want]
  cases z with
  | one q => simp only [word_rt (tc := tc) (s := s) (q := q) agree]
  | elems => rfl

/-- A declared reference's position depends only on where the selection
lies. -/
theorem qualified_congr {b : Body Ty} {h : Holder Ty} {held : Held}
    (eq : ∀ t z, held.sel? = some z →
      RowEdit.selectionTyped tc u rt' t z = RowEdit.selectionTyped tc s rt t z ∧
        RowEdit.selectionPlaced tc u rt' t z = RowEdit.selectionPlaced tc s rt t z) :
    held.qualified tc u rt' b h = held.qualified tc s rt b h := by
  unfold Held.qualified
  cases hs : held.sel? with
  | none =>
    cases hd : b.decl? h.name with
    | none => rfl
    | some p =>
      obtain ⟨t, mode⟩ := p
      cases mode <;> rfl
  | some z =>
    cases hd : b.decl? h.name with
    | none => rfl
    | some p =>
      obtain ⟨t, mode⟩ := p
      cases mode
      · rfl
      · simp only [(eq t z hs).1, (eq t z hs).2]

/-- A location that selects a place outside every frozen value steps into none. -/
theorem known_direct {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (nd : .deref ∉ l.known.steps) (holds : locHolds tc val s act l ts base = true)
    {q0 : Place} (hq0 : q0 ∈ ts ∨ base.map RunBase.toPlace = some q0) (nf : q0.root.isFrozen = false) :
    .content ∉ l.known.steps := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  exact Joins.no_content (fun _ m eq => nd (eq ▸ m)) encl hq0 nf

/-- A resolved location that selects a place starts under that place's root
where the place is of no frozen value. -/
theorem known_start {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (nd : .deref ∉ l.known.steps)
    (rooted : ∀ z, rootSel s act l.known.root = some z → Rooted (selRoot z) z)
    (holds : locHolds tc val s act l ts base = true) {q0 : Place} (hq0 : q0 ∈ ts ∨ base.map RunBase.toPlace = some q0) :
    ∃ z, rootSel s act l.known.root = some z ∧
      ∀ q, (q ∈ ts ∨ base.map RunBase.toPlace = some q) → q.root.isFrozen = false → q.root = selRoot z := by
  have encl := Joins.enclosed_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  cases hz : rootSel s act l.known.root with
  | none =>
    rw [hz, stuck_fold] at encl
    exact (not_enclosed hq0 encl).elim
  | some z0 =>
    rw [hz] at encl
    cases hc : l.known.steps.foldl (ovStep tc val s) (some z0) with
    | none =>
      rw [hc] at encl
      exact (not_enclosed hq0 encl).elim
    | some fin =>
      rw [hc] at encl
      exact ⟨z0, rfl, fun _ hq nf =>
        enclosed_root (fold_rooted _ (rooted z0 hz) nd (known_direct nd holds hq nf) hc) encl.outside hq nf⟩

/-- The known path's typing reads the root types at the root of what the
location selects alone. -/
theorem knownTyped_root {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (nd : .deref ∉ l.known.steps)
    (rooted : ∀ z, rootSel s act l.known.root = some z → Rooted (selRoot z) z)
    (holds : locHolds tc val s act l ts base = true) {q0 : Place} (hq0 : q0 ∈ ts ∨ base.map RunBase.toPlace = some q0)
    (nf : q0.root.isFrozen = false) (agree : rt' q0.root = rt q0.root) :
    l.knownTyped tc val s rt' act = l.knownTyped tc val s rt act := by
  obtain ⟨z, hz, eq⟩ := known_start nd rooted holds hq0
  unfold Loc.knownTyped
  rw [hz]
  exact basesTyped_rt (by rw [← eq q0 hq0 nf]; exact agree) _ (rooted z hz) nd (known_direct nd holds hq0 nf)

/-- The known path's typing, under root types that agree but at state roots,
of a location selecting targets none of which is state; its root is no
statement binding's. -/
theorem knownTyped_rt {act : ActId} {l : Loc Ty} {ts : List Place} {base : Option RunBase}
    (nd : .deref ∉ l.known.steps) (wf : rangesWellFormed s = true)
    (holds : locHolds tc val s act l ts base = true)
    (outside : ∀ q, (q ∈ ts ∨ base.map RunBase.toPlace = some q) → ∀ o, q.root ≠ .state o)
    {q0 : Place} (hq0 : q0 ∈ ts ∨ base.map RunBase.toPlace = some q0) (nf : q0.root.isFrozen = false)
    (agree : ∀ r, (∀ o, r ≠ .state o) → rt' r = rt r) :
    l.knownTyped tc val s rt' act = l.knownTyped tc val s rt act ∧ ∀ x, l.known.root ≠ .state x := by
  have rooted : ∀ z, rootSel s act l.known.root = some z → Rooted (selRoot z) z :=
    fun _ hz => start_rooted wf hz
  refine ⟨knownTyped_root nd rooted holds hq0 nf (agree _ (outside q0 hq0)), fun x hx => ?_⟩
  obtain ⟨z, hz, eq⟩ := known_start nd rooted holds hq0
  have ns : ∀ o, selRoot z ≠ .state o := fun o e => outside q0 hq0 o ((eq q0 hq0 nf).trans e)
  rw [hx] at hz
  simp only [rootSel] at hz
  split at hz <;> cases hz
  exact ns _ rfl

/-- The typing below a cover's target identity reads the root types at the
root of what the reference selects alone. -/
theorem typedBelow_root {G : TargetMap} {l : Loc Ty} {held : Held} (suffix : l.suffixResolved)
    {q0 : Place} (hq0 : q0 ∈ held.targets.getD [] ∨ held.basePlace = some q0) (nf : q0.root.isFrozen = false)
    (agree : rt' q0.root = rt q0.root)
    (tb : l.typedBelow tc val s rt G held = true) : l.typedBelow tc val s rt' G held = true := by
  cases l with
  | path p => simp [Loc.typedBelow, Loc.readsBelow]
  | cover a t suf _ =>
    have sfx : .deref ∉ suf := suffix
    unfold Loc.typedBelow Loc.readsBelow at tb ⊢
    cases hg : G t with
    | none => simp [hg] at tb
    | some start =>
      simp only [hg, Bool.and_eq_true] at tb ⊢
      obtain ⟨⟨wf, walkOk⟩, bases⟩ := tb
      refine ⟨⟨wf, walkOk⟩, ?_⟩
      cases hwalk : stepsFrom tc val s start suf with
      | none => simp [hwalk] at walkOk
      | some walk =>
        simp only [hwalk] at walkOk
        cases ht : held.targets with
        | none => simp [ht] at walkOk
        | some ts =>
          simp only [ht, Option.any_some] at walkOk
          have r0 := wellFormed_rooted wf
          have raw := RowBinding.formation_raw suf (some start) hwalk
          have hq : q0 ∈ ts ∨ held.basePlace = some q0 := by rw [ht] at hq0; exact hq0
          have enc : Joins.Encloses (suf.foldl (ovStep tc val s) (some start)) ts held.base := by
            rw [show suf.foldl (ovStep tc val s) (some start) = some walk from raw]
            exact Joins.encloses_of_capture walkOk
          have direct : .content ∉ suf := Joins.no_content (fun _ m eq => sfx (eq ▸ m)) enc hq nf
          have rw' : Rooted (selRoot start) walk := fold_rooted suf r0 sfx direct raw
          have eq : q0.root = selRoot start := capture_root rw' walkOk hq
          have here : rt' (selRoot start) = rt (selRoot start) := by rw [← eq]; exact agree
          rw [basesTyped_rt here suf r0 sfx direct]
          exact bases

/-- A witness under root types that agree at the root of what the reference
selects. -/
theorem witness_root {act : ActId} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved)
    (rooted : ∀ z, rootSel s act w.loc.known.root = some z → Rooted (selRoot z) z)
    (agree : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → rt' q.root = rt q.root) :
    w.Witness tc val act G s rt' b h := by
  obtain ⟨⟨stored, targets, member, holds, qualified, known⟩, below⟩ := hw
  have nd : .deref ∉ w.loc.known.steps := fun m => resolved _ m rfl
  obtain ⟨q0, hq0⟩ : ∃ q, q ∈ w.targets ∨ w.held.basePlace = some q := by
    cases hh : w.held with
    | owned v => rw [hh] at targets; cases targets
    | ref p =>
      rw [hh] at targets
      exact ⟨p, .inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)⟩
    | range b' es => exact ⟨b', .inr rfl⟩
  have chosen : ∀ z, w.held.sel? = some z → rt' (selRoot z) = rt (selRoot z) := by
    intro z hz
    cases hh : w.held with
    | owned v => rw [hh] at hz; cases hz
    | ref p =>
      rw [hh] at hz targets
      cases hz
      exact agree p (.inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p))
    | range b' es =>
      rw [hh] at hz
      cases hz
      exact agree b' (.inr (by rw [hh]; rfl))
  refine ⟨⟨stored, targets, member, holds, ?_, ?_⟩,
    typedBelow_root suffix (by rw [targets]; exact hq0) (out.all q0 hq0) (agree q0 hq0) below⟩
  · rw [qualified_congr (u := s) (rt' := rt') (rt := rt) (fun t z hz =>
      ⟨selectionTyped_rt (chosen z hz) t, selectionPlaced_rt (chosen z hz) t⟩)]
    exact qualified
  · rw [knownTyped_root nd rooted holds hq0 (out.all q0 hq0) (agree q0 hq0)]
    exact known

/-- The typing below a cover's target identity, in a store that agrees at
every typed root. -/
theorem typedBelow_store {G : TargetMap} {l : Loc Ty} {held : Held}
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r) (suffix : l.suffixResolved)
    (tb : l.typedBelow tc val s rt G held = true) : l.typedBelow tc val u rt G held = true := by
  cases l with
  | path p => simp [Loc.typedBelow, Loc.readsBelow]
  | cover a t suf _ =>
    have sfx : .deref ∉ suf := suffix
    unfold Loc.typedBelow Loc.readsBelow at tb ⊢
    cases hg : G t with
    | none => simp [hg] at tb
    | some start =>
      simp only [hg, Bool.and_eq_true] at tb ⊢
      obtain ⟨⟨wf, walkOk⟩, bases⟩ := tb
      obtain ⟨_, bases', after⟩ := RowBinding.walk_eq same suf (some start) sfx bases
      have next : stepsFrom tc val u start suf = stepsFrom tc val s start suf := after
      exact ⟨⟨wf, by rw [next]; exact walkOk⟩, bases'⟩

/-- A witness under root types that agree but at state roots, of a reference
that selects no state. -/
theorem witness_rt {act : ActId} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved)
    (wf : rangesWellFormed s = true)
    (outside : ∀ q, (q ∈ w.held.targets.getD [] ∨ w.held.basePlace = some q) → ∀ o, q.root ≠ .state o)
    (agree : ∀ r, (∀ o, r ≠ .state o) → rt' r = rt r) :
    w.Witness tc val act G s rt' b h ∧ ∀ x, w.loc.known.root ≠ .state x := by
  have targets := hw.1.2.1
  have away : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → ∀ o, q.root ≠ .state o :=
    fun q hq => outside q (by rw [targets]; exact hq)
  refine ⟨witness_root hw out resolved suffix (fun _ hz => start_rooted wf hz) fun q hq => agree _ (away q hq), ?_⟩
  obtain ⟨q0, hq0⟩ : ∃ q, q ∈ w.targets ∨ w.held.basePlace = some q := by
    cases hh : w.held with
    | owned v => rw [hh] at targets; cases targets
    | ref p =>
      rw [hh] at targets
      exact ⟨p, .inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)⟩
    | range b' es => exact ⟨b', .inr rfl⟩
  exact (knownTyped_rt (rt' := rt') (fun m => resolved _ m rfl) wf hw.1.2.2.2.1 away hq0 (out.all q0 hq0) agree).2

/-- A witness in a store that agrees at every typed root, at the holder's
binding and at what the location's root reads. -/
theorem witness_store {act : ActId} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved)
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r)
    (stored : u.root? (.binding act h.name) = s.root? (.binding act h.name))
    (root : rootSel u act w.loc.known.root = rootSel s act w.loc.known.root) :
    w.Witness tc val act G u rt b h := by
  obtain ⟨⟨st, targets, member, holds, qualified, known⟩, below⟩ := hw
  have nd : .deref ∉ w.loc.known.steps := fun m => resolved _ m rfl
  obtain ⟨known', holds'⟩ := RowBinding.known_eq same root nd out.all known holds
  refine ⟨⟨by rw [stored]; exact st, targets, member, holds', ?_, known'⟩, typedBelow_store same suffix below⟩
  rw [qualified_congr (u := u) (s := s) (rt' := rt) (rt := rt)
    (fun t z _ => ⟨RowBinding.selection_type_eq same z t, RowBinding.placed_type_eq same z t⟩)]
  exact qualified

/-- A witness in a store, and under root types, that agree at the roots of what
the reference selects, at the holder's binding and at what the location's root
reads. -/
theorem witness_on {act : ActId} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved)
    (wf : rangesWellFormed s = true)
    (same : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → u.root? q.root = s.root? q.root)
    (types : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → rt' q.root = rt q.root)
    (stored : u.root? (.binding act h.name) = s.root? (.binding act h.name))
    (root : rootSel u act w.loc.known.root = rootSel s act w.loc.known.root) :
    w.Witness tc val act G u rt' b h := by
  classical
  let near : Root → Prop := fun r => ∃ q, (q ∈ w.targets ∨ w.held.basePlace = some q) ∧ q.root = r
  let rt0 : Root → Option Ty := fun r => if near r then rt r else none
  have inside : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → rt0 q.root = rt q.root :=
    fun q hq => ite_eq_left ⟨q, hq, rfl⟩
  have rooted : ∀ z, rootSel s act w.loc.known.root = some z → Rooted (selRoot z) z :=
    fun _ hz => start_rooted wf hz
  have before := witness_root (rt' := rt0) hw out resolved suffix rooted inside
  have after := witness_store (u := u) before out resolved suffix (fun r some => by
    by_cases here : near r
    · obtain ⟨q, hq, rfl⟩ := here
      exact same q hq
    · rw [show rt0 r = none from ite_eq_right here] at some
      cases some) stored root
  exact witness_root after out resolved suffix (fun z hz => rooted z (root.symm.trans hz))
    fun q hq => (types q hq).trans (inside q hq).symm

/-- What a reference selects, in a store that agrees at every typed root and at
the activation's bindings, under root types that agree where it selects. -/
theorem known_moved {act : ActId} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Known tc val act s rt b h) (out : w.Outside) (nd : .deref ∉ w.loc.known.steps) (wf : rangesWellFormed s = true)
    (agree : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → rt' q.root = rt q.root)
    (same : ∀ r, (rt' r).isSome = true → u.root? r = s.root? r)
    (own : ∀ x, u.root? (.binding act x) = s.root? (.binding act x)) : w.Known tc val act u rt' b h := by
  obtain ⟨stored, targets, member, holds, qualified, known⟩ := hw
  obtain ⟨q0, hq0⟩ : ∃ q, q ∈ w.targets ∨ w.held.basePlace = some q := by
    cases hh : w.held with
    | owned v => rw [hh] at targets; cases targets
    | ref p =>
      rw [hh] at targets
      exact ⟨p, .inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self _)⟩
    | range b' es => exact ⟨b', .inr rfl⟩
  have root : rootSel u act w.loc.known.root = rootSel s act w.loc.known.root := by
    cases w.loc.known.root <;> simp only [rootSel, own]
  rw [← knownTyped_root (rt' := rt') nd (fun _ hz => start_rooted wf hz) holds hq0 (out.all q0 hq0)
    (agree q0 hq0)] at known
  obtain ⟨known', holds'⟩ := RowBinding.known_eq same root nd out.all known holds
  refine ⟨by rw [own]; exact stored, targets, member, holds', ?_, known'⟩
  rw [qualified_congr (u := u) (s := s) (rt' := rt') (rt := rt) fun t z hz => ?_]
  · exact qualified
  · rw [RowBinding.selection_type_eq same z t, RowBinding.placed_type_eq same z t]
    refine (fun agree => ⟨selectionTyped_rt agree t, selectionPlaced_rt agree t⟩ :
      rt' (selRoot z) = rt (selRoot z) → _) ?_
    cases hh : w.held with
    | owned v => rw [hh] at hz; cases hz
    | ref p =>
      rw [hh] at hz targets
      cases hz
      exact agree p (.inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self _))
    | range b' es =>
      rw [hh] at hz
      cases hz
      exact agree b' (.inr (by rw [hh]; rfl))

/-- A witness of a reference that selects no state, carried to a store that
changes only the binding `n` of its activation, a binding no root type
covers, under root types that agree but at state roots. -/
theorem witness_moved {act : ActId} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {w : RowSelection Ty}
    {ns : List String} (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc)
    (suffix : w.loc.suffixResolved) (wf : rangesWellFormed s = true)
    (outside : ∀ q, (q ∈ w.held.targets.getD [] ∨ w.held.basePlace = some q) → ∀ o, q.root ≠ .state o)
    (agree : ∀ r, (∀ o, r ≠ .state o) → rt' r = rt r)
    (kept : ∀ r, (∀ n ∈ ns, r ≠ .binding act n) → u.root? r = s.root? r)
    (untyped : ∀ n ∈ ns, rt' (.binding act n) = none) (named : h.name ∉ ns) (entries : ∀ y, entryName y ∉ ns) :
    w.Witness tc val act G u rt' b h := by
  obtain ⟨hw', notState⟩ := witness_rt hw out resolved suffix wf outside agree
  refine witness_store hw' out resolved suffix ?_ (kept _ fun n hn e => named (by rw [(Root.binding.inj e).2]; exact hn)) ?_
  · intro r typed
    apply kept
    intro n hn e
    rw [e, untyped n hn] at typed
    cases typed
  · cases hr : w.loc.known.root with
    | binding x => rfl
    | constant c => rfl
    | refParam y =>
      simp only [rootSel, kept (.binding act (entryName y)) fun n hn e => entries y (by rw [(Root.binding.inj e).2]; exact hn)]
    | state y => exact absurd hr (notState y)

end Rooted

/-! ## The walk along an event -/

section Walk
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem split_at {α : Type} (l : List α) (k : Nat) (lt : k < l.length) :
    ∃ left a right, l = left ++ a :: right ∧ left.length = k :=
  ⟨l.take k, l[k], l.drop (k + 1), by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop],
    by rw [List.length_take]; omega⟩

/-- The witness of holder `h` in store `s`, under the map `G`, with the
stack's root types in `s`. -/
abbrev WitnessIn (d : RowInput C P Ty) (G : TargetMap) (s : Store) (h : Holder Ty)
    (w : RowSelection Ty) : Prop :=
  w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s (d.R.rootTy d.st.frames s) d.b h

/-- Holder `h` has a witness in store `s`, or its reference is into a frozen
value, where no access writes [SHARE-1]. -/
abbrev WitnessedAt (d : RowInput C P Ty) (G : TargetMap) (s : Store) (h : Holder Ty) : Prop :=
  HeldFrozen s d.f.act d.b h ∨ ∃ w, WitnessIn d G s h w

/-- `WitnessedAt` of every valid holder of state `a`. -/
abbrev Witnessed (d : RowInput C P Ty) (G : TargetMap) (s : Store) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → WitnessedAt d G s h

/-- A holder valid before and after the event `e` after `pre`, and one it
writes no reference to. -/
def Carried (d : RowInput C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) (h : Holder Ty) : Prop :=
  h ∈ (d.captures pre).input.holders ∧ h.invalid = none ∧
    h ∈ (evStep d.context (d.captures pre).input e).1.holders ∧ h.name ∉ refWrites e

/-- `RowEditAccess.Reaches` in the store before access `j` of the event after
`pre`. -/
def ReachesAt (d : RowInput C P Ty) (pre : List (Ev Ty)) (j : Nat) (h : Holder Ty)
    (s : List (StepR Ty)) : Prop :=
  ∀ t, d.snapshot ((d.captures pre).accesses + j) = some t →
    RowEditAccess.Reaches d.R.tc (d.R.val d.m d.f) t d.f.act h s

/-- A holder the access theorems carry across the first `n` accesses of the
event `e` after `pre`: valid before the event, one the event writes no
reference to and an end take keeps, with the judgment's answers for each of
those accesses an end take's window edits leave out. A later access of the
event may end it: an assignment's write may end the reference it goes
through. -/
def Passes (d : RowInput C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) (n : Nat) (h : Holder Ty) : Prop :=
  h ∈ (d.captures pre).input.holders ∧ h.invalid = none ∧ h.name ∉ refWrites e ∧
    (∀ p dest, e = .pop p dest → h ∈ (evStep d.context (d.captures pre).input e).1.holders) ∧
    ∀ j < n, ∀ sa, (evAccesses d.widths d.context (d.captures pre).input pre.length e)[j]? = some sa →
      (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
      ∀ l' ∈ sa.locs, RowEditAccess.Answers d.context h sa l' (ReachesAt d pre j h)

variable {d : RowInput C P Ty} {G : TargetMap}

theorem Passes.mono {pre : List (Ev Ty)} {e : Ev Ty} {n m : Nat} {h : Holder Ty} (le : m ≤ n)
    (hp : Passes d pre e n h) : Passes d pre e m h :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun j hj => hp.2.2.2.2 j (Nat.lt_of_lt_of_le hj le)⟩

/-- A holder that survives the event has the answers at all of its accesses. -/
theorem passes_of_carried {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    {h : Holder Ty} (hc : Carried d pre e h) (n : Nat) : Passes d pre e n h := by
  obtain ⟨member, valid, survives, free⟩ := hc
  refine ⟨member, valid, free, fun _ _ _ => survives, fun j _ sa hj popOnly => ?_⟩
  exact RowEditAccess.answers_of_survives events (List.mem_of_getElem? hj) popOnly survives valid

/-- The answers at the accesses before one give the holder's `Passes`. -/
theorem passes_of {pre : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    {h : Holder Ty} (member : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (free : h.name ∉ refWrites e)
    (popKept : ∀ p dest, e = .pop p dest → h ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (answers : ∀ y ∈ left, ∀ l' ∈ y.locs, ∀ reach, RowEditAccess.Answers d.context h y l' reach) :
    Passes d pre e left.length h := by
  refine ⟨member, valid, free, popKept, fun j hj y hy _ l' hl' => answers y ?_ l' hl' _⟩
  rw [inside, List.getElem?_append_left hj] at hy
  exact List.mem_of_getElem? hy

theorem clean_at {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post) :
    (evStep d.context (d.captures pre).input e).2 = [] := by
  have ok := event_not_rejected d.reached.1.1 d.nodeAtRow pre e _ (d.whole_split events)
  rw [← (d.capturePositions pre).2.2.1] at ok
  exact ok

/-- The argument premise at an event of the node (`argumentsApart`). -/
theorem args_apart_at {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post) :
    argumentsApart d.context (d.captures pre).input e = true := by
  have args := d.reached.1.2.2.1
  unfold programArgsApart at args
  have hfn := (List.getElem?_eq_some_iff.mp d.body).1
  have hj := (List.getElem?_eq_some_iff.mp d.atWhole).1
  have af := List.all_eq_true.mp args d.fn (List.mem_range.mpr hfn)
  simp only [d.body] at af
  have aj := List.all_eq_true.mp af d.j (List.mem_range.mpr hj)
  simp only [Realized.ins_of_stateAt d.body d.state, d.atWhole, Option.bind_some, id] at aj
  change nodeArgsApart d.context d.input d.whole.evs = true at aj
  rw [d.whole_split events] at aj
  rw [(d.capturePositions pre).2.2.1]
  exact nodeArgs_split d.context pre d.input e _ aj

/-- OP-11's premise at an exchange: no possible pair of its targets overlaps
(`exchangeTargetsApart`). -/
theorem exchange_kept_at {pre post : List (Ev Ty)} {p q : RPlace Ty}
    (events : d.node.evs = pre ++ .swap p q :: post) :
    ∀ l ∈ resolve (d.captures pre).input p, ∀ m ∈ resolve (d.captures pre).input q,
      exchangeVerdict d.context.tc d.context.proves l m ≠ .overlap := by
  have a := args_apart_at events
  unfold argumentsApart at a
  have k : exchangeTargetsApart d.context (d.captures pre).input p q = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2).1
  intro l hl m hm
  have pair := List.all_eq_true.mp k (l, m)
    (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨m, hm, rfl⟩⟩)
  simpa [bne] using pair

/-- Every claim access before an access records a value with no targets. -/
theorem access_claims (x : RowAccess d.toRowRun) :
    ∀ a value, RowEvent.access a value ∈ x.prior → a.claim = true →
      (value.bind Held.targets).isNone = true := by
  obtain ⟨tail, hm⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  exact fun a value mem => d.claims a value (hm ▸ List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))

/-- The accesses of an event lie among those of the row. -/
theorem event_accesses_le {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post) :
    (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length ≤
      (RowEvent.accesses d.events).length := by
  obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
  rw [d.toRowRun.access_count, events, splitAt (e :: post), hi, hn, List.length_append]
  simp only [nodeAccessesFrom, List.length_append]
  omega

omit [DecidableEq Ty] in
/-- A location that enters no frozen value was extended by no step that does. -/
theorem extend_outside {l : Loc Ty} {steps : List (StepR Ty)} (h : (l.extend steps).throughContent = false) :
    .content ∉ steps := by
  intro mem
  cases l <;> simp only [Loc.extend, Loc.throughContent, RPlace.extend, List.any_append, Bool.or_eq_false_iff] at h
  · exact List.any_eq_false.mp h.2 _ mem rfl
  · exact List.any_eq_false.mp h.2.2.2 _ mem rfl

/-- A read at a place written through a reference shows that the steps after
its referent step reach a place, where they enter no frozen value, in the store before the next access: the
read's own fresh resolution walks them from what the reference selects, and a
read leaves the store. -/
theorem read_reaches {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (events : d.node.evs = pre ++ e :: post)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (plain : sa.isWord = false) (read : sa.kind = .read) {q : RPlace Ty} (hq : sa.place = some q) {steps : List (StepR Ty)}
    {h : Holder Ty} (shape : q = ⟨.binding h.name, .deref :: steps⟩) (ref : d.context.body.isRef h.name = true)
    (outside : ∀ l ∈ sa.locs, .content ∉ steps) :
    ReachesAt d pre (left.length + 1) h steps := by
  intro t ht y hy
  have total := event_accesses_le events
  rw [inside, List.length_append, List.length_cons] at total
  obtain ⟨x, count⟩ := d.toRowRun.access_at ((d.captures pre).accesses + left.length) (by omega)
  have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, inside, count⟩
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 pre e sa atEvent
  have matched := facts.2.1
  obtain ⟨_, l₀, member, _⟩ := RowOwners.match_loc matched plain
  have kind := (matched_kind matched).1
  have next := x.snapshot_after
  rw [count, x.advance.read_store (kind.trans read), Nat.add_assoc] at next
  obtain rfl : t = x.before := Option.some.inj (ht.symm.trans next)
  obtain ⟨sel, _, here, fresh, _⟩ := facts.2.2.2.1 q hq
  subst shape
  obtain ⟨ks, stored⟩ : ∃ ks, x.before.root? (.binding d.f.act h.name) = some (y.capture ks) := by
    cases found : x.before.root? (.binding d.f.act h.name) with
    | none => rw [found] at hy; cases hy
    | some held =>
      rw [found] at hy
      cases held with
      | owned v => cases hy
      | ref z ks => cases hy; exact ⟨ks, rfl⟩
      | range b es ks => cases hy; exact ⟨ks, rfl⟩
  have fold := held_fold ref stored
    (RowBinding.prefix_newest x.path (access_claims x) d.f.act h.name stored) fresh
  exact ⟨fresh_no_deref _ _ fold, outside l₀ member, sel, RowEdit.fresh_fold _ _ fold, List.ne_nil_of_mem here⟩

private theorem before_last {α : Type} {A : List α} {a b c y : α} {j : Nat}
    (h : (A ++ [a, b, c])[j]? = some y) : y ∈ A ∨ y = a ∨ y = b ∨ (y = c ∧ j = A.length + 2) := by
  rcases Nat.lt_or_ge j A.length with lt | ge
  · rw [List.getElem?_append_left lt] at h
    exact .inl (List.mem_of_getElem? h)
  · rw [List.getElem?_append_right ge] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [Nat.add_sub_cancel_left] at h
    match k, h with
    | 0, h => exact .inr (.inl (Option.some.inj h).symm)
    | 1, h => exact .inr (.inr (.inl (Option.some.inj h).symm))
    | 2, h => exact .inr (.inr (.inr ⟨(Option.some.inj h).symm, rfl⟩))
    | k + 3, h => simp at h

/-- The reference a non-read access at a written place goes through is one
the access theorems carry up to the access: an atomic update's target and an
exchange's first write follow reads only, an assignment's write follows the
uses of its operands, which leave that reference valid [OWN-1, REF-2], and an
exchange's second write follows its first, which OP-11's premise keeps equal to
or apart from each place the second operand may name, so that it removes no
place the reference selects (`RowComparison.noProper_of_reached`). A
consumption of an operand goes through no reference (`unheld_of_consumed`). -/
theorem held_passes {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (events : d.node.evs = pre ++ e :: post)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (nonread : sa.kind ≠ .read) (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    {q0 : RPlace Ty} (hp : sa.place = some q0) {r : String} (hr : holderOf d.context q0 = some r) :
    ∃ h, (d.captures pre).input.holders.find? (·.name == r) = some h ∧ Passes d pre e left.length h := by
  have clean := clean_at events
  have good := RowEdit.prefix_good (d := d.toRowRun) ⟨e :: post, events.symm⟩
  have facts := RowEditEvents.ev_facts d events
  have inside0 := inside
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  have unmoved : Leaf.use q0 .move ∉ e.operands := fun m => by
    have ok := Occupancy.moved_operands_ok d.context _ good.liveNodup e clean q0 m
    rw [unheld_of_consumed ok] at hr
    cases hr
  have lift : ∀ {b : AState Ty} {evs : List (InvEv (Loc Ty) String)},
      RowEditEvents.Steps d.context (d.captures pre).input b evs →
      ∀ {h : Holder Ty}, b.holders.find? (·.name == r) = some h → h.invalid = none →
      (d.captures pre).input.holders.find? (·.name == r) = some h ∧ h ∈ (d.captures pre).input.holders ∧
        ∀ ev ∈ evs, ∀ l ∈ h.targets, invalidates (staticRel d.context) ev l = false := by
    intro b evs steps h found valid
    obtain ⟨member, passed⟩ := steps.survive valid (List.mem_of_find?_eq_some found)
    have named : h.name = r := by simpa using List.find?_some found
    refine ⟨?_, member, passed⟩
    rw [← named]
    exact good.holders.lookup member
  by_cases ha : ∃ p s, e = .assign p s
  · obtain ⟨p, s, rfl⟩ := ha
    obtain ⟨cleanU, _, _, _⟩ := RowEditEvents.assign_shape d.context _ p s clean
    obtain ⟨evsU, sU, infoU⟩ := RowEditEvents.useLeaves_steps d.context _ s.leaves cleanU
    simp only [evAccesses] at inside
    rcases split_or inside.symm with mem | ⟨c', hl, hy⟩
    · exfalso
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨l, hl, m⟩ := List.mem_flatMap.mp mem
          exact unmoved (moved_leaf d.context _ hl sa m nonread q0 hp)
        · exact nonread (RowEditEvents.allRead_resolveAccesses _ _ _ sa mem)
      · split at mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact nonread rfl
          · cases hp
        · simp at mem
    · rcases c' with _ | ⟨c1, c'⟩
      · simp only [List.nil_append, List.cons.injEq] at hy
        obtain ⟨rfl, _⟩ := hy
        cases hp
        obtain ⟨h, found, valid⟩ := held_valid (assign_held clean hr) hr
        obtain ⟨found', member, passed⟩ := lift sU found valid
        refine ⟨h, found', passes_of inside0 member valid (by simp [refWrites, Ev.boundRefs, Ev.begun])
          (fun _ _ he => by cases he) ?_⟩
        intro y hy
        rw [hl, List.append_nil] at hy
        rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy
          · intro l' hl' _
            exact RowEditAccess.Answers.of_passed passed
              (RowEditEvents.leaves_cert d.context _ .join s.leaves evsU infoU y hy l' hl')
          · exact answers_read (RowEditEvents.allRead_resolveAccesses _ _ _ y hy)
        · split at hy
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact answers_read rfl
            · intro l' hl' _
              have hnone := facts.machine _ (RowEditEvents.machine_tempName "old" pre.length)
              exact RowEditAccess.Answers.of_passed (evs := []) (by simp)
                (RowEditEvents.untyped_binder_cert (e := .join) (fun t h => by rw [hnone] at h; cases h)
                  (Or.inr (Or.inr (Or.inr ⟨hnone, RowEditEvents.temp_not_entry "old" pre.length 'o' ['l', 'd']
                    rfl (by decide)⟩))) _ rfl l' hl')
          · simp at hy
      · simp at hy
  by_cases hu : ∃ p f args ws, e = .update p f args ws
  · obtain ⟨p, f, args, ws, rfl⟩ := hu
    simp only [evAccesses, List.append_assoc, List.singleton_append] at inside
    rcases split_or inside.symm with mem | ⟨c', hl, hy⟩
    · exact (nonread (RowEditEvents.allRead_resolveAccesses _ _ _ sa mem)).elim
    · rcases c' with _ | ⟨c1, c'⟩
      · simp only [List.nil_append, List.cons.injEq] at hy
        obtain ⟨rfl, _⟩ := hy
        cases hp
        obtain ⟨h, found, valid⟩ := held_valid (update_checked clean) hr
        refine ⟨h, found, passes_of inside0 (List.mem_of_find?_eq_some found) valid
          (by simp [refWrites, Ev.boundRefs, Ev.begun]) (fun _ _ he => by cases he) ?_⟩
        intro y hy
        rw [hl, List.append_nil] at hy
        exact answers_read (RowEditEvents.allRead_resolveAccesses _ _ _ y hy)
      · simp only [List.cons_append, List.cons.injEq] at hy
        have inArgs : sa ∈ c' ++ sa :: right := by simp
        rw [← hy.2] at inArgs
        exfalso
        obtain ⟨arg, harg, m⟩ := List.mem_flatMap.mp inArgs
        cases arg with
        | own l =>
          have hl : l ∈ ownOperands args := List.mem_filterMap.mpr ⟨.own l, harg, rfl⟩
          exact unmoved (moved_leaf (ls := (Ev.update p f args ws).operands) d.context _ hl sa m nonread q0 hp)
        | ref q => exact nonread (RowEditEvents.allRead_resolveAccesses _ _ _ sa m)
  by_cases hs : ∃ p q, e = .swap p q
  · obtain ⟨p, q, rfl⟩ := hs
    simp only [evAccesses] at inside
    rcases split_or inside.symm with mem | ⟨c', hl, hy⟩
    · rcases List.mem_append.mp mem with m | m <;>
        exact (nonread (RowEditEvents.allRead_resolveAccesses _ _ _ sa m)).elim
    · rcases c' with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, c'⟩⟩⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hy
        exact (nonread (by rw [← hy.1])).elim
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
        exact (nonread (by rw [← hy.2.1])).elim
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
        obtain ⟨rfl, rfl, rfl, _⟩ := hy
        cases hp
        obtain ⟨h, found, valid⟩ := held_valid (swap_checked clean) hr
        refine ⟨h, found, passes_of inside0 (List.mem_of_find?_eq_some found) valid
          (by simp [refWrites, Ev.boundRefs, Ev.begun]) (fun _ _ he => by cases he) ?_⟩
        intro y hy
        rw [hl] at hy
        rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy <;>
            exact answers_read (RowEditEvents.allRead_resolveAccesses _ _ _ y hy)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact answers_read rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
        obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hy
        cases hp
        obtain ⟨h, found, valid⟩ := held_valid (swap_second_checked clean) hr
        have member := List.mem_of_find?_eq_some found
        have named : h.name = r := by simpa using List.find?_some found
        obtain ⟨steps, shape, ref⟩ := RowBinding.holder_shape hr
        refine ⟨h, found, member, valid, by simp [refWrites, Ev.boundRefs, Ev.begun], fun _ _ he => (by cases he),
          fun j hj y hy _ l' hl' => ?_⟩
        rw [inside0, List.getElem?_append_left hj, hl] at hy
        rcases before_last hy with hy | rfl | rfl | ⟨rfl, rfl⟩
        · refine answers_read ?_ l' hl' _
          rcases List.mem_append.mp hy with hy | hy <;>
            exact RowEditEvents.allRead_resolveAccesses _ _ _ y hy
        · exact answers_read rfl l' hl' _
        · exact answers_read rfl l' hl' _
        · refine ⟨fun _ => .inr (.inl ⟨steps, ?_, fun l mem => ?_⟩), fun w => by simp at w⟩
          · have reached := read_reaches (h := h) (steps := steps) events
              (sa := ⟨.read, resolve (d.captures pre).input q0, false, some q0, none⟩)
              (left := (resolveAccesses d.widths d.context (d.captures pre).input p ++
                resolveAccesses d.widths d.context (d.captures pre).input q0) ++
                  [⟨.read, resolve (d.captures pre).input p, false, some p, none⟩])
              (right := [⟨.write, resolve (d.captures pre).input p, false, some p, none⟩,
                ⟨.write, resolve (d.captures pre).input q0, false, some q0, none⟩])
              (by simp only [evAccesses, List.append_assoc, List.cons_append, List.nil_append]) rfl rfl rfl
              (by rw [named]; exact shape) (by rw [named]; exact ref) ?_
            · rw [List.length_append] at reached
              exact reached
            · -- the exchange writes the place, so that no location of it enters a frozen value
              intro l mem
              have clear := frozenUnwritten_of_accepted d.reached.1.1 d.body d.atWhole
                (Realized.ins_of_stateAt d.body d.state) (d.whole_split events)
              have clear : writesFrozen d.R.prog (pre.foldl (fun st e => (evStep d.context st e).1) d.input)
                  (.swap p q0) = false := clear
              rw [← (d.capturePositions pre).2.2.1] at clear
              simp only [writesFrozen, Bool.or_eq_false_iff] at clear
              have clear := Bool.eq_false_iff.mpr (List.any_eq_false.mp clear.2 l mem)
              have mem : l ∈ resolve (d.captures pre).input q0 := mem
              simp only [resolve, shape, found, List.mem_map] at mem
              obtain ⟨l₁, _, rfl⟩ := mem
              exact extend_outside clear
          · refine exchange_kept_at events l' hl' _ ?_
            simpa [resolve, shape, found] using
              (List.mem_map.mpr ⟨l, mem, rfl⟩ : l.extend steps ∈ h.targets.map (·.extend steps))
      · simp at hy
  by_cases hpop : ∃ b x, e = .pop b x
  · obtain ⟨b, x, rfl⟩ := hpop
    exfalso
    rcases popOnly b x rfl with read | none
    · exact nonread read
    · rw [none] at hp; cases hp
  exfalso
  exact unmoved (moved_event d.context _ pre.length e (fun p s h => ha ⟨p, s, h⟩)
    (fun p f args ws h => hu ⟨p, f, args, ws, h⟩) (fun p q h => hs ⟨p, q, h⟩) (fun b x h => hpop ⟨b, x, h⟩)
    sa mem nonread q0 hp)

/-- The selection of an access's own location that `RowEditShares` takes,
given the witnesses at the access of the holders carried to it: a whole
binding's, and otherwise one of the place's resolution in the event's input
(`place_selects`), through the witness of the reference it goes through
(`held_passes`). -/
theorem select_at {pre post : List (Ev Ty)} {e : Ev Ty} {x : RowAccess d.toRowRun} {sa : SAccess Ty}
    {left right : List (SAccess Ty)} (events : d.node.evs = pre ++ e :: post)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length)
    (nonread : x.access.kind ≠ .read) (popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    (plain : sa.isWord = false) (carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h) :
    ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧ l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧
      x.access.place ∈ y.places := by
  have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, inside, count⟩
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 pre e sa atEvent
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  have snr : sa.kind ≠ .read := fun h => nonread ((matched_kind facts.2.1).1.trans h)
  cases hp : sa.place with
  | none =>
    obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp (matched_storage facts.2.1 plain)
    obtain ⟨y, rfl⟩ := RowKept.bound_event _ _ _ _ sa mem hp snr l hl
    have conc := (Bool.and_eq_true_iff.mp hit).1
    have place : x.access.place = Place.binding d.f.act y := by
      simpa [bindingLoc, concretizesB, concretize, formationStore, rootSel, Sel.places, Loc.known] using conc
    exact ⟨bindingLoc y, .one (Place.binding d.f.act y), hl, binding_selects y, by simp [place, Sel.places]⟩
  | some p =>
    obtain ⟨sel, _, here, fresh, _⟩ := facts.2.2.2.1 p hp
    have locs : sa.locs = resolve (d.captures pre).input p :=
      placed_event _ _ _ _ (clean_at events) sa mem popOnly snr p hp
    have good := RowEdit.prefix_good (d := d.toRowRun) ⟨e :: post, events.symm⟩
    have lookup : ∀ (name : String) (x' : Sel) (ks : List Place), p.root = .binding name →
        x.before.root? (.binding d.f.act name) = some (x'.capture ks) →
        (boundSoFar d.f.act x.prior).lookup name = none ∨
          (boundSoFar d.f.act x.prior).lookup name = some (some x') :=
      fun name _ _ _ stored => RowBinding.prefix_newest x.path (access_claims x) d.f.act name stored
    have holder : ∀ r, holderOf d.context p = some r → ∃ h,
        (d.captures pre).input.holders.find? (·.name == r) = some h ∧
        (HeldFrozen x.before d.f.act d.context.body h ∨
          ∃ w : RowSelection Ty, w.Witness d.context.tc (d.R.val d.m d.f) d.f.act G x.before
            (d.R.rootTy d.st.frames x.before) d.context.body h) := by
      intro r hr
      obtain ⟨h, found, passes⟩ := held_passes events inside snr popOnly hp hr
      exact ⟨h, found, carried h passes⟩
    obtain ⟨l, hl, selects⟩ := place_selects good (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2 facts.2.2.2.2.1
      holder lookup fresh here (x.unfrozen nonread)
    exact ⟨l, sel, locs ▸ hl, selects, here⟩

/-- What the induction asks beyond the merged theorems: an atomic begin's
write of a binding it names keeps a witness for every carried holder, and the
begin gives each such binding one. -/
structure Obligations (d : RowInput C P Ty) (G : TargetMap) : Prop where
  beginKeeps : ∀ (pre : List (Ev Ty)) (n : String) (p : RPlace Ty) (guard : AtomicHead Ty)
    (post : List (Ev Ty)) (s : Store) (prior : List RowEvent) (x : RowAccess d.toRowRun) (sa : SAccess Ty),
    d.node.evs = pre ++ .atomicBegin n p guard :: post → d.boundary pre s prior →
    x.atEvent pre (.atomicBegin n p guard) sa → x.access.kind ≠ .read →
    Witnessed d G s (d.captures pre).input →
    ∀ h, h ∈ (d.captures pre).input.holders → h.invalid = none →
      h.name ∉ refWrites (.atomicBegin n p guard) → ∀ w, WitnessIn d G x.before h w →
      ∃ w', WitnessIn d G x.after h w'
  beginBinds : ∀ (pre : List (Ev Ty)) (n : String) (p : RPlace Ty) (guard : AtomicHead Ty)
    (post : List (Ev Ty)) (s s' : Store) (prior later : List RowEvent),
    d.node.evs = pre ++ .atomicBegin n p guard :: post → d.boundary pre s prior →
    d.boundary (pre ++ [.atomicBegin n p guard]) s' later →
    Witnessed d G s (d.captures pre).input →
    ∀ h ∈ (evStep d.context (d.captures pre).input (.atomicBegin n p guard)).1.holders,
      h.invalid = none → h.name ∈ (Ev.atomicBegin n p guard).begun → ∃ w, WitnessIn d G s' h w

/-- The comparison at an access, from the facts the correspondence gives
there and the judgment's answers on entry. -/
theorem compare_at (d : RowInput C P Ty) {x : RowAccess d.toRowRun} {sa : SAccess Ty}
    (facts : x.factsAt sa) : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act := by
  obtain ⟨_, _, _, _, roots, held, grounds⟩ := facts
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  exact rowComparisonSound Ty d.context (d.R.val d.m d.f) d.m.store x.before d.f.act
    (RowEditAccess.lawful d) entryHeld.1.2.2 held roots
    (d.answers d.strand d.st d.f d.fn d.j d.running d.point _ (KeyVals.refl _))
    (d.grounded · ·) grounds

/-- The row's final event boundary is the end of the row. -/
private theorem final_boundary (d : RowInput C P Ty) : d.boundary d.node.evs d.store d.events := by
  refine ⟨List.prefix_refl _, d.toRowRun.access_count, ?_⟩
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun u prior => ∃ row,
      RowPrefix d.st.reach d.start d.m.store row u prior ∧
        execRow d.st.reach row u prior = .ok d.store d.events d.ctl)
    ⟨_, .entry, d.result⟩ ?_
  intro row u prior a added next t path move rest _
  exact ⟨next, .step path move, rest⟩

/-- An access that is neither a read nor an atomic begin's keeps the
selection of a holder carried to it and carries its witness: a claim of a
cell's word is `word_keeps`'s, an end take's write of its window is
`RowPopShares`'s, and every other access is
`RowEditShares`'s, under the judgment's answers for the access
(`RowEditAccess.sharesOfAnswers`) and the selection `select_at` gives. -/
theorem access_edit {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} {left right : List (SAccess Ty)}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length)
    (carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h)
    {h : Holder Ty} (hc : Passes d pre e (left.length + 1) h) {w : RowSelection Ty}
    (hw : WitnessIn d G x.before h w) (read : x.access.kind ≠ .read)
    (notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard) :
    x.KeepsPath h w ∧ WitnessIn d G x.after h w := by
  have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, inside, count⟩
  have prefixFacts := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 pre s prior boundary
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 pre e sa atEvent
  have compare := compare_at d facts
  have shared := shared_of_witnesses atBoundary
  obtain ⟨member, valid, free, popKept, answersAll⟩ := hc
  by_cases word : sa.isWord = true
  · have paths := RowEdit.witness_resolved (d := d.toRowRun) ⟨e :: post, events.symm⟩ member hw.1.2.2.1
    have k := word_keeps read (matched_word facts.2.1 word).2.1 hw.1 paths.1
      (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
    exact ⟨k.1, k.2 G paths.2 hw⟩
  have plain : sa.isWord = false := Bool.eq_false_iff.mpr word
  have here : (evAccesses d.widths d.context (d.captures pre).input pre.length e)[left.length]? = some sa := by
    rw [inside, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
    rw [← count]
    exact x.path.storeBefore
  have answers : (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
      ∀ l' ∈ sa.locs, RowEditAccess.AnswersAt d x h sa l' := by
    intro popOnly l' hl'
    obtain ⟨write, consume⟩ := answersAll left.length (Nat.lt_succ_self _) sa here popOnly l' hl'
    refine ⟨fun w => ?_, consume⟩
    rcases write w with m | ⟨steps, reach, pairs⟩ | rest
    · exact .inl m
    · exact .inr (.inl ⟨steps, reach x.before snap, pairs⟩)
    · exact .inr (.inr rest)
  have named : h.name ∉ e.boundRefs := fun m => free (List.mem_append_left _ m)
  by_cases pop : ∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨p, dest, he, nonread, place⟩ := pop
    subst he
    have roots := pop_roots events boundary atEvent nonread place
    have k := RowPop.rowPopSharesFromInput C P Ty d pre (.pop p dest) s prior G x sa h w boundary prefixFacts
      atEvent facts ⟨p, dest, rfl, nonread, place⟩ compare roots shared member (popKept p dest rfl) valid
      named hw
    exact ⟨k.1, k.2.2⟩
  have popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none := by
    intro p dest he
    by_cases kind : sa.kind = .read
    · exact .inl kind
    · by_cases nowhere : sa.place = none
      · exact .inr nowhere
      · exact absurd ⟨p, dest, he, kind, nowhere⟩ pop
  have beginReads : ∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read :=
    fun n p guard he => absurd he (notBegin n p guard)
  have select := select_at events inside count read popOnly plain carried
  have roots : x.access.kind ≠ .read → d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
    edit_roots (d := d) ⟨pre, e, s, prior, G, x, sa, h, w, boundary, prefixFacts, atEvent, facts, popOnly,
      compare, select, beginReads, shared, member, answers popOnly, valid, named, hw⟩
  have k := RowEditAccess.sharesOfAnswers d pre e s prior G x sa h w boundary prefixFacts atEvent facts
    popOnly compare select roots beginReads shared member (answers popOnly) valid named hw
  exact ⟨k.1, k.2.2⟩

/-- A non-read access writes no binding of a reference its event writes none to:
it is at a typed place, at another whole binding, or in the window of an end
take. -/
theorem reference_kept {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    {s : Store} {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (nonread : x.access.kind ≠ .read)
    {n : String} (ref : d.b.isRef n = true) (free : n ∉ refWrites e) :
    x.access.place.root ≠ .binding d.f.act n := by
  obtain ⟨t, decl⟩ : ∃ t, d.b.decl? n = some (t, .ref) := by
    unfold Body.isRef at ref
    cases h : d.b.decl? n with
    | none => simp [h] at ref
    | some p =>
      obtain ⟨t, m⟩ := p
      cases m with
      | own => simp [h] at ref
      | ref => exact ⟨t, rfl⟩
  have nonown : ∀ u, d.b.decl? n ≠ some (u, .own) := fun u hu => by rw [decl] at hu; cases hu
  obtain ⟨_, left, right, _, inside, _⟩ := id atEvent
  have mem : sa ∈ evAccesses d.widths d.context (d.captures pre).input pre.length e := by rw [inside]; simp
  by_cases pop : ∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨p, dest, rfl, snr, placed⟩ := pop
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
    rcases k.accesses x sa atEvent snr placed with take | shorten
    · obtain ⟨before, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
      obtain ⟨_, _, typed⟩ := RowEditClass.typed_address typed
        (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
      replace typed := (k.take.edit_address (by rw [k.takeKind]; decide) _).symm.trans typed
      rw [← before, ← access] at typed
      exact RowEditAccess.typed_root_apart d typed nonown
    · obtain ⟨before, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      have eq := (congrArg Access.place access).trans k.shortenPlace
      obtain ⟨_, storage⟩ := RowPop.shorten_storage k
      rw [eq]
      exact RowEditAccess.typed_root_apart d (p := k.window) (RowEdit.storage_facts storage).1 nonown
  obtain ⟨_, _, ans⟩ := RowEditAccess.event_answers events
  have place := RowEditAccess.answered_place atEvent (ans sa mem fun p dest he => by
    by_cases read : sa.kind = .read
    · exact .inl read
    · by_cases nowhere : sa.place = none
      · exact .inr nowhere
      · exact absurd ⟨p, dest, he, read, nowhere⟩ pop) nonread
  by_cases word : sa.isWord = true
  · obtain ⟨o, atWord⟩ := Access.word_of (matched_word (x.positions.2 pre e sa atEvent).2.1 word).2.1
    rw [atWord]
    simp
  rcases place (Bool.eq_false_iff.mpr word) with ⟨_, typed⟩ | ⟨y, whole, write⟩
  · exact RowEditAccess.typed_root_apart d typed nonown
  · rw [whole]
    intro eq
    obtain rfl : y = n := (Root.binding.inj eq).2
    rcases write with bound | begun | ⟨u, own⟩ | ⟨none, _⟩
    · exact free (List.mem_append_left _ bound)
    · exact free (List.mem_append_right _ begun)
    · exact nonown u own
    · rw [decl] at none
      cases none

omit [Code C P] [DecidableEq Ty] in
/-- An edit leaves what a binding holds at any other root. -/
theorem root_after {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (move : RowAdvance r row s a added next t) {q : Root} (apart : a.place.root ≠ q) : t.root? q = s.root? q := by
  rcases RowKept.edit_of_advance move with same | ⟨_, edit, _⟩
  · rw [same]
  · rcases edit with same | ⟨v, put⟩
    · rw [same]
    · obtain ⟨_, eq, _⟩ := put_shape put
      rw [eq, Store.root?_setRoot_other _ _ (Ne.symm apart)]

/-- An access leaves a reference into a frozen value where its event writes it
no reference. -/
theorem frozen_step {pre post : List (Ev Ty)} {e : Ev Ty} (events : d.node.evs = pre ++ e :: post)
    {s : Store} {prior : List RowEvent} (boundary : d.boundary pre s prior)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa) (nonread : x.access.kind ≠ .read)
    {h : Holder Ty} (free : h.name ∉ refWrites e) (frozen : HeldFrozen x.before d.f.act d.b h) :
    HeldFrozen x.after d.f.act d.b h := by
  obtain ⟨held, stored, inside, ref⟩ := frozen
  exact ⟨held, (root_after x.advance (reference_kept events boundary atEvent nonread ref free)).trans stored,
    inside, ref⟩

/-- One access carries a witness of a holder carried to it: a read leaves
the store, an atomic begin's binder write is an obligation, and every other
access is `access_edit`'s. -/
theorem access_step (ob : Obligations d G) {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} {left right : List (SAccess Ty)}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right)
    (count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length)
    (carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h)
    {h : Holder Ty} (hc : Passes d pre e (left.length + 1) h) (hw : WitnessedAt d G x.before h) :
    WitnessedAt d G x.after h := by
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
    exact hw
  rcases hw with frozen | ⟨w, hw⟩
  · exact .inl (frozen_step events boundary ⟨post, left, right, events, inside, count⟩ read hc.2.2.1 frozen)
  by_cases opens : ∃ n p guard, e = .atomicBegin n p guard
  · obtain ⟨n, p, guard, rfl⟩ := opens
    obtain ⟨member, valid, free, _, _⟩ := hc
    exact .inr <| ob.beginKeeps pre n p guard post s prior x sa events boundary ⟨post, left, right, events, inside, count⟩
      read atBoundary h member valid free w hw
  exact .inr ⟨w, (access_edit events boundary atBoundary inside count carried hc hw read
    (fun n p guard he => opens ⟨n, p, guard, he⟩)).2⟩

/-- The witnesses at every access of an event, and after its last, of the
holders carried that far, from those at the boundary before it. -/
theorem walk (ob : Obligations d G) {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input) :
    ∀ k, k ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + k) = some t →
        ∀ h, Passes d pre e k h → WitnessedAt d G t h := by
  have prefixFacts := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 pre s prior boundary
  have total := event_accesses_le events
  intro k
  induction k with
  | zero =>
    intro _ t ht h hc
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj (ht.symm.trans prefixFacts.2.2.2.1)
    exact atBoundary h hc.1 hc.2.1
  | succ k ih =>
    intro le t ht h hc
    have lt : k < (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by omega
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + k) (by omega)
    have before : d.snapshot ((d.captures pre).accesses + k) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have next := x.snapshot_after
    rw [hx] at next
    rw [← Nat.add_assoc] at ht
    obtain rfl : t = x.after := Option.some.inj (ht.symm.trans next)
    obtain ⟨left, sa, right, split, len⟩ := split_at _ k lt
    have count : (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length := by
      rw [hx, len]
    have carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h := by
      rw [len]
      exact ih (by omega) x.before before
    exact access_step ob events boundary atBoundary split count carried (by rw [len]; exact hc)
      (carried h (hc.mono (by omega)))

/-- An event keeps a witness for each holder valid after it: one it binds by
`RowBindingShares`, an atomic begin's binder by the obligations, and every
other one, valid before the event (`EntryHolder.earlier_of_unbound`), by the
walk along its accesses. -/
theorem event_step (ob : Obligations d G) {pre : List (Ev Ty)} {e : Ev Ty}
    {post : List (Ev Ty)} (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) {s' : Store} {later : List RowEvent}
    (boundary' : d.boundary (pre ++ [e]) s' later) (atBoundary : Witnessed d G s (d.captures pre).input) :
    Witnessed d G s' (d.captures (pre ++ [e])).input := by
  have input : (d.captures (pre ++ [e])).input = (evStep d.context (d.captures pre).input e).1 := by
    rw [(d.capturePositions (pre ++ [e])).2.2.1, (d.capturePositions pre).2.2.1, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  intro h member valid
  rw [input] at member
  by_cases bound : h.name ∈ e.boundRefs
  · have prefixFacts := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 pre s prior boundary
    have formations := (prefixFacts.2.2.2.2.2.2 e post events).1
    obtain ⟨_, _, _, _, hw⟩ := RowBinding.binding_witness (d := d) boundary boundary'
      formations d.toRowRun.source_records (shared_of_witnesses atBoundary) member bound
      (framesDistinct C P Ty d.R d.m d.strand d.st d.f d.runs d.running)
    exact hw.imp id fun ⟨w, _, _, hw⟩ => ⟨w, hw⟩
  by_cases opens : h.name ∈ e.begun
  · obtain ⟨n, p, guard, _, rfl, _⟩ := Ev.begin_of_begun opens
    exact .inr <| ob.beginBinds pre n p guard post s s' prior later events boundary boundary' atBoundary h member
      valid opens
  have free : h.name ∉ refWrites e := fun hit => (List.mem_append.mp hit).elim bound opens
  have before : h ∈ (d.captures pre).input.holders :=
    EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context [e]
      (by simpa using free) valid member
  have prefixFacts := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 _ s' later boundary'
  have count : (d.captures (pre ++ [e])).accesses =
      (d.captures pre).accesses + (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
    obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
    rw [(d.capturePositions (pre ++ [e])).2.1, splitAt [e], hi, hn]
    simp [nodeAccessesFrom]
  have snap := prefixFacts.2.2.2.1
  rw [count] at snap
  exact walk ob events boundary atBoundary _ (Nat.le_refl _) s' snap h
    (passes_of_carried events ⟨before, valid, member, free⟩ _)

/-- Every event boundary has a witness for each holder valid there. -/
theorem boundaries_of (ob : Obligations d G)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) :
    ∀ pre s prior, d.boundary pre s prior → Witnessed d G s (d.captures pre).input := by
  suffices main : ∀ n (pre : List (Ev Ty)), pre.length = n → ∀ s prior, d.boundary pre s prior →
      Witnessed d G s (d.captures pre).input from fun pre => main pre.length pre rfl
  intro n
  induction n with
  | zero =>
    intro pre len s prior boundary
    cases pre with
    | cons _ _ => simp at len
    | nil =>
      have pf := (rowPrefixCorrespondenceFromInput C P Ty d).2.1 [] s prior boundary
      have count : (d.captures []).accesses = 0 := (d.capturePositions []).2.1
      have hs := pf.2.2.2.1
      rw [count] at hs
      have start : d.snapshot 0 = some d.m.store :=
        (RowPrefix.entry (r := d.st.reach) (start := d.start)
          (initial := d.m.store)).storeBefore
      obtain rfl : s = d.m.store := Option.some.inj (hs.symm.trans start)
      have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
      rw [input]
      intro h member valid
      exact witness_of_shared entry member valid
  | succ n ih =>
    intro pre len s' later boundary'
    rcases List.eq_nil_or_concat pre with rfl | ⟨init, e, rfl⟩
    · simp at len
    · rw [List.concat_eq_append] at boundary' len ⊢
      obtain ⟨post, whole⟩ := boundary'.1
      have events : d.node.evs = init ++ e :: post := whole.symm.trans (by simp)
      obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondenceFromInput C P Ty d).1 init ⟨e :: post, events.symm⟩
      exact event_step ob events boundary boundary'
        (ih init (by simpa using len) s prior boundary)

/-- The witness of a carried holder in the store before each access of its
event. -/
theorem accessWitnesses_of (ob : Obligations d G)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {x : RowAccess d.toRowRun} (atEvent : x.atEvent pre e sa)
    {h : Holder Ty} (hc : Carried d pre e h) : WitnessedAt d G x.before h := by
  obtain ⟨post, left, right, events, inside, count⟩ := atEvent
  obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondenceFromInput C P Ty d).1 pre ⟨e :: post, events.symm⟩
  have atBoundary := boundaries_of ob entry pre s prior boundary
  have le : left.length ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
    rw [inside, List.length_append, List.length_cons]
    omega
  have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
    rw [← count]
    exact x.path.storeBefore
  exact walk ob events boundary atBoundary left.length le x.before snap h (passes_of_carried events hc _)

/-- The state after the node reads below the frame's target identities in
the store the row leaves. -/
theorem keeps_of (ob : Obligations d G)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) :
    targetsShared d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act G
      d.output = true := by
  have atEnd := boundaries_of ob entry d.node.evs d.store d.events (final_boundary d)
  have out : d.output = (d.captures d.node.evs).input :=
    ((d.capturePositions d.node.evs).2.2.1.trans d.output_after.symm).symm
  rw [out]
  exact shared_of_witnesses atEnd

/-- A holder valid at an event boundary after an access of an event that
writes no reference, and that no record after the access rebinds, is carried
by that event: a later event before the boundary that wrote it would have
recorded its binding after the access (`RowRun.source_records`). -/
theorem carried_of_unwritten {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (atEvent : x.atEvent pre e sa) (noWrites : refWrites e = [])
    {h : Holder Ty} (survives : x.SurvivesTo h) : Carried d pre e h := by
  obtain ⟨post, left, right, events, inside, count⟩ := atEvent
  obtain ⟨pre', s', prior', boundary', member', valid, tail, htail, unbound⟩ := survives
  have parts := boundary'
  obtain ⟨⟨rest', whole'⟩, counted', _⟩ := parts
  have xCount : (RowEvent.accesses x.prior).length + 1 ≤ (RowEvent.accesses prior').length := by
    have total := accesses_length_append (x.prior ++ x.added) tail
    rw [← htail] at total
    have := added_count x
    omega
  have boundaryCount : (RowEvent.accesses prior').length = (d.captures pre').accesses := by
    rw [counted', (d.capturePositions pre').2.1]
  have inLen : left.length < (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
    rw [inside, List.length_append, List.length_cons]
    omega
  have eventCount := accesses_event d.toRowRun pre e
  obtain ⟨mid, hmid⟩ : ∃ mid, pre' = (pre ++ [e]) ++ mid := by
    have p1 : pre' <+: d.node.evs := ⟨rest', whole'⟩
    have p2 : pre ++ [e] <+: d.node.evs := ⟨post, by rw [events]; simp⟩
    by_cases le : pre'.length ≤ pre.length
    · exfalso
      obtain ⟨u, hu⟩ := List.prefix_of_prefix_length_le p1
        (show pre <+: d.node.evs from ⟨e :: post, events.symm⟩) le
      have mono := accesses_le d.toRowRun pre' u
      rw [hu] at mono
      omega
    · obtain ⟨u, hu⟩ := List.prefix_of_prefix_length_le p2 p1 (by simp; omega)
      exact ⟨u, hu.symm⟩
  have members : ∀ ev ∈ e :: mid, h.name ∉ refWrites ev := by
    intro ev hev hit
    rcases List.mem_cons.mp hev with same | inMid
    · rw [same, noWrites] at hit
      simp at hit
    obtain ⟨midL, midR, hsplit⟩ := List.append_of_mem inMid
    have evEvents : d.node.evs = (pre ++ e :: midL) ++ ev :: (midR ++ rest') := by
      rw [← whole', hmid, hsplit]
      simp
    unfold refWrites at hit
    rcases List.mem_append.mp hit with bound | atomic
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp bound
      obtain ⟨y, ts, base, src⟩ := d.toRowRun.source_records.1 _ ev _ evEvents i h.name hi
      obtain ⟨lower, index, record⟩ := RowAccess.sourceAt_parts src
      have iLt := (List.getElem?_eq_some_iff.mp hi).1
      have upper : (d.captures ((pre ++ e :: midL) ++ [ev])).accesses ≤ (d.captures pre').accesses := by
        have := accesses_le d.toRowRun ((pre ++ e :: midL) ++ [ev]) midR
        rw [hmid, hsplit]
        simpa using this
      have startLe : (d.captures (pre ++ [e])).accesses ≤ (d.captures (pre ++ e :: midL)).accesses := by
        have := accesses_le d.toRowRun (pre ++ [e]) midL
        simpa using this
      exact unbound (RowAccess.later_binds_to x y boundary' (by omega) (by omega) htail ⟨ts, base, record⟩)
    · cases ev with
      | atomicBegin z q g =>
        have only := d.toRowRun.atomic_only (x := z) (p := q) (g := g) (by rw [evEvents]; simp)
        have len := congrArg List.length only
        rw [evEvents] at len
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        omega
      | _ => simp [Ev.begun] at atomic
  have inputs := input_append d.toRowRun pre (e :: mid)
  have whole : pre ++ e :: mid = pre' := by rw [hmid]; simp
  rw [whole] at inputs
  rw [inputs] at member'
  have before : h ∈ (d.captures pre).input.holders :=
    EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context (e :: mid)
      (fun hit => by
        obtain ⟨ev, hev, w⟩ := List.mem_flatMap.mp hit
        exact members ev hev w) valid member'
  have after : h ∈ (evStep d.context (d.captures pre).input e).1.holders := by
    rw [List.foldl_cons] at member'
    exact EntryHolder.earlier_of_unbound (h := h) (input := (evStep d.context (d.captures pre).input e).1)
      d.context mid
      (fun hit => by
        obtain ⟨ev, hev, w⟩ := List.mem_flatMap.mp hit
        exact members ev (List.mem_cons_of_mem _ hev) w) valid member'
  exact ⟨before, valid, after, by rw [noWrites]; simp⟩

/-- A holder valid at an event boundary after a non-read access at a cover
location, and that no record after the access rebinds, is carried by the
access's event: that event writes no reference (`refWrites_of_cover`). -/
theorem carried_of_survives {x : RowAccess d.toRowRun} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (atEvent : x.atEvent pre e sa) (nonread : sa.kind ≠ .read)
    {a : RPlace Ty} {t : Nat × String} {suf : List (StepR Ty)} {crossed : PathCrossings}
    (cover : Loc.cover a t suf crossed ∈ sa.locs)
    {h : Holder Ty} (survives : x.SurvivesTo h) : Carried d pre e h := by
  obtain ⟨_, _, _, _, inside, _⟩ := id atEvent
  exact carried_of_unwritten atEvent (refWrites_of_cover d.context _ _ e inside nonread cover) survives

/-- `RowCoversApart` under the obligations: an access whose static access
has a cover location passes REF-2's tests for any selection of a holder
valid at a later event boundary and rebound by no record after the access.
The access keeps the witness the walk carries to it (`access_edit`), and its
tests read only what the binding holds (`tests_of_selected`). -/
theorem coversApart_of (ob : Obligations d G)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true)
    (x : RowAccess d.toRowRun) (h : Holder Ty) (w : RowSelection Ty) (survives : x.SurvivesTo h)
    (selected : RowSelected d.toRowRun h x.before x.prior w) (cover : x.SharesCover h) :
    keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true := by
  by_cases read : x.access.kind = .read
  · exact tests_of_read read _ _ w
  obtain ⟨pre, e, sa, atEvent⟩ := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).1
  obtain ⟨a, t, suf, _, hcover⟩ := cover_static atEvent cover
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 pre e sa atEvent
  have nonread : sa.kind ≠ .read := by
    rw [← (matched_kind facts.2.1).1]
    exact read
  have hc := carried_of_survives atEvent nonread hcover survives
  obtain ⟨post, left, right, events, inside, count⟩ := atEvent
  obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondenceFromInput C P Ty d).1 pre ⟨e :: post, events.symm⟩
  have atBoundary := boundaries_of ob entry pre s prior boundary
  have le : left.length ≤ (evAccesses d.widths d.context (d.captures pre).input pre.length e).length := by
    rw [inside, List.length_append, List.length_cons]
    omega
  have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
    rw [← count]
    exact x.path.storeBefore
  have carried : ∀ h, Passes d pre e left.length h → WitnessedAt d G x.before h :=
    walk ob events boundary atBoundary left.length le x.before snap
  have notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard := by
    intro n p guard he
    have writes := refWrites_of_cover d.context _ _ e inside nonread hcover
    rw [he] at writes
    have mem : n ∈ refWrites (Ev.atomicBegin n p guard) := List.mem_append_right _ (Ev.target_begun n p guard)
    rw [writes] at mem
    exact List.not_mem_nil mem
  rcases carried h (passes_of_carried events hc _) with frozen | ⟨w', hw'⟩
  · exact (RowEdit.known_not_frozen (RowEdit.selected_known selected) (fun _ => rfl) frozen).elim
  have keeps := (access_edit events boundary atBoundary inside count carried (passes_of_carried events hc _) hw'
    read notBegin).1
  rw [tests_of_selected selected hw' d.strand (d.m.originOf d.strand) x.access]
  exact keeps.1

end Walk

/-! ## The atomic begin

An atomic begin is its node's only event (`RowRun.atomic_only`). Its
accesses read the places of its handles and then write the bindings it names
(`RowBegins`). Each write changes the root of its binding, which has no root
type, and the stack's root types at state roots only. No valid reference
selects state at a begin (`atomicSources`), so every other witness is kept
(`witness_moved`), and each binding selects the state its control names, whose
root type is the binding's declared type (`RowBegins.begin_types`). -/

section Begin
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- An atomic begin is the only event of its node. -/
theorem begin_alone {d : RowRun C P Ty} {pre post : List (Ev Ty)} {n : String} {p : RPlace Ty}
    {guard : AtomicHead Ty} (events : d.node.evs = pre ++ .atomicBegin n p guard :: post) :
    pre = [] ∧ post = [] ∧ d.node.evs = [.atomicBegin n p guard] := by
  have only := d.atomic_only (x := n) (p := p) (g := guard) (by rw [events]; simp)
  have len := congrArg List.length (events.symm.trans only)
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  obtain rfl : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain rfl : post = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨rfl, rfl, only⟩

/-- A binding an atomic begin names is one of its body's atomic binders. -/
theorem binder_mem {d : RowRun C P Ty} {n : String} {p : RPlace Ty} {guard : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin n p guard]) {y : String} (hy : y ∈ (Ev.atomicBegin n p guard).begun) :
    y ∈ d.b.atomicBinders :=
  RowBegins.binder_of_begun d (by rw [only]; exact List.mem_singleton_self _) hy

/-- A binding an atomic begin names is a name the program declares. -/
theorem binder_user {d : RowRun C P Ty} {n : String} {p : RPlace Ty} {guard : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin n p guard]) {y : String} (hy : y ∈ (Ev.atomicBegin n p guard).begun) :
    machineName y = false := by
  obtain ⟨h, member, named⟩ := (RowBegins.begin_holder d.context d.input n p guard).2 y hy
  have out : d.output = (evStep d.context d.input (.atomicBegin n p guard)).1 := by
    rw [d.output_after, only]
    rfl
  rw [← out] at member
  rw [← named]
  exact d.output_user member

/-- An atomic binder of the running frame has no root type. -/
theorem binder_untyped {d : RowRun C P Ty} {n : String} (hn : n ∈ d.b.atomicBinders) (s : Store) :
    d.R.rootTy d.st.frames s (.binding d.f.act n) = none := by
  cases ht : d.R.rootTy d.st.frames s (.binding d.f.act n) with
  | none => rfl
  | some t => exact (typed_binder d (frame_mem d) (frame_body d) hn ht).elim

omit [Code C P] [DecidableEq Ty] in
/-- The stack's root types read the store at state roots only. -/
theorem rootTy_off_state (R : SeqRun C P Ty) (frames : List (Frame P)) (s u : Store) {r : Root}
    (hr : ∀ o, r ≠ .state o) : R.rootTy frames u r = R.rootTy frames s r := by
  cases r <;> first | rfl | exact absurd rfl (hr _)

/-- An access of an atomic begin that is no read writes a binding the begin
names, and the store before it has the row's entry roots but those bindings'. -/
theorem begin_write (d : RowInput C P Ty) {n : String} {p : RPlace Ty} {guard : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin n p guard]) (x : RowAccess d.toRowRun)
    (nonread : x.access.kind ≠ .read) :
    (∃ y ∈ (Ev.atomicBegin n p guard).begun, x.access.place = Place.binding d.f.act y ∧
      BindsRoot (.binding d.f.act y) x.added) ∧
    ∀ y, y ∉ (Ev.atomicBegin n p guard).begun →
      x.before.root? (.binding d.f.act y) = d.m.store.root? (.binding d.f.act y) :=
  ⟨RowBegins.begin_record only x nonread, fun y fresh =>
    RowBegins.begin_outside only (fun _ hz eq => fresh (by rw [(Root.binding.inj eq).2]; exact hz))
      (Nat.le_of_lt (RowBegins.access_lt x)) x.path.storeBefore⟩

/-- The atomic begin's obligations of the induction: each of its binding
writes keeps the witness of every holder valid at the begin, and each binding's
own witness selects the state its control names. -/
theorem begin_obligations (d : RowInput C P Ty) (G : TargetMap) : Obligations d G where
  beginKeeps := by
    intro pre n p guard post s prior x sa events _ atEvent nonread _ h member valid free w hw
    obtain ⟨rfl, rfl, only⟩ := begin_alone (d := d.toRowRun) events
    obtain ⟨⟨y0, begun, place, _⟩, roots⟩ := begin_write d only x nonread
    have fresh : h.name ∉ (Ev.atomicBegin n p guard).begun := fun m => free (List.mem_append_right _ m)
    have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    have good := RowEdit.prefix_good (d := d.toRowRun) List.nil_prefix
    rw [input] at good member
    have paths := good.holders.paths h member w.loc hw.1.2.2.1
    have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 x).2 [] _ sa atEvent
    have wf : rangesWellFormed x.before = true := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
    have user := binder_user (d := d.toRowRun) only begun
    have binders := binder_mem (d := d.toRowRun) only begun
    refine ⟨w, witness_moved (ns := [y0]) hw (RowEdit.known_outside hw.1 fun _ => rfl) paths.known paths.suffix wf ?_ ?_ ?_
      (fun n hn => List.mem_singleton.mp hn ▸ binder_untyped binders x.after)
      (fun eq => fresh (List.mem_singleton.mp eq ▸ begun)) ?_⟩
    · intro q hq o
      have begins : d.node.beginsAtomic = true := by simp [Node.beginsAtomic, only]
      exact atomicSources_holder ((d.toRowRun.asWhole begins).outside_of d.outside).1 begins member valid
        ((roots _ fresh).symm.trans hw.1.1) hq o
    · intro r hr
      exact rootTy_off_state d.R d.st.frames x.before x.after hr
    · intro r ne
      rcases RowKept.edit_of_advance x.advance with same | ⟨_, edit, _⟩
      · rw [same]
      · rcases edit with same | ⟨v, put⟩
        · rw [same]
        · rw [place] at put
          have eq := (Store.put_root x.before (.binding d.f.act y0) v).symm.trans put
          rw [← Option.some.inj eq, Store.root?_setRoot_other _ _ (ne y0 (List.mem_singleton_self _))]
    · intro y eq
      have hm := Creation.entry_machine y
      rw [List.mem_singleton.mp eq, user] at hm
      cases hm
  beginBinds := by
    intro pre n p guard post s s' prior later events _ boundary' _ h member valid begun
    obtain ⟨rfl, rfl, only⟩ := begin_alone (d := d.toRowRun) events
    have hs : s' = d.store := by
      have e1 := ((rowPrefixCorrespondenceFromInput C P Ty d).2.1 _ _ _ boundary').2.2.2.1
      have e2 := ((rowPrefixCorrespondenceFromInput C P Ty d).2.1 _ _ _ (final_boundary d)).2.2.2.1
      rw [only] at e2
      simp only [List.nil_append] at e1
      exact Option.some.inj (e1.symm.trans e2)
    subst hs
    have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    rw [input] at member
    obtain ⟨o, _, stored⟩ := (RowBegins.begin_waits only).2 h.name begun
    obtain ⟨t, decl, stateTy⟩ := RowBegins.begin_types only (Nat.le_refl _)
      (RowPrefixReferencesProof.final_snapshot d) (binder_mem (d := d.toRowRun) only begun) stored
    exact ⟨_, RowBegins.begin_witness ((RowBegins.begin_holder d.context d.input n p guard).1 h member begun)
      stored decl stateTy⟩

/-- The witness, in the store before each access of an event, of each holder
valid before and after the event that the event writes no reference to. -/
theorem accessWitnesses (d : RowInput C P Ty) (G : TargetMap)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {x : RowAccess d.toRowRun} (atEvent : x.atEvent pre e sa)
    {h : Holder Ty} (member : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (after : h ∈ (evStep d.context (d.captures pre).input e).1.holders) (free : h.name ∉ refWrites e) :
    WitnessedAt d G x.before h :=
  accessWitnesses_of (begin_obligations d G) entry atEvent ⟨member, valid, after, free⟩

end Begin

/-! ## The three statements -/

/-- Part 5c4e: every event boundary of a row has a witness for each holder
valid there, under the map the frame had on entry. -/
theorem rowBoundaryWitnessesFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty) (G : TargetMap),
    targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G d.input = true →
    ∀ pre s prior, d.boundary pre s prior →
      ∀ h ∈ (d.captures pre).input.holders, h.invalid = none →
        HeldFrozen s d.f.act d.b h ∨
          ∃ w : RowSelection Ty, w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s (d.R.rootTy d.st.frames s) d.b h := by
  intro C P Ty _ _ d G entry
  exact boundaries_of (begin_obligations d G) entry

theorem rowBoundaryWitnesses : RowBoundaryWitnesses := by
  intro C P Ty _ _ d
  exact rowBoundaryWitnessesFromInput C P Ty d.toInput

/-- Part 5c4e: a row keeps the running frame's map. -/
theorem rowKeepsSharing : RowKeepsSharing := by
  intro C P Ty _ _ d G entry
  exact keeps_of (begin_obligations d.toInput G) entry

/-- Part 5c4e: an access at a cover passes REF-2's tests for any selection of
a holder that survives it and that no record after it rebinds. -/
theorem rowCoversApart : RowCoversApart := by
  intro C P Ty _ _ d x h w _ survives selected cover
  obtain ⟨G, entry⟩ := d.shares
  exact coversApart_of (begin_obligations d.toInput G) entry x h w survives selected cover

/-! ## A node with a formation begins no statement -/

theorem begins_none {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) {e : Ev Ty}
    (he : e ∈ d.node.evs) {name : String}
    (bound : name ∈ e.boundRefs) : d.node.beginsAtomic = false := by
  cases h : d.node.beginsAtomic with
  | false => rfl
  | true =>
    exfalso
    unfold Node.beginsAtomic at h
    obtain ⟨e', he', hm⟩ := List.any_eq_true.mp h
    cases e' with
    | atomicBegin x p g =>
      have only := d.atomic_only he'
      rw [only] at he
      rw [List.mem_singleton.mp he] at bound
      simp [Ev.boundRefs] at bound
    | _ => simp at hm

end Kernel.RowShares
