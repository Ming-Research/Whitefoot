import Whitefoot.OwnProofs.RowPop
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.RowEntries

/-!
# Part L4, block D, part 5c4e. The node induction

The witnesses of a frame's reference variables are carried along a row's
accesses in order, under the map of target identities the frame had on entry.
At each event boundary every valid holder has a witness. Within an event the
access theorems (`RowEditShares`, `RowPopShares`) carry each holder that is
valid before and after the event and that the event writes no reference to;
the binding theorem (`RowBindingShares`) gives each holder the event binds.
What the access theorems take beside the facts of the correspondence, and an
atomic begin's binder, are the induction's obligations (`Obligations`).
-/

namespace Kernel.RowShares

/-! ## Witnesses and shared targets -/

section Bridges
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s : Store}
  {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {a : AState Ty}

/-- Each valid holder of a state whose targets are shared has a witness. -/
theorem witness_of_shared (shared : targetsShared tc val s rt b act G a = true)
    {h : Holder Ty} (member : h ∈ a.holders) (valid : h.invalid = none) :
    ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h := by
  have hit := List.all_eq_true.mp shared h member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases stored : s.root? (.binding act h.name) with
  | none => simp [stored] at hit
  | some held =>
    cases targets : held.targets with
    | none => simp [stored, targets] at hit
    | some ts =>
      simp only [stored, targets, Bool.and_eq_true, List.any_eq_true] at hit
      obtain ⟨qualified, l, member, ⟨holds, typed⟩, below⟩ := hit
      exact ⟨⟨held, ts, l⟩, ⟨stored, targets, member, holds, qualified, typed⟩, below⟩

/-- A witness for each valid holder gives the shared targets. -/
theorem shared_of_witnesses
    (all : ∀ h ∈ a.holders, h.invalid = none → ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h) :
    targetsShared tc val s rt b act G a = true := by
  apply List.all_eq_true.mpr
  intro h member
  cases hv : h.invalid with
  | some _ => simp
  | none =>
    obtain ⟨w, ⟨root, places, loc, holds, qual, typed⟩, below⟩ := all h member hv
    simp only [Option.isSome_none, Bool.false_or, root, places, qual, Bool.true_and]
    exact List.any_eq_true.mpr ⟨w.loc, loc, by simp only [holds, typed, below, Bool.true_and]⟩

end Bridges

/-! ## The stack's root types

`stackRootTy` reads the store only to find, for an object's state, the
binder of an atomic statement that holds a reference to it. A put below a
root finds an owned value there and leaves one, so it changes no such test,
and a put of a whole root changes only the tests of that root. -/

section RootTypes
variable {P Ty : Type} [DecidableEq Ty]

private theorem put_shape {s t : Store} {p : Place} {v : Option Held} (hp : s.put p v = some t) :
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

/-- A put keeps the declared types of the stack's roots unless it writes a
whole binding of an atomic statement of a frame. -/
theorem stackRootTy_put {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)} {frames : List (Frame P)}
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
  simp only [Realized.rootTy, stackRootTy] at typed
  cases hf : d.st.frames.find? (·.act == g.act) with
  | none => simp [hf] at typed
  | some h =>
    have hact : h.act = g.act := by simpa using List.find?_some hf
    obtain rfl := frames_unique d h (List.mem_of_find?_eq_some hf) g hg hact
    simp [hf, hnode, hprog, decl] at typed

/-- A typed address that is a whole root is no binder of an atomic statement
of any frame. -/
private theorem typed_apart (d : RowRun C P Ty) {s : Store} {q : Place} {t : Ty}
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

/-- The root types `RowEditShares` asks of an access that is not a read: its
place is a typed address or a whole binding of the running activation that
is no atomic statement's binder (`RowEditAccess.Case.place_cases`). -/
theorem edit_roots {d : RowContext C P Ty} (k : RowEditAccess.Case d) (nr : k.x.access.kind ≠ .read) :
    d.R.rootTy d.st.frames k.x.after = d.R.rootTy d.st.frames k.x.before := by
  obtain ⟨evs, _, cert⟩ := k.certificate
  apply roots_kept d.toRowRun nr
  rcases k.place_cases cert nr with ⟨t, typed⟩ | ⟨y0, place, write⟩
  · exact typed_apart d.toRowRun typed
  · intro _ g hg b hb n hn eq
    rw [place] at eq
    have same : Root.binding d.f.act y0 = Root.binding g.act n := eq
    obtain ⟨act, name⟩ := Root.binding.inj same
    obtain rfl := frames_unique d.toRowRun d.f (frame_mem d.toRowRun) g hg act
    obtain rfl := frame_body_eq d.toRowRun hb
    exact (k.binder_ne nr write).2.2 n hn name

private theorem matching_access {d : RowRun C P Ty} {x z : RowAccess d}
    (index : (RowEvent.accesses x.prior).length = (RowEvent.accesses z.prior).length) :
    x.before = z.before ∧ x.access = z.access := by
  have access := x.traceAccess
  rw [index] at access
  exact ⟨(x.path.same_cut d.f.point z.path index).1, Option.some.inj (access.symm.trans z.traceAccess)⟩

/-- The root types `RowPopShares` asks of an end take's slot consumption, at
a typed address, and of its length write, below the window. -/
theorem pop_roots {d : RowContext C P Ty} {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} (atEvent : x.atEvent pre (.pop p dest) sa)
    (nonread : sa.kind ≠ .read) (place : sa.place ≠ none) :
    d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before ∧
      ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n := by
  obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
  rcases k.accesses x sa atEvent nonread place with take | shorten
  · obtain ⟨before, access⟩ := matching_access (take.trans k.takeIndex.symm)
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
    rw [← before, ← access] at typed
    have nr : x.access.kind ≠ .read := by rw [access, k.takeKind]; decide
    refine ⟨roots_kept d.toRowRun nr (typed_apart d.toRowRun typed), ?_⟩
    intro n hn eq
    exact typed_apart d.toRowRun typed ((congrArg Place.path eq).trans rfl) d.f (frame_mem d.toRowRun) d.b
      (frame_body d.toRowRun) n hn ((congrArg Place.root eq).trans rfl)
  · obtain ⟨_, access⟩ := matching_access (shorten.trans k.shortenIndex.symm)
    have eq := (congrArg Access.place access).trans k.shortenPlace
    have nonempty : x.access.place.path ≠ [] := by rw [eq]; simp [Place.below]
    have nr : x.access.kind ≠ .read := by rw [access, k.shortenKind]; decide
    refine ⟨roots_kept d.toRowRun nr (fun empty => absurd empty nonempty), ?_⟩
    intro n _ hit
    exact nonempty ((congrArg Place.path hit).trans rfl)

end Stack

/-! ## The walk along an event -/

section Walk
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem split_at {α : Type} (l : List α) (k : Nat) (lt : k < l.length) :
    ∃ left a right, l = left ++ a :: right ∧ left.length = k :=
  ⟨l.take k, l[k], l.drop (k + 1), by rw [← List.drop_eq_getElem_cons lt, List.take_append_drop],
    by rw [List.length_take]; omega⟩

/-- The witness of holder `h` in store `s`, under the map `G`, with the
stack's root types in `s`. -/
abbrev WitnessIn (d : RowContext C P Ty) (G : TargetMap) (s : Store) (h : Holder Ty)
    (w : RowSelection Ty) : Prop :=
  w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s (d.R.rootTy d.st.frames s) d.b h

/-- Every valid holder of state `a` has a witness in store `s`. -/
abbrev Witnessed (d : RowContext C P Ty) (G : TargetMap) (s : Store) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∃ w, WitnessIn d G s h w

/-- A holder the access theorems carry across the accesses of the event `e`
after `pre`: valid before and after it, and one it writes no reference to. -/
def Carried (d : RowContext C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) (h : Holder Ty) : Prop :=
  h ∈ (d.captures pre).input.holders ∧ h ∈ (evStep d.context (d.captures pre).input e).1.holders ∧
    h.invalid = none ∧ h.name ∉ refWrites e

/-- What the induction asks beyond the merged theorems: the selection of an
access's own location that `RowEditShares` takes, given the witnesses at the
event boundary and those carried to the access; and an atomic begin's write
of its binder, which keeps every carried witness and gives the binder one. -/
structure Obligations (d : RowContext C P Ty) (G : TargetMap) : Prop where
  select : ∀ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (s : Store) (prior : List RowEvent)
    (x : RowAccess d.toRowRun) (sa : SAccess Ty),
    d.node.evs = pre ++ e :: post → d.boundary pre s prior → x.atEvent pre e sa →
    x.access.kind ≠ .read → (∀ n p guard, e ≠ .atomicBegin n p guard) →
    (∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none) →
    Witnessed d G s (d.captures pre).input →
    (∀ h, Carried d pre e h → ∃ w, WitnessIn d G x.before h w) →
    ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧ l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧
      x.access.place ∈ y.places
  beginKeeps : ∀ (pre : List (Ev Ty)) (n : String) (p : RPlace Ty) (guard : List (RPlace Ty))
    (post : List (Ev Ty)) (s : Store) (prior : List RowEvent) (x : RowAccess d.toRowRun) (sa : SAccess Ty),
    d.node.evs = pre ++ .atomicBegin n p guard :: post → d.boundary pre s prior →
    x.atEvent pre (.atomicBegin n p guard) sa → x.access.kind ≠ .read →
    Witnessed d G s (d.captures pre).input →
    ∀ h, Carried d pre (.atomicBegin n p guard) h → ∀ w, WitnessIn d G x.before h w →
      WitnessIn d G x.after h w
  beginBinds : ∀ (pre : List (Ev Ty)) (n : String) (p : RPlace Ty) (guard : List (RPlace Ty))
    (post : List (Ev Ty)) (s s' : Store) (prior later : List RowEvent),
    d.node.evs = pre ++ .atomicBegin n p guard :: post → d.boundary pre s prior →
    d.boundary (pre ++ [.atomicBegin n p guard]) s' later →
    Witnessed d G s (d.captures pre).input →
    ∀ h ∈ (evStep d.context (d.captures pre).input (.atomicBegin n p guard)).1.holders,
      h.invalid = none → h.name = n → ∃ w, WitnessIn d G s' h w

/-- The comparison at an access, from the facts the correspondence gives
there and the judgment's answers on entry. -/
theorem compare_at (d : RowContext C P Ty) {x : RowAccess d.toRowRun} {sa : SAccess Ty}
    (facts : x.factsAt sa) : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act := by
  obtain ⟨_, _, _, _, roots, held, grounds⟩ := facts
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  exact rowComparisonSound Ty d.context (d.R.val d.m d.f) d.m.store x.before d.f.act
    (RowEditAccess.lawful d) entryHeld.1.2.2 held roots
    (d.reached.2.1 d.m d.strand d.st d.f d.fn d.j d.running d.point) grounds

/-- The row's final event boundary is the end of the row. -/
private theorem final_boundary (d : RowContext C P Ty) : d.boundary d.node.evs d.store d.events := by
  refine ⟨List.prefix_refl _, d.toRowRun.access_count, ?_⟩
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun u prior => ∃ row,
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u prior ∧
        execRow d.st.reach row u prior = .ok d.store d.events d.ctl)
    ⟨_, .entry, d.result⟩ ?_
  intro row u prior a added next t path move rest _
  exact ⟨next, .step path move, rest⟩

variable {d : RowContext C P Ty} {G : TargetMap}

/-- One access carries the witness of a carried holder: a read leaves the
store, an end take's write of its window is `RowPopShares`'s, an atomic
begin's binder write is an obligation, and every other access is
`RowEditShares`'s. -/
theorem access_step (ob : Obligations d G) {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} (atEvent : x.atEvent pre e sa)
    (carried : ∀ h, Carried d pre e h → ∃ w, WitnessIn d G x.before h w)
    {h : Holder Ty} (hc : Carried d pre e h) {w : RowSelection Ty} (hw : WitnessIn d G x.before h w) :
    WitnessIn d G x.after h w := by
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
    exact hw
  have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 x).2 pre e sa atEvent
  have compare := compare_at d facts
  have shared := shared_of_witnesses atBoundary
  obtain ⟨member, survives, valid, free⟩ := hc
  have named : h.name ∉ e.boundRefs := fun m => free (List.mem_append_left _ m)
  by_cases pop : ∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none
  · obtain ⟨p, dest, he, nonread, place⟩ := pop
    subst he
    have roots := pop_roots events boundary atEvent nonread place
    exact (RowPop.rowPopShares C P Ty d pre (.pop p dest) s prior G x sa h w boundary prefixFacts
      atEvent facts ⟨p, dest, rfl, nonread, place⟩ compare roots shared member survives valid named hw).2.2
  have popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none := by
    intro p dest he
    by_cases kind : sa.kind = .read
    · exact .inl kind
    · by_cases nowhere : sa.place = none
      · exact .inr nowhere
      · exact absurd ⟨p, dest, he, kind, nowhere⟩ pop
  by_cases opens : ∃ n p guard, e = .atomicBegin n p guard
  · obtain ⟨n, p, guard, rfl⟩ := opens
    exact ob.beginKeeps pre n p guard post s prior x sa events boundary atEvent read atBoundary h
      ⟨member, survives, valid, free⟩ w hw
  have notBegin : ∀ n p guard, e ≠ .atomicBegin n p guard := fun n p guard he => opens ⟨n, p, guard, he⟩
  have beginReads : ∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read :=
    fun n p guard he => absurd he (notBegin n p guard)
  have select := ob.select pre e post s prior x sa events boundary atEvent read notBegin popOnly
    atBoundary carried
  have roots : x.access.kind ≠ .read → d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before :=
    edit_roots (d := d) ⟨pre, e, s, prior, G, x, sa, h, w, boundary, prefixFacts, atEvent, facts, popOnly,
      compare, select, beginReads, shared, member,
      RowEditAccess.answers_of_survives atEvent popOnly survives valid, fun _ _ _ => survives, valid, named, hw⟩
  exact (RowEditAccess.rowEditShares C P Ty d pre e s prior G x sa h w boundary prefixFacts atEvent facts
    popOnly compare select roots beginReads shared member survives valid named hw).2.2.2

/-- The witnesses of the carried holders at every access of an event, and
after its last, from those at the boundary before it. -/
theorem walk (ob : Obligations d G) {pre : List (Ev Ty)} {e : Ev Ty} {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ e :: post) {s : Store} {prior : List RowEvent}
    (boundary : d.boundary pre s prior) (atBoundary : Witnessed d G s (d.captures pre).input) :
    ∀ k, k ≤ (evAccesses d.context (d.captures pre).input pre.length e).length →
      ∀ t, d.snapshot ((d.captures pre).accesses + k) = some t →
        ∀ h, Carried d pre e h → ∃ w, WitnessIn d G t h w := by
  have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary
  have total : (d.captures pre).accesses + (evAccesses d.context (d.captures pre).input pre.length e).length ≤
      (RowEvent.accesses d.events).length := by
    obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
    rw [d.toRowRun.access_count, events, splitAt (e :: post), hi, hn, List.length_append]
    simp only [nodeAccessesFrom, List.length_append]
    omega
  intro k
  induction k with
  | zero =>
    intro _ t ht h hc
    rw [Nat.add_zero] at ht
    obtain rfl : t = s := Option.some.inj (ht.symm.trans prefixFacts.2.2.2.1)
    obtain ⟨member, _, valid, _⟩ := hc
    exact atBoundary h member valid
  | succ k ih =>
    intro le t ht h hc
    have lt : k < (evAccesses d.context (d.captures pre).input pre.length e).length := by omega
    obtain ⟨x, hx⟩ := d.toRowRun.access_at ((d.captures pre).accesses + k) (by omega)
    have before : d.snapshot ((d.captures pre).accesses + k) = some x.before := by
      rw [← hx]
      exact x.path.storeBefore
    have next := x.snapshot_after
    rw [hx] at next
    rw [← Nat.add_assoc] at ht
    obtain rfl : t = x.after := Option.some.inj (ht.symm.trans next)
    obtain ⟨left, sa, right, split, len⟩ := split_at _ k lt
    have atEvent : x.atEvent pre e sa := ⟨post, left, right, events, split, by rw [hx, len]⟩
    have carried : ∀ h, Carried d pre e h → ∃ w, WitnessIn d G x.before h w :=
      ih (by omega) x.before before
    obtain ⟨w, hw⟩ := carried h hc
    exact ⟨w, access_step ob events boundary atBoundary atEvent carried hc hw⟩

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
  · have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 pre s prior boundary
    have formations := (prefixFacts.2.2.2.2.2.2 e post events).1
    obtain ⟨_, _, w, _, _, _, _, hw⟩ := RowBinding.rowBindingShares framesDistinct C P Ty d pre e s s' prior later G
      boundary boundary' prefixFacts formations (shared_of_witnesses atBoundary) h member valid bound
    exact ⟨w, hw⟩
  by_cases opens : ∃ n p guard, e = .atomicBegin n p guard ∧ h.name = n
  · obtain ⟨n, p, guard, rfl, named⟩ := opens
    exact ob.beginBinds pre n p guard post s s' prior later events boundary boundary' atBoundary h member
      valid named
  have free : h.name ∉ refWrites e := by
    intro hit
    unfold refWrites at hit
    rcases List.mem_append.mp hit with m | m
    · exact bound m
    · cases e with
      | atomicBegin x p g =>
        simp only [List.mem_singleton] at m
        exact opens ⟨x, p, g, rfl, m⟩
      | _ => simp at m
  have before : h ∈ (d.captures pre).input.holders :=
    EntryHolder.earlier_of_unbound (h := h) (input := (d.captures pre).input) d.context [e]
      (by simpa using free) valid member
  have prefixFacts := (rowPrefixCorrespondence C P Ty d).2.1 _ s' later boundary'
  have count : (d.captures (pre ++ [e])).accesses =
      (d.captures pre).accesses + (evAccesses d.context (d.captures pre).input pre.length e).length := by
    obtain ⟨hi, hn, _, splitAt⟩ := d.capturePositions pre
    rw [(d.capturePositions (pre ++ [e])).2.1, splitAt [e], hi, hn]
    simp [nodeAccessesFrom]
  have snap := prefixFacts.2.2.2.1
  rw [count] at snap
  exact walk ob events boundary atBoundary _ (Nat.le_refl _) s' snap h ⟨before, member, valid, free⟩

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
      have pf := (rowPrefixCorrespondence C P Ty d).2.1 [] s prior boundary
      have count : (d.captures []).accesses = 0 := (d.capturePositions []).2.1
      have hs := pf.2.2.2.1
      rw [count] at hs
      have start : d.snapshot 0 = some d.m.store :=
        (RowPrefix.entry (r := d.st.reach) (start := Code.rowAt d.R.code d.f.point d.f.act)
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
      obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 init ⟨e :: post, events.symm⟩
      exact event_step ob events boundary boundary'
        (ih init (by simpa using len) s prior boundary)

/-- The witness of a carried holder in the store before each access of its
event. -/
theorem accessWitnesses_of (ob : Obligations d G)
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true)
    {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} {x : RowAccess d.toRowRun} (atEvent : x.atEvent pre e sa)
    {h : Holder Ty} (hc : Carried d pre e h) : ∃ w, WitnessIn d G x.before h w := by
  obtain ⟨post, left, right, events, inside, count⟩ := atEvent
  obtain ⟨s, prior, boundary⟩ := (rowPrefixCorrespondence C P Ty d).1 pre ⟨e :: post, events.symm⟩
  have atBoundary := boundaries_of ob entry pre s prior boundary
  have le : left.length ≤ (evAccesses d.context (d.captures pre).input pre.length e).length := by
    rw [inside, List.length_append, List.length_cons]
    omega
  have snap : d.snapshot ((d.captures pre).accesses + left.length) = some x.before := by
    rw [← count]
    exact x.path.storeBefore
  exact walk ob events boundary atBoundary left.length le x.before snap h hc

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

end Walk

end Kernel.RowShares
