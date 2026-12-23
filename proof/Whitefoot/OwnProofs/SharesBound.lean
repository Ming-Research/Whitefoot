import Whitefoot.OwnProofs.CallEntry
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.RowComparison
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.SharesKept

/-!
# An owned value put at a whole binding of the running frame

A join of one binding, a creation and a further handle each put an owned value
at a whole own-mode binding of the running frame, which then goes on along an
edge. A reference the analysis holds valid after the write selects nothing
strictly inside of the binding (`surviving_clear`) and depends on no key set in
it (`surviving_missed`), so the frame's targets stay shared across the put, and
no older frame reads the binding (`bound_lands`).
-/

namespace Kernel
namespace SharesKept

open RowShares

section Survives
variable {Ty : Type} [DecidableEq Ty] {val : Valuation} {s : Store} {rt : Root → Option Ty} {act : ActId}
  {G : TargetMap} {h : Holder Ty} {w : RowSelection Ty} {c : Ctx Ty}

omit [DecidableEq Ty] in
/-- A selection starts in a binding of its activation only where its location
does. -/
theorem start_binding (outside : passedRefsOutside s act = true) {r : SRoot} {z : Sel} {x : String}
    (start : rootSel s act r = some z) (root : selRoot z = .binding act x) : r = .binding x := by
  have ok : RootOK act r (selRoot z) := by
    cases z with
    | one q => exact ov_root_ok outside r q (by rw [start]; simp [ovPlaces, Sel.places])
    | elems b es => exact RowComparison.root_base outside r start
  rw [root] at ok
  cases r with
  | binding y =>
    have same : Root.binding act x = Root.binding act y := ok
    rw [(Root.binding.inj same).2]
  | refParam n => exact ((ok : ∀ n', Root.binding act x ≠ Root.binding act n') x rfl).elim
  | constant c =>
    have same : Root.binding act x = Root.constant c := ok
    cases same
  | state n =>
    obtain ⟨o, same⟩ := (ok : ∃ o, Root.binding act x = Root.state o)
    cases same

theorem invalidated_kept {a : AState Ty} {e : InvEv (Loc Ty) String} {why : String}
    (mem : h ∈ (a.invalidate c e why).holders) (valid : h.invalid = none) : h ∈ a.holders := by
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
  split at eq
  · subst h
    cases valid
  · subst h
    exact hg

/-- A holder valid after a write was held before it. -/
theorem written_kept {a : AState Ty} {p : RPlace Ty} (mem : h ∈ (writeEffect c a p).holders)
    (valid : h.invalid = none) : h ∈ a.holders := by
  have fold : ∀ (ws : List (Loc Ty)) (a : AState Ty),
      h ∈ (ws.foldl (fun s w => s.invalidate c (.write w) "a write of a proper prefix of its path") a).holders →
        h ∈ a.holders := by
    intro ws
    induction ws with
    | nil => exact fun _ mem => mem
    | cons x ws ih => exact fun a mem => invalidated_kept (ih _ mem) valid
  simp only [writeEffect, AState.recordWrite] at mem
  split at mem
  · exact mem
  · exact fold _ _ mem

/-- A place of a primitive type has no reference strictly inside. -/
theorem primitive_clear {tc : TypeCells Ty} {b : Body Ty} {d : Place} {holder : String} {t : Ty} {x : Held}
    (address : RowEdit.addressTy tc s rt d = some t) (prim : tc.primitive t = true)
    (qualified : x.qualified tc s rt b holder = true) : x.selectsInside d = false := by
  cases hd : b.decl? holder with
  | none => simp [Held.qualified, hd] at qualified
  | some pair =>
    obtain ⟨u, mode⟩ := pair
    cases mode with
    | own => simp [Held.qualified, hd] at qualified
    | ref =>
      cases x with
      | owned v => rfl
      | ref q _ =>
        simp only [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, beq_iff_eq] at qualified
        have no := RowEditAccess.primitive_no_proper prim address qualified
        cases under : d.covers q with
        | false => simp [Held.selectsInside, under]
        | true =>
          obtain ⟨same, tail, path⟩ := ov_covers_iff.mp under
          have empty : tail = [] := by
            cases tail with
            | nil => rfl
            | cons i tail =>
              have proper : machineRel.properPrefix d q = true := by
                simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  List.isPrefixOf_iff_prefix]
                exact ⟨⟨same.symm, by rw [← path, List.length_append, List.length_cons]; omega⟩, _, path⟩
              rw [proper] at no
              cases no
          have eq : q = d := by
            obtain ⟨r, l⟩ := d
            obtain ⟨r', l'⟩ := q
            subst empty
            simp only [List.append_nil] at path
            simp only at same
            rw [same, path]
          simp [Held.selectsInside, eq]
      | range q es _ =>
        cases base : RowEdit.storageAt tc s rt q with
        | none => simp [Held.qualified, hd, Held.sel?, RowEdit.selectionTyped, base] at qualified
        | some a => exact RowEditAccess.primitive_no_cover prim address base

/-- A reference the analysis holds valid after a write of a whole own-mode
binding selects nothing strictly inside of it. -/
theorem surviving_clear {a : AState Ty} {x : String} {T : Ty} (decl : c.body.decl? x = some (T, .own))
    (mem : h ∈ (writeEffect c a (wholeOf x)).holders) (valid : h.invalid = none)
    (hw : w.Witness c.tc val act G s rt c.body h) (resolved : Joins.Resolved w.loc)
    (wf : rangesWellFormed s = true) (typed : rt (.binding act x) = some T)
    (outside : passedRefsOutside s act = true) : w.held.selectsInside (Place.binding act x) = false := by
  cases prim : c.tc.primitive T with
  | true =>
    refine primitive_clear (t := T) ?_ prim hw.1.2.2.2.2.1
    simp [RowEdit.addressTy, Place.binding, typed, RowEdit.route]
  | false =>
    have before := Creation.valid_after_write (c := c) decl prim mem valid hw.1.2.2.1
    have targets := hw.1.2.1
    have holds := hw.1.2.2.2.1
    by_cases root : w.loc.known.root = .binding x
    · rw [Creation.survives (c := c) resolved root before] at holds
      obtain ⟨one, base⟩ := Creation.selected_whole holds
      cases held : w.held with
      | owned v => rfl
      | ref q _ =>
        rw [held, one] at targets
        have eq : q = Place.binding act x := by simpa [Held.targets] using targets
        simp [Held.selectsInside, eq]
      | range q es _ =>
        rw [held] at base
        cases base
    · obtain ⟨q0, hq0⟩ := some_target hw
      obtain ⟨z, start, roots⟩ := known_start (fun bad => resolved _ bad rfl)
        (fun _ hz => start_rooted wf hz) holds hq0
      have away : ∀ q, (q ∈ w.targets ∨ w.held.base = some q) → (Place.binding act x).covers q = false := by
        intro q hq
        cases under : (Place.binding act x).covers q with
        | false => rfl
        | true =>
          have same : q.root = .binding act x := (ov_covers_iff.mp under).1
          rw [roots q hq] at same
          exact (root (start_binding outside start same)).elim
      cases held : w.held with
      | owned v => rfl
      | ref q _ =>
        rw [held] at targets
        have mem : q ∈ w.targets := by
          rw [← Option.some.inj targets]
          exact List.mem_singleton_self q
        simp [Held.selectsInside, away q (.inl mem)]
      | range q es _ => exact away q (.inr (by rw [held]; rfl))

/-- A reference the analysis holds valid after a write of a whole own-mode
binding depends on no key set in the binding: an argument's lies outside the
activation, and the write ends every reference that depends on one a location
in the binding selects [PRE-1, REF-2]. -/
theorem surviving_missed (law : LawfulCells c.tc) {a : AState Ty} {x : String} {T : Ty}
    (decl : c.body.decl? x = some (T, .own)) (mem : h ∈ (writeEffect c a (wholeOf x)).holders)
    (valid : h.invalid = none) (keys : HolderKeys c.tc val s rt c.body act G h)
    (apart : entryKeysApart s c.body act) (wf : rangesWellFormed s = true) (typed : rt (.binding act x) = some T)
    (outside : passedRefsOutside s act = true) {held : Held} (root : s.root? (.binding act h.name) = some held) :
    ∀ k ∈ held.selectors, (Place.binding act x).covers k = false := by
  intro k hk
  cases hit : (Place.binding act x).covers k with
  | false => rfl
  | true =>
    exfalso
    have here : k.root = .binding act x := (ov_covers_iff.mp hit).1
    rcases keys held root k hk with entry | ⟨d, hd, _, v, _, reads⟩
    · have out := (apart k entry).1
      simp [outsideAct, here] at out
    · have reads := KeySets.reads_iff.mp reads
      cases prim : c.tc.primitive T with
      | true =>
        have miss := RowKeyEdits.primitive_misses law prim (a := Place.binding act x)
          (by simp [RowEdit.addressTy, Place.binding, typed, RowEdit.route]) reads
        rw [hit] at miss
        cases miss
      | false =>
        obtain ⟨z, start, eq⟩ := reads_start wf reads
        have same := start_binding outside start (eq.symm.trans here)
        have test := (survivesWrite mem valid (by simp [Body.placeTy, wholeOf, decl, stepsTy, prim])
          (.path (wholeOf x)) (by simp [resolve, wholeOf])).2 d hd
        have hits : mayPrefixOrSelf c.tc c.proves (.path (wholeOf x)) d.selector = true :=
          LiveTargets.whole_hits c x (by rw [← same]; cases d.selector <;> rfl)
        rw [test] at hits
        cases hits

end Survives

section Step
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)}

omit [Code C P] in
/-- A stack has the types it had where its first frame moves within its
function and activation. -/
theorem rootTy_top {f' : Frame P} (act : f'.act = f.act) {fn j k : Nat}
    (point : R.nodeOf f.point = some (fn, j)) (next : R.nodeOf f'.point = some (fn, k)) :
    R.rootTy (f' :: callers) = R.rootTy (f :: callers) := by
  funext u r
  simp only [Realized.rootTy]
  cases r with
  | binding a x =>
    unfold stackRootTy
    cases ha : f.act == a with
    | true => simp [List.find?, act, ha, point, next]
    | false => simp [List.find?, act, ha]
  | state o =>
    unfold stackRootTy
    simp [List.findSome?_cons, act, point, next]
  | _ => rfl

/-- Every frame of a strand that goes on along an edge keeps the shared
targets, where the store after the step shares what the node leaves and what
the frames that wait hold. -/
theorem moved_lands (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers) {X : Strand P}
    (own : m'.strand? s = some X) {f' : Frame P} (stack : X.frames = f' :: callers) (act : f'.act = f.act)
    {fn j k : Nat} {b : Body Ty} {node : Node Ty} {out : AState Ty} {G : TargetMap}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (left : R.outAt fn j = some out) (next : R.nodeOf f'.point = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) (wf : rangesWellFormed m'.store = true)
    (top : ∀ y ∈ out.holders, y.invalid = none → (∃ a, R.stateAt fn k = some a ∧
        ∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      HolderShared R.tc (R.val m f) m'.store (R.rootTy st.frames m'.store) b f.act G y)
    (apart : entryKeysApart m'.store b f.act) (prepared : R.PreparedAt m'.store st.frames f)
    (keeps : ∀ g ∈ callers, Keeps R (R.val m g) m'.store st.frames g) :
    ∀ g ∈ X.frames, Keeps R (R.val m' g) m'.store X.frames g := by
  have types : R.rootTy X.frames = R.rootTy st.frames := by
    rw [stack, hfr]
    exact rootTy_top act point next
  intro g mem
  rw [stack] at mem
  rcases List.mem_cons.mp mem with rfl | hg
  · refine ⟨edge_lands (G := G) hfrom.1 hfrom.2.2.2.1 hfrom.2.2.1 own hfr (.inl ⟨callers, stack⟩) act body atNode left next edge
    wf (fun a state y hy valid kept => ?_) apart, ?_⟩
    · rw [types]
      exact top y hy valid ⟨a, state, kept⟩
    · intro fn' j' b' point' body'
      rw [next] at point'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
      rw [types, act]
      exact prepared fn j b' point body'
  · refine waiting_lands hfrom hfr own stack hg hg wf ?_
    exact (keeps g hg).types (congrFun types m'.store)

/-- A binding declared to own a value is none that holds a reference. -/
theorem own_free (reach : R.Reached m) {fn : Nat} {b : Body Ty} (body : R.prog[fn]? = some b) {x : String} {T : Ty}
    (decl : b.decl? x = some (T, .own)) {u : Store} {act : ActId} (names : ReferenceNames.Names u act b) :
    ∀ n held ts, u.root? (.binding act n) = some held → held.targets = some ts →
      (Place.binding act x).root ≠ .binding act n := by
  have user : machineName x = false := Creation.declared_name reach.1.2.2.2.2.2.2.2.2.1 body decl
  intro n held ts root targets same
  have eq : x = n := (Root.binding.inj same).2
  subst eq
  obtain ⟨r, sel⟩ := ReferenceNames.selects_some targets
  rcases names x r ⟨held, ts, root, targets, .inl sel⟩ with ⟨t, ref⟩ | ⟨y, rfl⟩ | ⟨i, rfl⟩
  · rw [decl] at ref
    cases ref
  · rw [Creation.entry_machine] at user
    cases user
  · rw [Creation.argument_machine] at user
    cases user

/-- What each frame of the strand keeps where the running frame puts an owned
value at a whole own-mode binding, after a write the analysis judged there,
and goes on along an edge. -/
theorem bound_lands (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers) {X : Strand P}
    (own : m'.strand? s = some X) {f' : Frame P} (stack : X.frames = f' :: callers) (act : f'.act = f.act)
    {fn j k : Nat} {b : Body Ty} {node : Node Ty} {out before : AState Ty} {G : TargetMap}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (left : R.outAt fn j = some out) (next : R.nodeOf f'.point = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) {x : String} {T : Ty} (decl : b.decl? x = some (T, .own))
    (output : out.holders = (writeEffect (ctxAt R.tc (R.pr fn) b j) before (wholeOf x)).holders)
    (paths : ∀ y ∈ out.holders, y.invalid = none → ∀ l ∈ y.targets, Joins.Resolved l ∧ l.suffixResolved)
    {u : Store} (wf : rangesWellFormed u = true)
    (top : ∀ y ∈ out.holders, y.invalid = none → (∃ a, R.stateAt fn k = some a ∧
        ∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      HolderShared R.tc (R.val m f) u (R.rootTy st.frames u) b f.act G y)
    (apart : entryKeysApart u b f.act) (prepared : R.PreparedAt u st.frames f) (keeps : ∀ g ∈ callers, Keeps R (R.val m g) u st.frames g)
    (below : ∀ g ∈ callers, ∀ r, Named R u g r → ExitFacts.accessible g.act r)
    (outside : passedRefsOutside u f.act = true) (names : ReferenceNames.Names u f.act b) {v : Owned}
    (put : u.put (Place.binding f.act x) (some (.owned v)) = some m'.store) :
    rangesWellFormed m'.store = true ∧ ∀ g ∈ X.frames, Keeps R (R.val m' g) m'.store X.frames g := by
  have reach := hfrom.1
  have law : LawfulCells R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
    exact law
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hfrom.2.2.1
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  have older : ∀ g ∈ callers, g.act.2 < f.act.2 := fun g hg => ((List.pairwise_cons.mp order).1 g hg).2
  have user : machineName x = false := Creation.declared_name reach.1.2.2.2.2.2.2.2.2.1 body decl
  have free := own_free reach body decl names
  have set := put
  rw [Place.binding, Store.put_root] at set
  have set : m'.store = u.setRoot (.binding f.act x) (some (.owned v)) := (Option.some.inj set).symm
  have wf' : rangesWellFormed m'.store = true := by
    rw [set]
    apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact List.all_eq_true.mp wf z (List.mem_filter.mp hz).1
  have types : R.rootTy st.frames m'.store = R.rootTy st.frames u := by
    refine RowShares.stackRootTy_put put ?_
    intro _ g hg c hc n hn same
    obtain ⟨eq, name⟩ := Root.binding.inj same
    subst name
    have running : g = f := by
      rw [hfr] at hg
      rcases List.mem_cons.mp hg with h | h
      · exact h
      · exact absurd (older g h) (by rw [← eq]; exact Nat.lt_irrefl _)
    subst running
    rw [point, Option.bind_some] at hc
    obtain rfl := Option.some.inj (body.symm.trans hc)
    obtain ⟨t, ref⟩ := Guards.binder_ref reach.1.2.2.2.1 body hn
    rw [decl] at ref
    cases ref
  have typed : R.rootTy st.frames u (.binding f.act x) = some T := by
    rw [hfr]
    simp [Realized.rootTy, stackRootTy, point, body, decl]
  have place : typedAt R.tc u (R.rootTy st.frames u) T (Place.binding f.act x) = true := by
    simp [typedAt, Place.binding, typed, typeUnder, Place.covers]
  have plain : ∀ y : Held, some (Held.owned v) = some y → y.targets = none := fun y eq => by
    cases eq
    rfl
  have refs : RefsKept u m'.store f.act := .of_put put plain free
  have temps : R.PreparedAt m'.store st.frames f := by
    intro fn' j' b' point' body'
    refine ⟨fun i y t param held z root sel => ?_, prepared_kept refs (prepared fn' j' b' point' body').2⟩
    have before : u.root? (.binding f.act (tempName "arg" i)) = some held := by
      rw [← root, set]
      refine (Store.root?_setRoot_other _ _ fun eq => ?_).symm
      have name : tempName "arg" i = x := (Root.binding.inj eq).2
      rw [← name, Creation.argument_machine] at user
      cases user
    have away := RowTail.anchor_outside outside before sel x
    rw [types, RowTail.typed_congr (s := m'.store) (u := u) (by
      rw [set]
      exact Store.root?_setRoot_other _ _ away)]
    exact (prepared fn' j' b' point' body').1 i y t param held z before sel
  refine ⟨wf', moved_lands (G := G) hfrom hfr own stack act point body atNode left next edge wf'
    (fun y hy valid kept => ?_) (apart_kept refs apart) temps fun g hg => ?_⟩
  · have shared := top y hy valid kept
    have mem : y ∈ (writeEffect (ctxAt R.tc (R.pr fn) b j) before (wholeOf x)).holders := by
      rw [← output]
      exact hy
    rw [types]
    refine shared.put law (paths y hy valid) wf put plain (fun c eq => by cases eq) place (fun held root => ?_)
      (fun held root k hk _ => surviving_missed (c := ctxAt R.tc (R.pr fn) b j) law decl mem valid shared.2 apart wf
        typed outside root k hk) free
    obtain ⟨w, hw⟩ := shared.1
    have clear := surviving_clear (c := ctxAt R.tc (R.pr fn) b j) decl mem valid hw
      (paths y hy valid w.loc hw.1.2.2.1).1 wf typed outside
    rw [Option.some.inj (root.symm.trans hw.1.1)]
    exact clear
  · have other : ∀ r, ExitFacts.accessible g.act r → r ≠ .binding f.act x := by
      intro r reached eq
      subst eq
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (older g hg) reached.2)
    have same : ∀ r, ExitFacts.accessible g.act r → m'.store.root? r = u.root? r := fun r reached => by
      rw [set]
      exact Store.root?_setRoot_other _ _ (other r reached)
    exact Keeps.kept reach wf (.of_same fun n => same _ ⟨rfl, Nat.le_refl _⟩)
      (fun r named => same r (below g hg r named)) (fun r _ _ => congrFun types r) (keeps g hg)

end Step

end SharesKept
end Kernel
