module

public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.OwnProofs.CountControls
public import Whitefoot.ConcurrencyProof.ReplayEffects
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.SourceHandles

/-!
# The host's steps keep the count of handles (#1876)

No value that passes between a program and the host holds a handle
(`HostValuesHoldNoHandle`), nor does a value the host writes over, so an
input, a host call, the production of its outcome and the resume with it move
none: each writes a value without a handle over a place that has none. The
place an outcome or an input goes to is empty or of a primitive type when the
row has run (`dest_empty`), and a write of such a value adds no handle to a
place it overlaps (`put_adds`), so one argument covers the writes a call makes
at once and those the host makes while the strand waits.
-/

@[expose] public section


namespace Kernel
namespace HandleCount

/-- A write adds to the handles at a place at most those of its value. -/
theorem put_adds {s t : Store} {p q : Place} {w : Option Held} (put : s.put p w = some t) (o : ObjId) :
    heldCount o (t.get? q) ≤ heldCount o (s.get? q) + heldCount o w := by
  by_cases meets : p.overlaps q = false
  · rw [StateProof.get?_put_apart put meets]
    omega
  have meets : p.overlaps q = true := by simpa using meets
  unfold Place.overlaps at meets
  rcases Bool.or_eq_true_iff.mp meets with above | below
  · -- the place lies in the value written
    obtain ⟨root, tail, path⟩ := ov_covers_iff.mp above
    have here : q = ⟨p.root, p.path ++ tail⟩ := by
      obtain ⟨r, l⟩ := q
      cases root
      cases path
      rfl
    rw [here, StorePut.get?_append, StateProof.get?_put_self put]
    cases tail with
    | nil =>
      show heldCount o w ≤ _
      omega
    | cons i tail =>
      cases w with
      | none =>
        show 0 ≤ _
        omega
      | some v =>
        cases v with
        | owned v =>
          show heldCount o ((v.at? (i :: tail)).map Held.owned) ≤ _
          cases part : v.at? (i :: tail) with
          | none =>
            show 0 ≤ _
            omega
          | some u =>
            obtain ⟨rest, cut⟩ := Option.isSome_iff_exists.mp (StateProof.setAt_of_at (List.cons_ne_nil _ _) part)
            have count := value_set cut o
            rw [part] at count
            have count : rest.handles.count o + u.handles.count o = v.handles.count o + 0 := count
            show u.handles.count o ≤ _ + v.handles.count o
            omega
        | ref _ =>
          show 0 ≤ _
          omega
        | range _ _ =>
          show 0 ≤ _
          omega
  · -- the write is in a part of the place
    obtain ⟨root, tail, path⟩ := ov_covers_iff.mp below
    cases tail with
    | nil =>
      have here : q = p := by
        obtain ⟨r, l⟩ := q
        obtain ⟨r', l'⟩ := p
        cases root
        rw [List.append_nil] at path
        cases path
        rfl
      rw [here, StateProof.get?_put_self put]
      omega
    | cons i tail =>
      obtain ⟨r, l⟩ := q
      obtain ⟨r', l'⟩ := p
      cases root
      have path : l ++ i :: tail = l' := path
      subst path
      obtain ⟨j, rest, split⟩ : ∃ j rest, l ++ i :: tail = j :: rest := by
        cases l with
        | nil => exact ⟨_, _, rfl⟩
        | cons j l => exact ⟨_, _, rfl⟩
      rw [split] at put
      obtain ⟨v, v', y, before, rfl, edit, after⟩ := StorePut.putPart put
      rw [← split] at edit
      obtain ⟨x, x', left, right, inner⟩ := RowEdit.setAt_inside (List.cons_ne_nil i tail) edit
      have count := value_set inner o
      have old : s.get? ⟨r, l⟩ = some (.owned x) := by
        cases l with
        | nil =>
          rw [Store.get?_root, before]
          exact congrArg _ (congrArg _ (Option.some.inj left))
        | cons k l => simp only [Store.get?, before, left, Option.map_some]
      have new : t.get? ⟨r, l⟩ = some (.owned x') := by
        cases l with
        | nil =>
          rw [Store.get?_root, after]
          exact congrArg _ (congrArg _ (Option.some.inj right))
        | cons k l => simp only [Store.get?, after, right, Option.map_some]
      rw [old, new]
      have count : x'.handles.count o + _ = x.handles.count o + heldCount o (y.map Held.owned) := count
      show x'.handles.count o ≤ x.handles.count o + heldCount o (y.map Held.owned)
      omega

/-- The writes of values without a handle add none to any place. -/
theorem pairs_add {P : Type} {s : StrandId} {holding : List ObjId} {q : Place} {o : ObjId} :
    ∀ (ws : List (Place × Held)) {m m' : Machine P}, writePairs m s holding ws = .ok m' →
      (∀ w ∈ ws, w.2.handleList = []) → heldCount o (m.store.get? q) = 0 → heldCount o (m'.store.get? q) = 0
  | [], _, _, h, _, empty => by
    simp only [writePairs] at h
    cases h
    exact empty
  | (p, v) :: ws, m, m', h, bare, empty => by
    simp only [writePairs] at h
    split at h
    · rename_i n written
      refine pairs_add ws h (fun w hw => bare w (List.mem_cons_of_mem _ hw)) ?_
      have adds := put_adds (q := q) (StoreSame.lifecycleWrite_put written) o
      have none_ : heldCount o (some v) = 0 := by
        show v.handleList.count o = 0
        rw [bare (p, v) List.mem_cons_self]
        rfl
      omega
    · cases h

end HandleCount

namespace CountHost

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount CountRows CountControls Hold HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' M1 m₂ : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {accs : List Access} {eff e : List Effect} {hist hist' : Option (List (ObjId × ObjKind × Ty))} {xs : List (Strand P)}

/-! ## Writes that move no handle -/

omit [Code C P] [DecidableEq Ty] in
/-- A write of a value without a handle keeps the types of the handles, whatever
the type of the place. -/
theorem says_bare {t t' : Store} {q : Place} {v : Held} (bare : v.handleList = []) (put : t.put q (some v) = some t')
    (h : (says R hist xs).holds t) : (says R hist xs).holds t' := by
  intro H eq r ty root
  by_cases same : r = q.root
  · rw [same] at root ⊢
    refine (h H eq _ _ root).put put fun w hw => .inr fun x is => ?_
    obtain rfl := Option.some.inj hw
    rw [is] at bare
    exact bare_of_handles bare
  · exact (h H eq _ _ root).apart put same

omit [Code C P] [DecidableEq Ty] in
/-- A write of a value without a handle over a place that has none. -/
theorem write_none {M M' : Machine P} {hs held : List ObjId} {d : Place} {v : Held} (unique : Unique M.store)
    (ok : lifecycleWrite M s held d v = .ok M') (out : StatesHeld M hs) (sub : ∀ o ∈ held, o ∈ hs)
    (mine : ∀ a x, d.root = .binding a x → R.order.home a.1 = s) (bare : v.handleList = [])
    (empty : ∀ o, heldCount o (M.store.get? d) = 0) :
    Moves R.order.home s hs [] [] [] (fun _ => 0) (fun _ => 0) M M' (says R hist xs) := by
  have moved := Moves.write (home := R.order.home) (Θ := says R hist xs) unique ok out sub
    (fun a x root _ => mine a x root)
    fun _ put before => says_bare bare put before
  have before : (fun o => v.handleList.count o) = fun _ => 0 := by
    funext o
    rw [bare]
    rfl
  have after : (fun o => heldCount o (M.store.get? d)) = fun _ => 0 := funext empty
  rw [before, after] at moved
  exact moved

omit [Code C P] [DecidableEq Ty] in
/-- Writes of values without a handle over places that have none. -/
theorem writes_none {hs held : List ObjId} (sub : ∀ o ∈ held, o ∈ hs) :
    ∀ (ws : List (Place × Held)) {M M' : Machine P}, Unique M.store → writePairs M s held ws = .ok M' →
      StatesHeld M hs → (∀ w ∈ ws, ∀ a x, w.1.root = .binding a x → R.order.home a.1 = s) →
      (∀ w ∈ ws, w.2.handleList = []) → (∀ w ∈ ws, ∀ o, heldCount o (M.store.get? w.1) = 0) →
      Moves R.order.home s hs [] [] [] (fun _ => 0) (fun _ => 0) M M' (says R hist xs)
  | [], M, _, _, ok, _, _, _, _ => by
    simp only [writePairs] at ok
    cases ok
    exact .still rfl rfl rfl rfl rfl
  | (d, v) :: ws, M, M', unique, ok, out, mine, bare, empty => by
    simp only [writePairs] at ok
    split at ok
    · rename_i N written
      have first := write_none (R := R) (hist := hist) (xs := xs) unique written out sub (mine _ List.mem_cons_self) (bare _ List.mem_cons_self)
        (empty _ List.mem_cons_self)
      have one : writePairs M s held [(d, v)] = .ok N := by simp only [writePairs, written]
      have still : StatesHeld N hs := by
        refine fun o ho => ⟨fun zero => ?_, first.shared (out o ho).2⟩
        have eq := first.balance o
        have count := put_count unique (StoreSame.lifecycleWrite_put written) o
        have none_ : heldCount o (some v) = 0 := by
          show v.handleList.count o = 0
          rw [show v.handleList = [] from bare _ List.mem_cons_self]
          rfl
        have zero' : heldCount o (M.store.get? d) = 0 := empty _ List.mem_cons_self o
        have := (out o ho).1
        have eq : N.outstanding o + (storeHandles M.store).count o + 0 =
          M.outstanding o + (storeHandles N.store).count o + 0 := eq
        omega
      have rest := writes_none sub ws (first.unique unique) ok still
        (fun w hw => mine w (List.mem_cons_of_mem _ hw)) (fun w hw => bare w (List.mem_cons_of_mem _ hw))
        fun w hw o => pairs_add _ one (fun x hx => by rw [List.mem_singleton.mp hx]; exact bare _ List.mem_cons_self)
          (empty w (List.mem_cons_of_mem _ hw) o)
      exact (first.trans rest).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
    · cases ok

/-! ## The places written -/

/-- The place a control sends a value to after its row holds no handle then:
it is a binding that owns nothing, it is empty, or its type is primitive. -/
theorem dest_empty (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl) {q : Place}
    (hq : q ∈ ctl.pendingDest) (o : ObjId) : heldCount o (u.get? q) = 0 := by
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  obtain ⟨agrees, _⟩ := OpenStates.running_agrees run running stack
  obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
  rw [rf.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [rf.body] at body
  obtain rfl := Option.some.inj body
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
      atNode := rf.hn, state
      out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
      agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
      history := run }
  have hd : q ∈ d.ctl.pendingDest := hq
  rcases RowOwners.dest_holds d hd with ⟨y, own⟩ | empty | ⟨p, t, copied⟩
  · exact quiet_count (dest_quiet reach run running stack res hq (x := y) (by rw [own]; rfl)) o
  · rw [show u.get? q = none from empty]
    rfl
  · cases value : u.get? q with
    | none => rfl
    | some v =>
      cases v with
      | ref | range => rfl
      | owned v =>
        show v.handles.count o = 0
        rw [no_handles (copied.value v value).2]
        rfl

/-- What a host call's premise says of the values one row passes. -/
theorem host_bare {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    {o : StrandId} {cs : Counts} {env : Env}
    (none_ : (Control.host name args waits dest writes n : Control P).hostHandles env o cs u = []) :
    args.flatMap Owned.handles = [] ∧ (env.inputs.hostOutcome o cs.hostCalls).handleList = [] ∧
      (∀ v ∈ env.inputs.hostWrites o cs.hostCalls, v.handleList = []) ∧
      ∀ q ∈ writes, ∀ i, heldCount i (u.get? q) = 0 := by
  unfold Control.hostHandles at none_
  obtain ⟨front, held⟩ := List.append_eq_nil_iff.mp none_
  obtain ⟨front, written⟩ := List.append_eq_nil_iff.mp front
  obtain ⟨args, outcome⟩ := List.append_eq_nil_iff.mp front
  refine ⟨args, outcome, fun v hv => List.flatMap_eq_nil_iff.mp written v hv, fun q hq i => ?_⟩
  have empty := List.flatMap_eq_nil_iff.mp held q hq
  cases value : u.get? q with
  | none => rfl
  | some v =>
    rw [value] at empty
    show v.handleList.count i = 0
    rw [show v.handleList = [] from empty]
    rfl

/-- Each pair a host call writes is at one of its places, with a value the
host gives. -/
theorem pair_of {writes : List Place} {vs : List Held} {st : Strand P} (red : st.redirect = []) {w : Place × Held}
    (hw : w ∈ (writes.map st.reached).zip vs) : w.1 ∈ writes ∧ w.2 ∈ vs := by
  obtain ⟨left, right⟩ := List.of_mem_zip (a := w.1) (b := w.2) hw
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp left
  rw [Strand.reached_nil red] at eq
  exact ⟨eq ▸ hq, right⟩

/-! ## The controls -/

omit [Code C P] [DecidableEq Ty] in
theorem setL_self {xs : List (Strand P)} (nd : (xs.map Strand.id).Nodup) (mem : st ∈ xs) : setL xs st = xs := by
  obtain ⟨l, r, split, set⟩ := split_set nd mem (st' := st) rfl
  rw [set, ← split]

theorem input {dest : Place} {n : P} (T : Taken R m st f callers u evs (.input dest n) M1 fn j b node hist hist' m₂)
    (none_ : (Control.input dest n : Control P).hostHandles R.env f.origin (m.counts f.origin) u = [])
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.input dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have strands := ctlInput_strands hss
  rw [T.row.hM1s] at strands
  obtain ⟨y, own⟩ := OpenStates.dest_own T.reach T.running T.res rfl dest List.mem_cons_self
  have root : dest.root = .binding f.act y := congrArg Place.root own
  simp only [applyControl] at hss
  split at hss
  · rename_i M2 made
    cases hss
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred,
      T.row.hM1c] at made
    refine T.onward (((T.moves.trans (write_none (T.moves.unique T.unique) made (T.count.out T.row.hmem T.moves)
      T.writes (fun a x eq => T.act_of root eq) none_ (by
        rw [T.row.hM1]
        exact dest_empty T.reach T.run T.running T.row.hfr T.res List.mem_cons_self))).trans (.setCounts _ _ _)).trans
          (.setStrand _ _)) strands (fun q => ?_) back
    simp [Control.carriedHandles, Control.handles, Control.passes]
  · cases hss

/-- A host call in its own row: one that waits leaves its strand waiting, and
one that does not writes what the host writes and then its outcome. -/
theorem host {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    (T : Taken R m st f callers u evs (.host name args waits dest writes n) M1 fn j b node hist hist' m₂)
    (none_ : (Control.host name args waits dest writes n : Control P).hostHandles R.env f.origin
      (m.counts f.origin) u = [])
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.host name args waits dest writes n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  obtain ⟨given, outcome, written, held⟩ := host_bare none_
  obtain ⟨mode, strands, waited⟩ := ctlHost_strands hss
  rw [T.row.hM1s] at strands
  have mine : ∀ q ∈ dest :: writes, ∀ a x, q.root = .binding a x → R.order.home a.1 = st.id := by
    intro q hq a x root
    have near := StackOrder.hostPlaces T.reach T.running T.res q hq
    rw [root] at near
    exact near.1.trans T.act
  have moved : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m m₂
    (says R hist' m₂.strands) := by
    have start : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m M1
      (says R hist' m₂.strands) := by
      have base := T.moves
      have carried : (fun o => (Control.host name args waits dest writes n : Control P).carriedHandles.count o) =
          fun _ => 0 := by
        funext o
        show (args.flatMap Owned.handles).count o = 0
        rw [given]
        rfl
      rwa [carried] at base
    simp only [applyControl] at hss
    cases waits with
    | true =>
      simp only [↓reduceIte] at hss
      split at hss
      · cases hss
      · cases hss
        exact (((start.trans (.setCounts _ _ _)).trans (.emit _ _ _)).trans (.setStrand _ _)).weaken (fun _ h => h)
          (fun _ h => h) fun _ => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hss
      split at hss
      · cases hss
      · rename_i N wrote
        split at hss
        · rename_i N' made
          cases hss
          have red : ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).redirect = [] := T.row.hred
          have before := ((start.trans (.setCounts _ f.origin
            { M1.counts f.origin with hostCalls := (M1.counts f.origin).hostCalls + 1 })).trans
            (.emit _ st.id [.hostNow name args (M1.counts f.origin).hostCalls
              (R.env.inputs.hostOutcome f.origin (M1.counts f.origin).hostCalls)
              (((writes.map ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached).zip
                (R.env.inputs.hostWrites f.origin (M1.counts f.origin).hostCalls)).map Prod.snd) accs])).weaken
              (new' := []) (qs := []) (fun _ h => h) (fun _ h => h) (c := fun _ => 0) (d := fun _ => 0) fun _ => rfl
          have pairs : ∀ w ∈ (writes.map ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached).zip
              (R.env.inputs.hostWrites f.origin (M1.counts f.origin).hostCalls), w.1 ∈ writes ∧ w.2.handleList = [] := by
            intro w hw
            obtain ⟨left, right⟩ := pair_of red hw
            rw [T.row.hM1c] at right
            exact ⟨left, written _ right⟩
          have store : ∀ (c : Counts) (ks : List EvKind), ((M1.setCounts f.origin c).emit st.id ks).store = u := by
            intro c ks
            rw [Machine.emit_store]
            exact T.row.hM1
          have both := (before.trans (writes_none T.writes _ (before.unique T.unique) wrote
            (T.count.out T.row.hmem before) (fun w hw => mine _ (List.mem_cons_of_mem _ (pairs w hw).1))
            (fun w hw => (pairs w hw).2) fun w hw o => by
              rw [store]
              exact held _ (pairs w hw).1 o)).weaken (new' := []) (qs := []) (fun _ h => h) (fun _ h => h)
            (c := fun _ => 0) (d := fun _ => 0) fun _ => rfl
          rw [Strand.reached_nil red] at made
          exact ((both.trans (write_none (both.unique T.unique) made (T.count.out T.row.hmem both) T.writes
            (mine dest List.mem_cons_self) (by rw [T.row.hM1c]; exact outcome) fun o =>
              pairs_add _ wrote (fun w hw => (pairs w hw).2) (by
                rw [store]
                exact dest_empty T.reach T.run T.running T.row.hfr T.res List.mem_cons_self o))).trans
            (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
        · cases hss
  have none_begun : (∀ o, mode.begun o = false) ∧ awaited mode = [] := by
    rcases waited with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · show (∀ o, st.mode.begun o = false) ∧ awaited st.mode = []
      rw [T.row.hmode]
      exact ⟨fun _ => rfl, rfl⟩
    · exact ⟨fun _ => rfl, rfl⟩
  refine T.count.same T.live T.nodup moved T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h)
    T.row.hpend0 T.row.hpend0 T.going (fun g hg => ?_) (fun i hi => ?_) back
    (T.linked none_begun.2 fun g hg => (List.mem_cons.mp hg).elim
      (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl)
  · rw [T.kids_eq]
    simp [kids, none_begun.2]
  · have here : mark st o = mark { st with frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, mode } o := by
      have run : (Mode.run : Mode P).begun o = false := rfl
      simp only [mark, T.row.hmode, run, none_begun.1 o]
    show mark { st with frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, mode } o + 0 + 0 =
      mark st o + 0 + 0
    rw [here]
  · rw [T.row.hfr] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
  · have hi : i ∈ awaited mode := hi
    rw [none_begun.2] at hi
    cases hi

omit [Code C P] [DecidableEq Ty] in
/-- A host call that ends the execution records its call just before the
end. -/
theorem ends_by_host {env : Env} {fs : List (Frame P)} {name : String} {args : List Owned} {status : Held}
    {dest : Option Place} (recording : M1.record = true)
    (hss : applyControl env M1 st f fs (.endExecution name args status dest) accs eff = .next m₂ e) :
    m₂.ended = some [status] ∧ m₂.objects = M1.objects ∧ m₂.endedByHost = M1.endedByHost ∧ EndsByHost m₂.trace := by
  simp only [applyControl] at hss
  split at hss
  · cases hss
  · cases hss
    unfold Machine.emit
    split
    · let d : Event := ⟨st.id, .hostCall name args (M1.counts f.origin).hostCalls, M1.originOf st.id, false⟩
      let x : Event := ⟨st.id, .ended, M1.originOf st.id, false⟩
      refine ⟨rfl, rfl, rfl, .inr ⟨M1.trace.size, d, x, name, args, (M1.counts f.origin).hostCalls, ?_, ?_, rfl, rfl,
        rfl⟩⟩
      · show (M1.trace ++ #[d, x])[M1.trace.size]? = some d
        rw [Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · show (M1.trace ++ #[d, x])[M1.trace.size + 1]? = some x
        rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rfl
    · rename_i off
      exact (off recording).elim

/-- A host call that ends the execution leaves each handle where it was: the
status holds none. -/
theorem ended {name : String} {args : List Owned} {status : Held} {dest : Option Place}
    (T : Taken R m st f callers u evs (.endExecution name args status dest) M1 fn j b node hist hist' m₂)
    (none_ :
      (Control.endExecution name args status dest : Control P).hostHandles R.env f.origin (m.counts f.origin) u = [])
    (recording : M1.record = true)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.endExecution name args status dest) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    m₂.ended.isSome = true ∧ HandlesCountedIn m₂ ∧ EndsByHost m₂.trace := by
  obtain ⟨given, bare⟩ := List.append_eq_nil_iff.mp none_
  have store := StackOrder.end_store hss
  have strands := ctlEnd_strands hss
  obtain ⟨done, objects, source, traced⟩ := ends_by_host recording hss
  have counted : Count R (fun _ => 0) M1 hist' := by
    refine T.count.same T.live T.nodup (by rw [← strands]; exact T.moves) T.row.hmem rfl rfl
      (by rw [T.row.hM1s, setL_self T.nodup T.row.hmem]) rfl rfl (.refl _) (fun o => ?_) (fun _ h => h) T.row.hpend0
      T.row.hpend0 T.going (fun g hg => ⟨g, hg, rfl⟩) (fun i hi => by rw [T.row.hmode] at hi; cases hi) ?_
      (fun _ _ h => h)
    · show _ + 0 + 0 = _ + 0 + (args.flatMap Owned.handles).count o
      rw [given]
      rfl
    · exact ⟨StatementBindings.back_congr back.names strands.symm store.symm,
        fun x hx => back.homes x (strands ▸ hx), fun edge => edge.back T.trace,
        fun y hy ne owes a ha eq => store ▸ back.stays y hy ne owes a ha eq, fun H eq =>
          ⟨fun r t root => (back.typed H eq).roots r t (strands ▸ root), fun o d h =>
            (back.typed H eq).binders o d (StatementBindings.names_congr strands.symm store.symm h),
            fun y hy v result a x to link t root =>
              (back.typed H eq).results y hy v result a x to link t (strands ▸ root), (back.typed H eq).delivers⟩⟩
  refine ⟨by rw [done]; rfl, fun o ob found live => ?_, traced⟩
  have one := counted.counted o ob (by simpa only [Machine.obj?, objects] using found) live
  rw [one]
  have later : ∀ i, m₂.joinsLater i = M1.joinsLater i := by
    intro i
    unfold Machine.joinsLater
    rw [strands]
  have running : M1.ended = none := T.moves.ended.trans T.live
  unfold handlesHeld
  simp only [store, strands, done, running, later, source, returnedHandles, Option.getD_some, Option.getD_none, List.flatMap_cons,
    List.flatMap_nil, bare, List.append_nil]

/-! ## A strand that waits -/

/-- What a strand that waits for the host has it write holds no handle, nor
does the place its outcome goes to, nor what the host gives it. -/
theorem waiting_bare {m : Machine P} (premise : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u) (reach : R.Reached m)
    (run : R.AgreedRun m) {x : Strand P} (hx : x ∈ m.strands) {k : Nat} {dest : Place} {writes : List Place} {next : P}
    {produced : Option Held} (mode : x.mode = .host k dest writes next produced) :
    (R.env.inputs.hostOutcome x.origin k).handleList = [] ∧
      (∀ v ∈ R.env.inputs.hostWrites x.origin k, v.handleList = []) ∧
      ∀ q ∈ dest :: writes, ∀ o, heldCount o (m.store.get? q) = 0 := by
  refine OtherRoots.waiting (R := R) (Q := fun m x => ∀ k dest writes next produced,
    x.mode = .host k dest writes next produced → (R.env.inputs.hostOutcome x.origin k).handleList = [] ∧
      (∀ v ∈ R.env.inputs.hostWrites x.origin k, v.handleList = []) ∧
      ∀ q ∈ dest :: writes, ∀ o, heldCount o (m.store.get? q) = 0) ?_ ?_ ?_ reach run x hx ⟨_, _, _, _, _, mode⟩
    k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here agreed _ step made path k d ws n p mode
    cases (show (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) = .host k d ws n p from mode)
    have res : R.result m st f = .ok store evs (.host name args true dest writes next) := made.row
    obtain ⟨_, outcome, written, held⟩ := host_bare (premise m ⟨here.2.2.1, path⟩ s st f store evs _ made.running res)
    refine ⟨outcome, written, fun q hq o => ?_⟩
    have stored : m₁.store = store := OtherRoots.made_store made step
    rw [stored]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact dest_empty here agreed made.running made.frames res List.mem_cons_self o
    · exact held q hq o
  · intro m m' x here _ before _ waits same old k d ws n p mode
    obtain ⟨outcome, written, empty⟩ := old k d ws n p mode
    refine ⟨outcome, written, fun q hq o => ?_⟩
    rw [FrameStep.get?_of_root (same q.root (OtherRoots.host_readable here before mode q hq))]
    exact empty q hq o
  · intro m m' x k d ws n here _ step before mode old k' d' ws' n' p mode'
    cases (show (Mode.host k d ws n (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) = .host k' d' ws' n' p
      from mode')
    obtain ⟨outcome, written, empty⟩ := old k d ws n none mode
    refine ⟨outcome, written, fun q hq o => ?_⟩
    obtain ⟨ks, u, wrote, rfl⟩ := OtherRoots.produced_writes here before mode step
    show heldCount o (u.store.get? q) = 0
    refine pairs_add _ wrote (fun w hw => written _ (List.of_mem_zip (a := w.1) (b := w.2) hw).2) ?_
    rw [Machine.emit_store]
    exact empty q hq o

/-- The writes of a strand at the host are at places of its own. -/
theorem host_mine (reach : R.Reached m) {x : Strand P} (hx : x ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} (mode : x.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, ∀ a z, q.root = .binding a z → R.order.home a.1 = x.id := by
  intro q hq a z root
  have read := OtherRoots.host_readable reach hx mode q hq
  rw [root] at read
  exact read

/-- The host's production of an outcome keeps the count of handles, and their
types where the machine it leaves has a list. -/
theorem production (premise : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (reach : R.Reached m) (run : R.AgreedRun m)
    (count : Count R (fun _ => 0) m hist) (typed : ∀ H, hist' = some H → HandleTypes.Passed R H m m')
    (homes : ∀ x ∈ m'.strands, R.order.home x.id = x.id)
    (step : stepAt R.code R.env m (.host s) = some m') : Count R (fun _ => 0) m' hist' := by
  obtain ⟨st, k, dest, writes, next, live, _, mem, sid, open_, mode, strands⟩ := HostCalls.produced_strands step
  subst sid
  obtain ⟨ks, u, wrote, whole⟩ := OtherRoots.produced_writes reach mem mode step
  obtain ⟨_, written, empty⟩ := waiting_bare premise reach run mem mode
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have idle : st.pending = [] := HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  have unique := reach.2.2.1.wellFormed.2.1
  have start : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m (m.emit st.id ks)
      (says R hist' m'.strands) := .emit _ _ _
  have wrote' := writes_none (R := R) (hist := hist') (xs := m'.strands) (s := st.id) (hs := st.holding)
    (fun o h => ExitSeparate.writeHolding_mem shape.within h) _ (start.unique unique) wrote (count.out mem start)
    (fun w hw => host_mine reach mem mode _ (List.mem_cons_of_mem _ (List.of_mem_zip (a := w.1) (b := w.2) hw).1))
    (fun w hw => written _ (List.of_mem_zip (a := w.1) (b := w.2) hw).2)
    fun w hw o => by
      rw [Machine.emit_store]
      exact empty _ (List.mem_cons_of_mem _ (List.of_mem_zip (a := w.1) (b := w.2) hw).1) o
  have moved : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m m'
    (says R hist' m'.strands) := by
    generalize says R hist' m'.strands = Θ at start wrote' ⊢
    rw [whole]
    refine ((start.trans wrote').trans (Moves.still (m := u) ?_ ?_ ?_ ?_ ?_)).weaken (fun _ h => h) (fun _ h => h)
      fun _ => rfl
    all_goals rfl
  have back : Whole R st.id m m' hist' := by
    have inv := reach.2.2.1.inv
    have more := (FrameStep.stepAt_rel inv step).trace
    refine ⟨StatementBindings.production_back reach step, homes, fun edge => edge.back more, fun _ _ _ _ a there _ => ?_,
      typed⟩
    have acts : m'.store.acts = m.store.acts := by
      rw [whole]
      exact (ReplayEffects.writePairs_moves wrote).1.trans (by rw [Machine.emit_store])
    rw [acts]
    exact there
  refine count.same live nd moved mem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h) idle idle open_
    (fun g hg => ⟨g, hg, rfl⟩) (fun i hi => by cases hi) back
    (fun a i link => by
      refine Linked.back ?_ ?_ link
      · exact rfl
      · exact fun k hk j hj => ⟨k, hk, rfl, hj⟩)
  · simp [kids, awaited, mode]
  · simp [mark, mode, Mode.begun]

/-- A strand's resume with the outcome of its host call keeps the count of
handles. -/
theorem resume (premise : ∀ u, R.PassesThrough m u → R.HostValuesHoldNoHandleAt u)
    (reach : R.Reached m) (run : R.AgreedRun m)
    (count : Count R (fun _ => 0) m hist) (live : m.ended = none) (found : m.strand? st.id = some st)
    (open_ : st.completed = false) (more : m.exhausted R.env = false) (idle : st.pending = []) {k : Nat} {dest : Place}
    {writes : List Place} {produced : Option Held} {g : Frame P} {rest : List (Frame P)}
    (frames : st.frames = g :: rest) (mode : st.mode = .host k dest writes g.point produced)
    (hss : stepStrand R.code R.env m st.id = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have strands := resumed_strands live found open_ more idle frames mode hss
  obtain ⟨v, m₁, given, wrote, eq⟩ := HostCalls.resume_step live found open_ more idle mode hss
  obtain ⟨outcome, _, empty⟩ := waiting_bare premise reach run mem mode
  have bare : v.handleList = [] := by
    rcases (HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).2 with none' | some'
    · cases none'.symm.trans given
    · rw [Option.some.inj (given.symm.trans some')]
      exact outcome
  rw [Strand.reached_nil shape.redirect] at wrote
  have unique := reach.2.2.1.wellFormed.2.1
  have start : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m (m.emit st.id [.hostResume k])
      (says R hist' m₂.strands) := .emit _ _ _
  have put := write_none (R := R) (hist := hist') (xs := m₂.strands) (start.unique unique) wrote (count.out mem start)
    (fun o h => ExitSeparate.writeHolding_mem shape.within h) (host_mine reach mem mode dest List.mem_cons_self) bare
    (by
      intro o
      rw [Machine.emit_store]
      exact empty dest List.mem_cons_self o)
  have moved : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) m m₂
    (says R hist' m₂.strands) := by
    generalize says R hist' m₂.strands = Θ at start put ⊢
    rw [eq]
    exact ((start.trans put).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => rfl
  refine count.same live nd moved mem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h) idle idle open_
    (fun k hk => ⟨k, hk, rfl⟩) (fun i hi => by cases hi) back
    (fun a i link => by
      refine Linked.back ?_ ?_ link
      · exact rfl
      · exact fun k hk j hj => ⟨k, hk, rfl, hj⟩)
  · simp [kids, awaited, mode]
  · simp [mark, mode, Mode.begun]

end CountHost
end Kernel
