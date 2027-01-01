module

public import Whitefoot.OwnProofs.Cover
public import Whitefoot.ViewsProof.Arguments
public import Whitefoot.ViewsProof.Positions

/-!
# A body stays within its row, from chapter 9's judgment

EFF-2 judges that each access a body exhibits lies under an entry of its
function's row. Where the two views agree, chapter 7's row has that entry cut
to what it states, and each location chapter 7 reads an access at has the
entry's place as a prefix. This gives `rowsCover`.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T K : Type}

/-! ## Prefixes of a path's steps -/

theorem takeWhile_prefix {α : Type} (p : α → Bool) : ∀ {s t : List α}, s <+: t → s.takeWhile p <+: t.takeWhile p
  | [], _, _ => List.nil_prefix
  | a :: s, [], h => by simp at h
  | a :: s, b :: t, h => by
    obtain ⟨rfl, rest⟩ := List.cons_prefix_cons.mp h
    rw [List.takeWhile_cons, List.takeWhile_cons]
    cases p a with
    | false => exact List.prefix_rfl
    | true => exact List.cons_prefix_cons.mpr ⟨rfl, takeWhile_prefix p rest⟩

theorem staticPrefix_prefix (values : List String) : ∀ steps : List RStep, staticPrefix values steps <+: steps
  | [] => List.nil_prefix
  | s :: rest => by
    unfold staticPrefix
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, staticPrefix_prefix values rest⟩
    · exact List.nil_prefix

theorem row_static (v : BodyView T) (n : Nat) (a : PathAccess) :
    staticSteps (v.rowSteps n a) = staticSteps a.path.steps := by
  unfold BodyView.rowSteps
  induction a.path.steps with
  | nil => rfl
  | cons s ss ih =>
    unfold staticSteps at ih ⊢
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons, ih]
    cases s <;> rfl

theorem row_anchor (v : BodyView T) (n : Nat) (a : PathAccess) :
    (anchorSteps (v.rowSteps n a)).length = (anchorSteps a.path.steps).length := by
  unfold BodyView.rowSteps
  induction a.path.steps with
  | nil => rfl
  | cons s ss ih =>
    unfold anchorSteps at ih ⊢
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons]
    cases s <;> first | rfl | exact congrArg Nat.succ ih

theorem row_length (v : BodyView T) (n : Nat) (a : PathAccess) :
    (v.rowSteps n a).length = a.path.steps.length := by
  unfold BodyView.rowSteps
  exact List.length_map _

theorem static_anchor : ∀ steps : List RStep, (staticSteps steps).length ≤ (anchorSteps steps).length
  | [] => Nat.le_refl _
  | s :: rest => by
    have ih := static_anchor rest
    unfold staticSteps anchorSteps at ih ⊢
    rw [List.takeWhile_cons, List.takeWhile_cons]
    cases s <;> simp [RStep.isStatic, RStep.isBelow] <;> exact ih

theorem static_take (steps : List RStep) : steps.take (staticSteps steps).length = staticSteps steps :=
  (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem static_append (callee : Boundary T K) (args : List CallArg) : ∀ s t : List RStep,
    staticSteps (s ++ t.map (substStep callee args)) = staticSteps (s ++ staticSteps t)
  | [], t => by
    rw [List.nil_append, List.nil_append]
    unfold staticSteps
    induction t with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons]
      cases a <;> simp only [substStep, RStep.isStatic, ↓reduceIte, List.takeWhile_cons, List.takeWhile_nil,
        Bool.false_eq_true] <;> rw [ih]
  | a :: s, t => by
    have ih := static_append callee args s t
    unfold staticSteps at ih ⊢
    rw [List.cons_append, List.cons_append, List.takeWhile_cons, List.takeWhile_cons, ih]

/-- The first `k` steps of a list and of a prefix that reaches them. -/
theorem take_prefix {α : Type} {s t : List α} (h : s <+: t) {k : Nat} (len : k ≤ s.length) : s.take k = t.take k := by
  obtain ⟨r, rfl⟩ := h
  rw [List.take_append_of_le_length len]

theorem take_static (steps : List RStep) {k : Nat} (len : k ≤ (staticSteps steps).length) :
    steps.take k = (staticSteps steps).take k :=
  (take_prefix (List.takeWhile_prefix _) len).symm

variable [DecidableEq T] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}

/-! ## An entry over a location -/

theorem entry_covers {pr : Query T → Bool} {x : String} {w : Bool} {e : RowEntry} {p : RPlace T}
    (param : e.path.param = x) (cat : w = true → e.cat = .writes) (root : p.root = .refParam x)
    (steps : (e.path.place (Ty := T)).steps <+: p.steps) : entryCovers tc pr x w p e = true := by
  unfold entryCovers
  dsimp only
  have eq : p.take (e.path.place (Ty := T)).steps.length = e.path.place := by
    have cut := List.prefix_iff_eq_take.mp steps
    unfold RPlace.take
    rw [← cut, root, ← param]
    rfl
  rw [eq, judge_self]
  simp only [param, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, steps.length_le⟩
  cases w with
  | false => rfl
  | true => rw [cat rfl]; rfl

/-- An entry over a write whose place has parts is one of the structural
row. -/
theorem structural_row {pr : Query T → Bool} {b : Body T} {l : Loc T} (h : underRow tc pr b.row true l = true)
    (parts : ∀ k ≤ l.known.steps.length, b.structural tc (l.known.take k) = true) :
    underRow tc pr (b.structuralRow tc).row true l = true := by
  have checked := h
  unfold underRow at checked
  obtain ⟨resolved, entry⟩ := Bool.and_eq_true_iff.mp checked
  cases hr : l.root with
  | refParam x =>
    obtain ⟨e, he, covers⟩ := underRow_write h hr
    refine underRow_of ((Bool.not_eq_true' _).mp resolved) hr (.inl ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, covers⟩)
    unfold entryCovers at covers
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at covers
    have eq := ov_judge_same covers.2
    rw [eq]
    exact parts _ covers.1.2
  | constant c =>
    rw [hr] at entry
    unfold underRow
    rw [resolved, hr]
    exact entry
  | binding y => unfold underRow; rw [resolved, hr]; rfl
  | state y => unfold underRow; rw [resolved, hr]; rfl

variable [TypeSys T] [ContractReads K] {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

omit [TypeSys T] [ContractReads K] in
theorem stepwise_at {o : OverlapAt T} {a : CodePath} (h : o.stepwise a = true) {l : Loc T}
    (hl : o.resolve a = some l) :
    l.root = a.root ∧ l.known.hasDeref = false ∧ ∀ k ≤ (anchorSteps a.steps).length,
      o.resolve { a with steps := a.steps.take k } = some (.path (l.known.take k)) := by
  refine ⟨stepwise_root h hl, ?_, ?_⟩
  · unfold OverlapAt.stepwise at h
    rw [hl] at h
    exact Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  · intro k hk
    unfold OverlapAt.stepwise at h
    rw [hl] at h
    exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k (List.mem_range.mpr (by omega)))

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- What a node contributes is exhibited, projected. -/
theorem contributes_exhibited {self : Boundary T K} {v : BodyView T} {n : Nat} (hn : n < v.nodes.length)
    {a a' : PathAccess} (ha : a ∈ nodeContributes prog v n) (hp : project self.valueParams (v.rowAccess n a) = some a') :
    a' ∈ exhibited prog self v := by
  unfold exhibited
  refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn, List.mem_filterMap.mpr ⟨a, ?_, hp⟩⟩
  unfold nodeContributes at ha
  exact ha

/-- The entry of chapter 7's row over an access chapter 9's node contributes:
its place is a prefix of the access's path that holds no position. -/
theorem entry_of (rows : rowsAgree bodies prog states vm = true) {fn j : Nat} {b : Body T} {node : Node T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) {f : Fn T K} {v : BodyView T} {n : Nat}
    {o : OverlapAt T} (at' : NodeAt tc pr prog states vm fn j f v n o)
    (hv : viewAt prog states vm fn j = some (f, v, n, o)) (eff2 : eff2Check prog f.boundary v = none) {a : PathAccess}
    (ha : a ∈ nodeContributes prog v n) {x : String} (root : a.path.root = .refParam x) :
    ∃ e ∈ b.row, e.path.param = x ∧ (a.write = true → e.cat = .writes) ∧ ∃ k ≤ (staticSteps a.path.steps).length,
      o.resolve { a.path with steps := a.path.steps.take k } = some (.path e.path.place) := by
  have mem := contributes_exhibited (self := f.boundary) (a' := { a with path :=
    { root := .refParam x, steps := staticPrefix f.boundary.valueParams (v.rowSteps n a) } }) at'.bound ha (by
      simp only [project, BodyView.rowAccess, root])
  have stated : f.boundary.row.any (·.states { a with path :=
      { root := .refParam x, steps := staticPrefix f.boundary.valueParams (v.rowSteps n a) } }) = true := by
    unfold eff2Check at eff2
    dsimp only at eff2
    split at eff2
    · cases eff2
    · rename_i none
      have := List.find?_eq_none.mp none _ mem
      simpa using this
  obtain ⟨e, he, states'⟩ := List.any_eq_true.mp stated
  unfold Entry.states at states'
  simp only [Bool.and_eq_true] at states'
  obtain ⟨⟨eroot, pre⟩, cat⟩ := states'
  have eroot : x = e.root := by simpa using eroot
  have pre : e.steps <+: v.rowSteps n a :=
    (List.isPrefixOf_iff_prefix.mp pre).trans (staticPrefix_prefix _ _)
  obtain ⟨hf, _, rfl, rfl⟩ := viewAt_some hv
  have here := (Bool.and_eq_true_iff.mp (functionsAll_at rows hb hf)).1
  have same := List.all_eq_true.mp here j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e he
  obtain ⟨e', he', entry⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp one).1
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨cats, param⟩, res⟩ := entry
  have cut : staticSteps e.steps <+: staticSteps a.path.steps := by
    rw [← row_static v (vm.node fn j) a]
    exact takeWhile_prefix _ pre
  have whole : staticSteps e.steps <+: a.path.steps := cut.trans (List.takeWhile_prefix _)
  refine ⟨e', he', param.trans eroot.symm, ?_, (staticSteps e.steps).length, cut.length_le, ?_⟩
  · intro write
    rw [write, Bool.not_true, Bool.or_false] at cat
    rw [cat] at cats
    exact beq_iff_eq.mp cats
  · have path : (⟨a.path.root, a.path.steps.take (staticSteps e.steps).length⟩ : CodePath) =
        ⟨.refParam e.root, staticSteps e.steps⟩ := by
      rw [← List.prefix_iff_eq_take.mp whole, root, eroot]
    exact (congrArg (states (vm.name fn) (vm.node fn j)).resolve path).trans res

omit [TypeSys T] in
/-- A location of chapter 7's is under an entry of the row, given the entry over the
access's path. -/
theorem under_of {pr : Query T → Bool} {b : Body T} {e : RowEntry} (he : e ∈ b.row) {x : String}
    (param : e.path.param = x) {w : Bool} (cat : w = true → e.cat = .writes) {l : Loc T}
    (root : l.root = .refParam x) (resolved : l.known.hasDeref = false) {k : Nat}
    (place : e.path.place (Ty := T) = l.known.take k) : underEntry tc pr b.row w l = true := by
  refine underEntry_of resolved root ⟨e, he, entry_covers param cat ?_ ?_⟩
  · cases l <;> exact root
  · rw [place]
    exact List.take_prefix _ _

omit [DecidableEq T] [TypeSys T] in
theorem lengthBeside_cap (r : SRoot) (s : List (StepR T)) :
    RPlace.lengthBeside (⟨r, s ++ [.measure Layout.cap]⟩ : RPlace T) = some ⟨r, s ++ [.measure Layout.len]⟩ := by
  simp [RPlace.lengthBeside]

omit [TypeSys T] in
/-- A word that a position of a location reads is under an entry of the row,
given one over the location: a row's entry ends before a position, so it is
over the storage the word is of. Where the location is a length, the word is
the `cap` beside it, and the entry can be over the length alone. -/
theorem position_under {pr : Query T → Bool} {b : Body T} {e : RowEntry} (he : e ∈ b.row) {x : String}
    (param : e.path.param = x) {l w : Loc T} {tc' : TypeCells T} (mem : l ∈ w.positionReads tc')
    (root : l.root = .refParam x) (resolved : l.known.hasDeref = false) {k : Nat}
    (place : e.path.place (Ty := T) = w.known.take k) : underEntry tc pr b.row false l = true ∨
      l.known.lengthBeside = some w.known ∧ underRow tc pr b.row false l = true := by
  have reads : false = true → e.cat = .writes := fun h => Bool.noConfusion h
  rcases positionReads_known mem with same | ⟨i, y, d, hy, hd, rfl⟩
  · exact .inl (under_of he param reads root resolved (place.trans (by rw [same])))
  · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hy
    by_cases le : k ≤ i
    · exact .inl (under_of he param reads root resolved (place.trans (take_word w.known le (Nat.le_of_lt lt) _)))
    · have at' : (e.path.steps.map (RowStep.toStepR (Ty := T)))[i]? = some y := by
        have steps : e.path.steps.map (RowStep.toStepR (Ty := T)) = w.known.steps.take k := congrArg RPlace.steps place
        rw [steps, List.getElem?_take_of_lt (by omega)]
        exact hy
      rw [List.getElem?_map] at at'
      obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp at'
      cases s with
      | field _ => simp [RowStep.toStepR, StepR.positionWords] at hd
      | payload _ _ => simp [RowStep.toStepR, StepR.positionWords] at hd
      | measure v =>
        have hd : d ∈ (if (i + 1 == w.known.steps.length) && v == Layout.len then [Layout.cap] else []) := hd
        split at hd
        · rename_i both
          obtain ⟨last, isLen⟩ := Bool.and_eq_true_iff.mp both
          have last := beq_iff_eq.mp last
          have isLen : v = Layout.len := beq_iff_eq.mp isLen
          have isCap := List.mem_singleton.mp hd
          have whole : w.known.steps.take i ++ [.measure Layout.len] = w.known.steps := by
            have cut := List.take_add_one (l := w.known.steps) (i := i)
            rw [hy, List.take_of_length_le (by omega), isLen] at cut
            exact cut.symm
          have beside : (Loc.path { w.known with steps := w.known.steps.take i ++ [.measure d] }).known.lengthBeside =
              some w.known := by
            rw [isCap]
            show RPlace.lengthBeside ⟨w.known.root, w.known.steps.take i ++ [.measure Layout.cap]⟩ = some w.known
            rw [lengthBeside_cap, whole]
          refine .inr ⟨beside, underRow_of resolved root
            (.inr ⟨rfl, w.known, beside, e, he, entry_covers param reads ?_ ?_⟩)⟩
          · exact root
          · rw [place]
            exact List.take_prefix _ _
        · cases hd

/-! ## The premise -/

omit [TypeSys T] in
/-- A guard only reads. -/
theorem guardAccesses_read {kw : ReadWidths} {c : Ctx T} {st : AState T} {e : Ev T} {a : SAccess T}
    (h : a ∈ e.guardAccesses kw c st) : a.kind = .read := by
  cases e with
  | atomicBegin x p g =>
    simp only [Ev.guardAccesses, List.mem_flatMap, List.mem_append] at h
    obtain ⟨q, _, h | h⟩ := h
    · exact resolveAccesses_read h
    · exact valueRead_read h
  | _ => simp [Ev.guardAccesses] at h

omit [TypeSys T] in
/-- A guard accesses no cell's word [SHARE-2]. -/
theorem guardAccesses_plain {kw : ReadWidths} {c : Ctx T} {st : AState T} {e : Ev T} {a : SAccess T}
    (h : a ∈ e.guardAccesses kw c st) : a.isWord = false := by
  cases e with
  | atomicBegin x p g =>
    simp only [Ev.guardAccesses, List.mem_flatMap, List.mem_append] at h
    obtain ⟨q, _, h | h⟩ := h
    · exact OffWord.resolve a h
    · exact OffWord.value a h
  | _ => simp [Ev.guardAccesses] at h

/-- What chapter 9's judgments give of the locations one event reaches. -/
theorem under_at (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    (constArgs : ConstArgsUnwritten prog) {fn j : Nat} {b : Body T} {node : Node T} {e : Ev T} {st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) (he : e ∈ node.evs)
    (acc : accessesAt prog states vm fn (ctxAt tc (pr fn) b j) st e = true)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st e = true)
    (kept : constantKeptAt (ctxAt tc (pr fn) b j) st e = true) :
    (∀ a ∈ evAccesses oneRead (ctxAt tc (pr fn) b j) st 0 e, accessUnderRow (ctxAt tc (pr fn) b j) b.row a = true) ∧
      (∀ sub ws, e.calledRow bodies = some (sub, ws) → ∀ i k p, (i, k, p) ∈ sub → ∀ l ∈ resolve st p,
        underEntry tc (pr fn j) b.row (k == .writes) l = true) ∧
      (∀ p g as ws, e = .update p g as ws → ∀ l ∈ resolve st p, underRow tc (pr fn j) b.row true l = true) ∧
      ∀ a ∈ e.guardAccesses oneRead (ctxAt tc (pr fn) b j) st,
        accessUnderRow (ctxAt tc (pr fn) b j) b.row a = true := by
  have cl := clauses va.program
  unfold accessesAt at acc
  cases hv : viewAt prog states vm fn (ctxAt tc (pr fn) b j).node with
  | none => rw [hv] at acc; cases acc
  | some r =>
    obtain ⟨f, v, n, o⟩ := r
    rw [hv] at acc
    dsimp only at acc
    have hv : viewAt prog states vm fn j = some (f, v, n, o) := hv
    have at' := node_at va hb hn hv
    have eff2 := (accepted_function accepts at'.listed at'.body).2.2
    obtain ⟨acc, target⟩ := Bool.and_eq_true_iff.mp acc
    obtain ⟨reached, stepwise⟩ := Bool.and_eq_true_iff.mp acc
    obtain ⟨reached, _⟩ := Bool.and_eq_true_iff.mp reached
    have stepwise : ∀ a ∈ nodeContributes prog v n, ∀ x, a.path.root = .refParam x → o.stepwise a.path = true := by
      intro a ha x hx
      have := List.all_eq_true.mp stepwise a ha
      rw [hx] at this
      exact this
    unfold constantKeptAt at kept
    obtain ⟨keptAccess, keptTarget⟩ := Bool.and_eq_true_iff.mp kept
    -- an access of the node at a path that resolves to the location itself
    have direct : ∀ a ∈ nodeContributes prog v n, ∀ (w : Bool), (w = true → a.write = true) → ∀ l x,
        a.path.root = .refParam x → o.resolve a.path = some l → underEntry tc (pr fn j) b.row w l = true := by
      intro a ha w write l x root res
      obtain ⟨e', he', param, cat, k, len, place⟩ := entry_of cl.rows hb hn at' hv eff2 ha root
      obtain ⟨lroot, resolved, known⟩ := stepwise_at (stepwise a ha x root) res
      have same := (known k (Nat.le_trans len (static_anchor _))).symm.trans place
      have same : l.known.take k = e'.path.place := by
        have := Option.some.inj same
        exact Loc.path.inj this
      exact under_of he' param (fun h => cat (write h)) (lroot.trans root) resolved same.symm
    have accessed : ∀ a ∈ evAccesses oneRead (ctxAt tc (pr fn) b j) st 0 e ++
        e.guardAccesses oneRead (ctxAt tc (pr fn) b j) st,
        (a.kind == .read || a.locs.all Loc.notConstant) = true →
        accessUnderRow (ctxAt tc (pr fn) b j) b.row a = true := by
      intro a ha constant
      refine List.all_eq_true.mpr fun l hl => ?_
      show (underEntry tc (pr fn j) b.row (a.kind != .read) l || (a.ofTotal (ctxAt tc (pr fn) b j) &&
        underRow tc (pr fn j) b.row (a.kind != .read) l)) = true
      have one := List.all_eq_true.mp (List.all_eq_true.mp reached a ha) l hl
      unfold OverlapAt.sameAccess at one
      obtain ⟨resolved, one⟩ := Bool.and_eq_true_iff.mp one
      cases root : l.root with
      | constant c =>
        refine Bool.or_eq_true_iff.mpr (.inl ?_)
        unfold underEntry
        rw [resolved, root, Bool.true_and]
        cases isRead : a.kind == .read with
        | true => simp [bne, isRead]
        | false =>
          rw [isRead, Bool.false_or] at constant
          have := List.all_eq_true.mp constant l hl
          unfold Loc.notConstant at this
          rw [root] at this
          cases this
      | refParam x =>
        rw [root] at one
        dsimp only at one
        obtain ⟨u, hu, one⟩ := List.any_eq_true.mp one
        obtain ⟨one, beside⟩ := Bool.and_eq_true_iff.mp one
        obtain ⟨one, how⟩ := Bool.and_eq_true_iff.mp one
        obtain ⟨write, uroot⟩ := Bool.and_eq_true_iff.mp one
        have uroot : u.path.root = .refParam x := beq_iff_eq.mp uroot
        have how := List.contains_iff_mem.mp how
        unfold OverlapAt.reached at how
        cases hw : o.resolve u.path with
        | none => simp [hw] at how
        | some w =>
          rw [hw] at how
          rcases List.mem_cons.mp how with same | word
          · rw [← same] at hw
            refine Bool.or_eq_true_iff.mpr (.inl (direct u hu _ ?_ l x uroot hw))
            intro isWrite
            rw [isWrite] at write
            exact write
          · cases isRead : (a.kind != .read) with
            | true => simp [isRead] at word
            | false =>
              have word : l ∈ w.positionReads o.tc := by simpa [isRead] using word
              obtain ⟨e', he', param, _, k, len, place⟩ := entry_of cl.rows hb hn at' hv eff2 hu uroot
              obtain ⟨_, _, known⟩ := stepwise_at (stepwise u hu x uroot) hw
              have same := (known k (Nat.le_trans len (static_anchor _))).symm.trans place
              have same : w.known.take k = e'.path.place := Loc.path.inj (Option.some.inj same)
              have resolved : l.known.hasDeref = false := (Bool.not_eq_true' _).mp resolved
              rcases position_under he' param word root resolved same.symm with own | ⟨len, under⟩
              · exact Bool.or_eq_true_iff.mpr (.inl own)
              · rcases Bool.or_eq_true_iff.mp beside with total | other
                · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨total, under⟩))
                · simp [hw, len] at other
      | binding y =>
        refine Bool.or_eq_true_iff.mpr (.inl ?_)
        unfold underEntry; rw [resolved, root]; rfl
      | state y =>
        refine Bool.or_eq_true_iff.mpr (.inl ?_)
        unfold underEntry; rw [resolved, root]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun a ha => accessed a (List.mem_append_left _ ha) (List.all_eq_true.mp keptAccess a ha)
    · intro sub ws hr i k p mem l hl
      obtain ⟨g, args, off, hm⟩ : ∃ g args off, e.madeCall (ctxAt tc (pr fn) b j) = some (g, args, off) := by
        cases e with
        | call f as w d t => exact ⟨_, _, _, rfl⟩
        | update p f as w => exact ⟨_, _, _, rfl⟩
        | _ => cases hr
      obtain ⟨f', v', n', o', site, callee, ca, _⟩ := call_at arg hm
      have eqv := ca.view.symm.trans hv
      simp only [Option.some.injEq, Prod.mk.injEq] at eqv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eqv
      obtain ⟨y, hy, _, write, res⟩ := effect_of (ca.effects sub ws hr) mem hl
      obtain ⟨e₀, he₀, i', hi', paths, hp, q, hq, eqy⟩ := mem_substRow.mp hy
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he₀
      -- the effect with its positions, which the node contributes
      let zpath : CodePath := { q with steps := q.steps ++ e₁.steps.map (substStep callee site.args) }
      let z : CallEffect := ⟨i', ⟨e₁.cat == .writes, zpath⟩, some e₁.steps⟩
      have hz : z ∈ callee.substRow site.args := mem_substRow.mpr ⟨e₁, he₁, i', hi', paths, hp, q, hq, rfl⟩
      have covered := ca.covered
      unfold rowAtSite at covered
      obtain ⟨formal, lookup, u, hu, cov⟩ : ∃ formal, boundaryOf prog site.callee = some formal ∧
          ∃ u ∈ formal.substRow site.args, StateProof.SuppliedComparison.covers z u = true := by
        cases lookup : boundaryOf prog site.callee with
        | none => rw [lookup] at covered; cases covered
        | some formal =>
          rw [lookup] at covered
          exact ⟨formal, rfl, List.any_eq_true.mp (List.all_eq_true.mp covered z hz)⟩
      simp only [StateProof.SuppliedComparison.covers, Bool.and_eq_true, beq_iff_eq] at cov
      obtain ⟨⟨⟨ordinal, writes⟩, roots⟩, steps⟩ := cov
      have stronger : z.access.write = true → u.access.write = true := by
        intro w
        simpa [w] using writes
      have pre := List.isPrefixOf_iff_prefix.mp steps
      have contributed : u.access ∈ nodeContributes prog v' n' := by
        unfold nodeContributes
        refine List.mem_append_right _ ?_
        have hs := ca.makes
        cases hx : v'.node n' with
        | call s dests =>
          rw [hx] at hs
          cases hs
          dsimp only
          rw [lookup]
          exact List.mem_map.mpr ⟨u, row_accesses hu, rfl⟩
        | tail s facts =>
          rw [hx] at hs
          cases hs
          dsimp only
          rw [lookup]
          exact List.mem_map.mpr ⟨u, row_accesses hu, rfl⟩
        | _ => rw [hx] at hs; cases hs
      have ypath : y.access.path = { q with steps := q.steps ++ staticSteps e₁.steps } := by
        rw [eqy]
        dsimp only
        rw [substStep_static]
      have ywrite : y.access.write = (e₁.cat == .writes) := by rw [eqy]
      have step := (ca.paths _ (row_path hy)).1
      obtain ⟨lroot, resolved, known⟩ := stepwise_at step res
      have qroot : y.access.path.root = q.root := by rw [ypath]
      cases root : q.root with
      | constant c =>
        -- CONST-2: the callee's row writes no parameter given a constant
        have write' : (k == RowCat.writes) = false := by
          rw [← write, ywrite]
          cases writes : e₁.cat == Cat.writes with
          | false => rfl
          | true =>
            exfalso
            have ok : constArgsOk prog site = true := by
              have one := List.all_eq_true.mp constArgs f' at'.listed
              rw [at'.body] at one
              have hs := ca.makes
              unfold BodyView.node at hs
              have bound := at'.bound
              have two := List.all_eq_true.mp one (v'.nodes[n']'bound) (List.getElem_mem bound)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some] at hs
              cases hx : v'.nodes[n']'bound with
              | call s dests => rw [hx] at two hs; cases hs; exact two
              | tail s facts => rw [hx] at two hs; cases hs; exact two
              | _ => rw [hx] at hs; cases hs
            unfold constArgsOk at ok
            rw [lookup] at ok
            have written : u.access.write = true := stronger writes
            obtain ⟨e₂, he₂, k₂, hi₂, _, _, _, _, eq₂⟩ := mem_substRow.mp hu
            rw [eq₂] at written ordinal
            change i' = k₂ at ordinal
            subst k₂
            have param := List.findIdx?_eq_some_iff_getElem.mp hi₂
            obtain ⟨len, named, _⟩ := param
            have three := List.all_eq_true.mp ok i' (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).1)
            try dsimp only at three
            rw [hp, List.getElem?_eq_getElem (show i' < formal.params.length from len)] at three
            dsimp only at three
            have yes : (paths.any fun x => match x.root with
                | .constant _ => true
                | _ => false) = true := List.any_eq_true.mpr ⟨q, hq, by rw [root]⟩
            have also : (formal.row.any fun e => e.root == (formal.params[i']'len).name && e.cat == .writes) = true := by
              refine List.any_eq_true.mpr ⟨e₂, he₂, Bool.and_eq_true_iff.mpr ⟨?_, written⟩⟩
              have : (formal.params[i']'len).name = e₂.root := beq_iff_eq.mp named
              rw [this]
              exact beq_self_eq_true _
            rcases Bool.or_eq_true_iff.mp three with none' | none'
            · exact Bool.noConfusion (yes.symm.trans ((Bool.not_eq_true' _).mp none'))
            · exact Bool.noConfusion (also.symm.trans ((Bool.not_eq_true' _).mp none'))
        unfold underEntry
        rw [resolved, lroot.trans (qroot.trans root), write']
        rfl
      | refParam x =>
        have zroot : z.access.path.root = .refParam x := root
        obtain ⟨e', he', param, cat, m, len, place⟩ := entry_of cl.rows hb hn at' hv eff2 contributed (roots.symm.trans zroot)
        have cut : staticSteps z.access.path.steps = staticSteps y.access.path.steps := by
          rw [ypath]
          exact static_append callee site.args q.steps e₁.steps
        have lenU := len
        have len : m ≤ (staticSteps z.access.path.steps).length :=
          Nat.le_trans len (takeWhile_prefix RStep.isStatic pre).length_le
        rw [cut] at len
        have take : z.access.path.steps.take m = y.access.path.steps.take m := by
          rw [take_static _ len, take_static _ (by rw [cut]; exact len), cut]
        have path : ({ z.access.path with steps := z.access.path.steps.take m } : CodePath) =
            { y.access.path with steps := y.access.path.steps.take m } := by
          rw [take, ypath]
        have first : ({ u.access.path with steps := u.access.path.steps.take m } : CodePath) =
            { z.access.path with steps := z.access.path.steps.take m } := by
          have static : staticSteps u.access.path.steps <+: u.access.path.steps := List.takeWhile_prefix _
          have bound := Nat.le_trans lenU static.length_le
          change CodePath.mk u.access.path.root (u.access.path.steps.take m) =
            CodePath.mk z.access.path.root (z.access.path.steps.take m)
          rw [take_prefix pre bound, roots]
        rw [first, path] at place
        have same := Loc.path.inj (Option.some.inj
          ((known m (Nat.le_trans len (static_anchor _))).symm.trans place))
        refine under_of he' param ?_ (lroot.trans (qroot.trans root)) resolved same.symm
        intro isWrite
        exact cat (stronger (by rw [← isWrite, ← write, ywrite]))
      | binding y' => unfold underEntry; rw [resolved, lroot.trans (qroot.trans root)]; rfl
      | state y' => unfold underEntry; rw [resolved, lroot.trans (qroot.trans root)]; rfl
    · rintro p g as ws rfl l hl
      dsimp only at target keptTarget
      have one := List.all_eq_true.mp target l hl
      obtain ⟨resolved, named⟩ := Bool.and_eq_true_iff.mp one
      obtain ⟨f', v', n', o', site, callee, ca, _⟩ := call_at arg (g := g) (off := 1) rfl
      have eqv := ca.view.symm.trans hv
      simp only [Option.some.injEq, Prod.mk.injEq] at eqv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eqv
      rw [ca.makes, Option.bind_some] at named
      cases hx : site.args[0]? with
      | none => rw [hx] at named; cases named
      | some x =>
        rw [hx] at named
        cases x with
        | ref paths => cases named
        | byValue mv place offsets val =>
          dsimp only at named
          obtain ⟨a, ha, res⟩ := List.any_eq_true.mp named
          have res : o'.resolve a = some l := beq_iff_eq.mp res
          obtain ⟨ha, written⟩ := List.mem_filter.mp ha
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp written)
          obtain ⟨hu, write⟩ := List.mem_filter.mp hu
          have mem : u ∈ nodeContributes prog v' n' := List.mem_append_left _ hu
          have lroot := stepwise_root (ca.paths _ (value_path hx ha)).1 res
          have constant := List.all_eq_true.mp keptTarget l hl
          unfold Loc.notConstant at constant
          cases root : l.root with
          | constant c => rw [root] at constant; cases constant
          | refParam x => exact underRow_of_entry (direct u mem true (fun _ => write) l x (lroot.symm.trans root) res)
          | binding y => unfold underRow; rw [resolved, root]; rfl
          | state y => unfold underRow; rw [resolved, root]; rfl
    · intro a ha
      exact accessed a (List.mem_append_right _ ha) (by simp [guardAccesses_read ha])

/-- EFF-2's judgment of chapter 9's view, with CONST-2's of a call's constants
and what typing gives of a write, gives chapter 7's premise that a body stays
within its row. -/
theorem rowsCover_of_views (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    (constArgs : ConstArgsUnwritten prog) (typed : callsTyped tc bodies = true)
    (parts : writtenStructural tc pr bodies = true) (constants : constantsUnwritten tc pr bodies = true) :
    rowsCover tc pr bodies = true := by
  have cl := clauses va.program
  have all := evsAll_and (evsAll_and cl.accesses cl.arguments) (evsAll_and parts constants)
  unfold rowsCover structuralWritesCovered
  refine Bool.and_eq_true_iff.mpr ⟨evsAll_mono all ?_, evsAll_mono all ?_⟩
  · intro fn b j node st e hb hn he both
    obtain ⟨views, typing⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨acc, arg⟩ := Bool.and_eq_true_iff.mp views
    obtain ⟨typedWrites, kept⟩ := Bool.and_eq_true_iff.mp typing
    obtain ⟨parts, recorded⟩ := Bool.and_eq_true_iff.mp typedWrites
    obtain ⟨access, called, target, _⟩ := under_at va accepts constArgs hb hn he acc arg kept
    -- one written place, whose locations are each under the row
    have one : ∀ p ls, (p, ls) ∈ writtenPlaces bodies (ctxAt tc (pr fn) b j) st e →
        (∀ l ∈ ls, underRow tc (pr fn j) b.row true l = true) →
        (!b.structural tc p || ls.all (underRow tc (pr fn j) (b.structuralRow tc).row true)) = true := by
      intro p ls mem under
      have here := List.all_eq_true.mp parts (p, ls) mem
      try dsimp only at here
      cases s : b.structural tc p with
      | false => rfl
      | true =>
        rw [s] at here
        rw [Bool.not_true, Bool.false_or] at here ⊢
        refine List.all_eq_true.mpr fun l hl => structural_row (under l hl) fun k hk => ?_
        exact List.all_eq_true.mp (List.all_eq_true.mp here l hl) k (List.mem_range.mpr (by omega))
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine List.all_eq_true.mpr fun a ha => ?_
      cases isRead : a.kind == .read with
      | true => rfl
      | false =>
        rw [Bool.false_or]
        cases hp : a.place with
        | none => rfl
        | some p =>
          refine one p a.locs (List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨a, ha, ?_⟩)))
            fun l hl => ?_
          · simp only [isRead, Bool.false_eq_true, ↓reduceIte, hp, Option.map_some]
          · have := accessUnderRow_loc (access a ha) hl
            rw [show (a.kind != .read) = true by simp [bne, isRead]] at this
            exact this
    · cases hr : e.calledRow bodies with
      | none => rfl
      | some r =>
        obtain ⟨sub, ws⟩ := r
        refine List.all_eq_true.mpr fun s hs => ?_
        obtain ⟨i, k, p⟩ := s
        dsimp only
        cases isWrite : k == RowCat.writes with
        | false => simp [bne, isWrite]
        | true =>
          simp only [hr] at recorded
          have outer := List.all_eq_true.mp recorded (i, k, p) hs
          simp only [bne, isWrite, Bool.not_true, Bool.false_or] at outer
          refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
            ⟨one p _ ?_ (fun l hl => ?_), outer⟩))
          · refine List.mem_append_left _ (List.mem_append_right _ ?_)
            rw [hr]
            exact List.mem_filterMap.mpr ⟨(i, k, p), hs, by simp only [isWrite, ↓reduceIte]⟩
          · have := called sub ws hr i k p hs l hl
            rw [isWrite] at this
            exact underRow_of_entry this
    · cases e with
      | update p g as ws =>
        exact one p _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) fun l hl => target p g as ws rfl l hl
      | pop p x =>
        refine one p _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) fun l hl => ?_
        have ty := (callsTyped_at typed hb (List.mem_of_getElem? hn) he).1
        unfold evTyped at ty
        dsimp only at ty
        cases ht : b.placeTy tc p with
        | none => rw [ht] at ty; cases ty
        | some t =>
          have mem : (⟨.consume, (resolve st p).map (·.extend [.part t .last]), false,
              some (p.extend [.part t .last]), none⟩ : SAccess T) ∈ evAccesses oneRead (ctxAt tc (pr fn) b j) st 0 (.pop p x) := by
            unfold evAccesses
            dsimp only
            have ht' : (ctxAt tc (pr fn) b j).body.placeTy (ctxAt tc (pr fn) b j).tc p = some t := ht
            rw [ht']
            refine List.mem_append_right _ ?_
            simp
          have := accessUnderRow_loc (access _ mem) (l := l.extend [.part t .last]) (List.mem_map.mpr ⟨l, hl, rfl⟩)
          exact underRow_part this
      | _ => rfl
  · intro fn b j node st e hb hn he both
    obtain ⟨views, typing⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨acc, arg⟩ := Bool.and_eq_true_iff.mp views
    obtain ⟨_, kept⟩ := Bool.and_eq_true_iff.mp typing
    obtain ⟨access, called, target, guarded⟩ := under_at va accepts constArgs hb hn he acc arg kept
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr access
    · cases hr : e.calledRow bodies with
      | none => rfl
      | some r =>
        obtain ⟨sub, ws⟩ := r
        exact List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun l hl =>
          called sub ws hr s.1 s.2.1 s.2.2 hs l hl
    · cases e with
      | update p g as ws => exact List.all_eq_true.mpr fun l hl => target p g as ws rfl l hl
      | atomicBegin x h g =>
        exact List.all_eq_true.mpr guarded
      | _ => rfl

end ViewsProof
end Kernel
