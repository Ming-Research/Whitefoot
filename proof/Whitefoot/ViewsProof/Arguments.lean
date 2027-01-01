module

public import Whitefoot.ViewsProof.Pairs

/-!
# A call's arguments, from chapter 9's judgments

Where the two views agree, FN-10's judgment of a marked transfer gives
`tailArgsFromParams`, and EFF-5's of a call with the callee's row cut to what
chapter 7 states (`cutCallOk`) gives `refArgsApart`.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {tc : TypeCells T}
  {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

/-- The clauses of `viewsAgree`. -/
structure Clauses (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) : Prop where
  functions : functionsAgree bodies prog vm = true
  signatures : signaturesAgree bodies prog vm = true
  numbered : bodiesAgree bodies prog states vm = true
  rows : rowsAgree bodies prog states vm = true
  nodes : nodesAgree bodies prog vm = true
  accesses : accessesAgree tc pr bodies prog states vm = true
  arguments : argumentsAgree tc pr bodies prog states vm = true
  writes : writesFromRows bodies = true
  formations : formationsAgree tc pr bodies prog states vm = true
  routes : writtenRoutesAgree prog states = true

omit [TypeSys T] [ContractReads K] in
theorem clauses (h : viewsAgree tc pr bodies prog states vm = true) : Clauses tc pr bodies prog states vm := by
  unfold viewsAgree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, routes⟩ := h
  exact ⟨a, b, c, d, e, f, g, i, j, routes⟩

omit [TypeSys T] [ContractReads K] in
theorem entry_path (agree : bodiesAgree bodies prog states vm = true) {k : Nat}
    {b : Body T} {f : Fn T K} {v : BodyView T}
    (hb : bodies[k]? = some b) (hf : prog.fn? (vm.name k) = some f) (hv : f.body = some v) :
    v.numbered = true ∧ EntryPath v v.entry (vm.node k 0) := by
  have num := functionsAll_at agree hb hf
  try dsimp only at num
  rw [hv] at num
  obtain ⟨numbered, path⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp num).1
  exact ⟨numbered, entryPath (eq_of_beq path)⟩

/-- What chapter 9's view of an event's node is part of. -/
structure NodeAt (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn j : Nat) (f : Fn T K) (v : BodyView T) (n : Nat)
    (o : OverlapAt T) : Prop where
  listed : f ∈ prog
  named : f.name = vm.name fn
  body : f.body = some v
  bound : n < v.nodes.length
  number : n = vm.node fn j
  answers : o = states f.name n
  cells : o.tc = tc
  proves : pr fn j = (o.withRow f.boundary).pr

theorem node_at (va : ViewsAgree tc pr bodies prog states vm) {fn j : Nat} {b : Body T} {node : Node T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) {f : Fn T K} {v : BodyView T} {n : Nat}
    {o : OverlapAt T} (h : viewAt prog states vm fn j = some (f, v, n, o)) :
    NodeAt tc pr prog states vm fn j f v n o := by
  obtain ⟨hf, hv, rfl, rfl⟩ := viewAt_some h
  obtain ⟨mem, name⟩ := fn_name hf
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have num := functionsAll_at (clauses va.program).numbered hb hf
  try dsimp only at num
  rw [hv] at num
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp num).2 j (List.mem_range.mpr hj)
  refine ⟨mem, name, hv, of_decide_eq_true (Bool.and_eq_true_iff.mp here).1, rfl, by rw [name], va.cells fn j, ?_⟩
  funext q
  exact va.answers fn f (List.getElem?_eq_some_iff.mp hb).1 hf j q

/-- What `argumentsAt` says of an event that makes a call. -/
structure CallAt (tc : TypeCells T) (bodies : OwnProgram T) (prog : Prog T K) (states : String → Nat → OverlapAt T)
    (vm : ViewMap) (fn j : Nat) (st : AState T) (e : Ev T) (args : List (Arg T)) (off : Nat) (f : Fn T K)
    (v : BodyView T) (n : Nat) (o : OverlapAt T) (site : CallSite) (callee : Boundary T K) : Prop where
  view : viewAt prog states vm fn j = some (f, v, n, o)
  makes : (v.node n).callSite? = some site
  calls : boundaryOf prog site.callee = some callee
  count : args.length = site.args.length
  same : ∀ (i : Nat) (a : Arg T), args[i]? = some a → ∃ x, site.args[i]? = some x ∧ o.sameArg st a x = true
  selectors : o.sameSelectors st args site = true
  paths : ∀ a ∈ callPaths callee site, o.stepwise a = true ∧ (o.resolve a).any (Loc.plain tc) = true
  effects : ∀ sub ws, e.calledRow bodies = some (sub, ws) →
    o.sameEffects st off (callee.cut.substRow site.args) sub = true

omit [TypeSys T] [ContractReads K] in
theorem call_at {fn : Nat} {c : Ctx T} {st : AState T} {e : Ev T}
    (h : argumentsAt tc bodies prog states vm fn c st e = true) {g off : Nat} {args : List (Arg T)}
    (hm : e.madeCall c = some (g, args, off)) :
    ∃ f v n o site callee, CallAt tc bodies prog states vm fn c.node st e args off f v n o site callee ∧
      ∀ (i : Nat) a x, args[i]? = some a → site.args[i]? = some x → o.sameOffsets c.body st a x = true := by
  unfold argumentsAt at h
  rw [hm] at h
  dsimp only at h
  cases hv : viewAt prog states vm fn c.node with
  | none => rw [hv] at h; cases h
  | some r =>
    obtain ⟨f, v, n, o⟩ := r
    rw [hv] at h
    dsimp only at h
    cases hs : (v.node n).callSite? with
    | none => rw [hs] at h; cases h
    | some site =>
      rw [hs] at h
      dsimp only at h
      cases hc : boundaryOf prog site.callee with
      | none => rw [hc] at h; cases h
      | some callee =>
        rw [hc] at h
        dsimp only at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨len, same⟩, sel⟩, paths⟩, eff⟩ := h
        refine ⟨f, v, n, o, site, callee, ⟨hv, hs, hc, beq_iff_eq.mp len, ?_, sel, ?_, ?_⟩, ?_⟩
        · intro i a ha
          obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp ha
          have here := List.all_eq_true.mp same i (List.mem_range.mpr hi)
          try dsimp only at here
          rw [ha] at here
          cases hx : site.args[i]? with
          | none => rw [hx] at here; cases here
          | some x =>
            rw [hx] at here
            exact ⟨x, rfl, (Bool.and_eq_true_iff.mp here).1⟩
        · intro a ha
          exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp paths a ha)
        · intro sub ws hr
          rw [hr] at eff
          exact eff
        · intro i a x ha hx
          have here := List.all_eq_true.mp same i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp ha).1)
          try dsimp only at here
          rw [ha, hx] at here
          exact (Bool.and_eq_true_iff.mp here).2

/-- The limit at one call. -/
theorem coarse_at (h : coarseCallsOk prog states = true) {f : Fn T K} (hf : f ∈ prog) {v : BodyView T}
    (hv : f.body = some v) {n : Nat} (hn : n < v.nodes.length) {site : CallSite}
    (hs : (v.node n).callSite? = some site) {callee : Boundary T K} (hc : boundaryOf prog site.callee = some callee) :
    cutCallOk callee ((states f.name n).withRow f.boundary) (v.written n) site = true ∧
      wholeCallOk callee ((states f.name n).withRow f.boundary) site = true ∧
      handlesKept callee ((states f.name n).withRow f.boundary) site = true := by
  unfold coarseCallsOk callsAll at h
  have one := List.all_eq_true.mp h f hf
  try dsimp only at one
  rw [hv] at one
  have two := List.all_eq_true.mp one n (List.mem_range.mpr hn)
  try dsimp only at two
  rw [hs] at two
  dsimp only at two
  rw [hc] at two
  obtain ⟨cut, rest⟩ := Bool.and_eq_true_iff.mp two
  exact ⟨cut, Bool.and_eq_true_iff.mp rest⟩

/-! ## What each argument names -/

omit [TypeSys T] [ContractReads K] in
/-- The paths of a reference argument that gives a reference argument of
chapter 7's, and its locations. -/
theorem ref_arg {o : OverlapAt T} {st : AState T} {p : RPlace T} {x : CallArg} (h : o.sameArg st (.ref p) x = true) :
    ∃ paths, x = .ref paths ∧ (∀ l ∈ resolve st p, ∃ a ∈ paths, o.resolve a = some l) ∧
      ∀ a ∈ paths, ∃ l ∈ resolve st p, o.resolve a = some l := by
  cases x with
  | byValue mv place offsets val => cases h
  | ref paths =>
    unfold OverlapAt.sameArg at h
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨paths, rfl, fun l hl => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp one l hl)
      exact ⟨a, ha, beq_iff_eq.mp eq⟩
    · obtain ⟨l, hl, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp two a ha)
      exact ⟨l, hl, beq_iff_eq.mp eq⟩

omit [TypeSys T] [ContractReads K] in
/-- A moved argument consumes, in chapter 9's view, the place each of its
locations is. -/
theorem moved_arg {o : OverlapAt T} {st : AState T} {p : RPlace T} {sp : Spell} {x : CallArg}
    (h : o.sameArg st (.own (.use p sp)) x = true) (moved : (sp == .move) = true) :
    ∃ place offsets val, x = .byValue true place offsets val ∧
      ∀ l ∈ resolve st p, ∃ a ∈ place.toList, o.resolve a = some l := by
  cases x with
  | ref paths => cases h
  | byValue mv place offsets val =>
    unfold OverlapAt.sameArg at h
    obtain ⟨h, _⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨mode, all⟩ := Bool.and_eq_true_iff.mp h
    have eq : mv = true := (beq_iff_eq.mp mode).trans moved
    subst eq
    refine ⟨place, offsets, val, rfl, fun l hl => ?_⟩
    obtain ⟨a, ha, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp all l hl)
    refine ⟨a, ?_, beq_iff_eq.mp eq⟩
    simpa using ha

omit [TypeSys T] [ContractReads K] in
/-- Each key set a reference argument depends on is one of the call's. -/
theorem selector_of {o : OverlapAt T} {st : AState T} {args : List (Arg T)} {site : CallSite}
    (h : o.sameSelectors st args site = true) {i : Nat} {q : RPlace T} (hq : args[i]? = some (.ref q))
    {d : SelectionDep T} (hd : d ∈ dependenciesOf st q) :
    ∃ s ∈ site.selectors, s.1 = i ∧ o.resolve s.2 = some d.selector := by
  unfold OverlapAt.sameSelectors at h
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1)
  try dsimp only at one
  rw [hq] at one
  obtain ⟨s, hs, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp one d hd)
  obtain ⟨index, same⟩ := Bool.and_eq_true_iff.mp eq
  exact ⟨s, hs, beq_iff_eq.mp index, beq_iff_eq.mp same⟩

omit [TypeSys T] [ContractReads K] in
/-- Each entry of the substituted row is an effect of the cut callee. -/
theorem effect_of {o : OverlapAt T} {st : AState T} {off : Nat} {effects : List CallEffect}
    {sub : List (Nat × RowCat × RPlace T)} (h : o.sameEffects st off effects sub = true) {i : Nat} {k : RowCat}
    {p : RPlace T} (hs : (i, k, p) ∈ sub) {l : Loc T} (hl : l ∈ resolve st p) :
    ∃ x ∈ effects, x.arg = i + off ∧ x.access.write = (k == .writes) ∧ o.resolve x.access.path = some l := by
  unfold OverlapAt.sameEffects at h
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 (i, k, p) hs
  try dsimp only at one
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp one l hl)
  obtain ⟨eq, same⟩ := Bool.and_eq_true_iff.mp eq
  obtain ⟨arg, write⟩ := Bool.and_eq_true_iff.mp eq
  exact ⟨x, hx, beq_iff_eq.mp arg, beq_iff_eq.mp write, beq_iff_eq.mp same⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem row_path {callee : Boundary T K} {site : CallSite} {x : CallEffect} (h : x ∈ callee.cut.substRow site.args) :
    x.access.path ∈ callPaths callee site :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, h, rfl⟩))

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem selector_path {callee : Boundary T K} {site : CallSite} {s : Nat × CodePath} (h : s ∈ site.selectors) :
    s.2 ∈ callPaths callee site :=
  List.mem_append_right _ (List.mem_map.mpr ⟨s, h, rfl⟩)

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem value_path {callee : Boundary T K} {site : CallSite} {i : Nat} {mv : Bool} {place : Option CodePath}
    {offsets : List CodePath} {val : String} (h : site.args[i]? = some (.byValue mv place offsets val)) {a : CodePath}
    (ha : a ∈ place.toList ++ offsets) : a ∈ callPaths callee site :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? h, ha⟩))

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem ref_path {callee : Boundary T K} {site : CallSite} {i : Nat} {paths : List CodePath}
    (h : site.args[i]? = some (.ref paths)) {a : CodePath} (ha : a ∈ paths) : a ∈ callPaths callee site :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? h, ha⟩))

omit [DecidableEq T] [TypeSys T] in
/-- The reference arguments of a call and the ones its event lists. -/
theorem listed_ref {c : Ctx T} {e : Ev T} {g off : Nat} {args : List (Arg T)}
    (hm : e.madeCall c = some (g, args, off)) {q : RPlace T} (hq : q ∈ e.refArgs) : ∃ i : Nat, args[i]? = some (.ref q) := by
  have pick : ∀ {l : List (Arg T)}, q ∈ l.filterMap (fun (a : Arg T) => match a with | .ref p => some p | .own _ => none) → Arg.ref q ∈ l := by
    intro l h
    obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp h
    cases a with
    | own _ => cases eq
    | ref p => cases eq; exact ha
  unfold Ev.refArgs at hq
  unfold Ev.madeCall at hm
  cases e <;> first
    | cases hq
    | (cases hm; exact List.mem_iff_getElem?.mp (pick hq))
    | (cases hm; exact List.mem_iff_getElem?.mp (List.mem_cons_of_mem _ (pick hq)))

omit [DecidableEq T] [TypeSys T] in
/-- The consumed places of a call and the arguments that consume them. -/
theorem consumed_arg {c : Ctx T} {e : Ev T} {g off : Nat} {args : List (Arg T)}
    (hm : e.madeCall c = some (g, args, off)) {p : RPlace T} (hp : (true, p) ∈ e.argPlaces c) :
    ∃ (i : Nat) (sp : Spell), args[i]? = some (.own (.use p sp)) ∧ (sp == .move) = true := by
  have pick : ∀ {l : List (Arg T)}, (true, p) ∈ l.filterMap (fun (a : Arg T) => match a with
      | .own (.use q sp) => some (sp == Spell.move, q)
      | .ref q => some (false, q)
      | .own (.lit _) => none) → ∃ sp, Arg.own (.use p sp) ∈ l ∧ (sp == .move) = true := by
    intro l h
    obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp h
    cases a with
    | ref q => cases eq
    | own leaf =>
      cases leaf with
      | lit v => cases eq
      | use q sp =>
        have pair := Option.some.inj eq
        simp only [Prod.mk.injEq] at pair
        obtain ⟨moved, rfl⟩ := pair
        exact ⟨sp, ha, moved⟩
  have index : ∀ {l : List (Arg T)}, (∃ sp, Arg.own (.use p sp) ∈ l ∧ (sp == .move) = true) →
      ∃ (i : Nat) (sp : Spell), l[i]? = some (.own (.use p sp)) ∧ (sp == .move) = true := by
    rintro l ⟨sp, h, moved⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨i, sp, hi, moved⟩
  unfold Ev.argPlaces at hp
  unfold Ev.madeCall at hm
  cases e with
  | call f as ws dest tail =>
    cases hm
    exact index (pick hp)
  | update t f as ws =>
    cases hm
    rcases List.mem_cons.mp hp with head | rest
    · simp only [Prod.mk.injEq] at head
      obtain ⟨consumed, rfl⟩ := head
      refine ⟨0, .move, ?_, rfl⟩
      rw [List.getElem?_cons_zero, ← consumed]
      rfl
    · obtain ⟨sp, mem, moved⟩ := pick rest
      exact index ⟨sp, List.mem_cons_of_mem _ mem, moved⟩
  | _ => cases hp

/-! ## A tail call's reference arguments -/

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- FN-10's second condition at an accepted transfer: each reference argument
and each key set it depends on is rooted at a reference parameter. -/
theorem rooted_args {self : Boundary T K} {site : CallSite} {facts : TailFacts} (h : fn10Check self site facts = none)
    {i : Nat} {paths : List CodePath} (hi : site.args[i]? = some (.ref paths)) :
    (∀ a ∈ paths, ∃ r, a.root = .refParam r) ∧
      ∀ s ∈ site.selectors, s.1 = i → ∃ r, s.2.root = .refParam r := by
  have root : ∀ {x : SRoot}, (match x with
      | .refParam r => self.refParams.contains r
      | _ => false) = true → ∃ r, x = .refParam r := by
    intro x hx
    cases x with
    | refParam r => exact ⟨r, rfl⟩
    | _ => cases hx
  unfold fn10Check at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i none
      have no := List.find?_eq_none.mp none (i, .ref paths) (by
        refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_range (List.getElem?_eq_some_iff.mp hi).1, hi⟩)
      dsimp only at no
      rw [Bool.not_eq_true, Bool.or_eq_false_iff] at no
      obtain ⟨all, sel⟩ := no
      rw [Bool.not_eq_false'] at all
      refine ⟨fun a ha => root (List.all_eq_true.mp all a ha), fun s hs eq => ?_⟩
      have one := List.any_eq_false.mp sel s hs
      try dsimp only at one
      rw [eq, beq_self_eq_true, Bool.true_and] at one
      have flip : ∀ {b : Bool}, ¬(!b) = true → b = true := by
        intro b h
        cases b with
        | true => rfl
        | false => exact absurd rfl h
      exact root (flip one)

omit [TypeSys T] [ContractReads K] in
theorem stepwise_root {o : OverlapAt T} {a : CodePath} (h : o.stepwise a = true) {l : Loc T}
    (hl : o.resolve a = some l) : l.root = a.root := by
  unfold OverlapAt.stepwise at h
  rw [hl] at h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

omit [DecidableEq T] [TypeSys T] in
theorem from_refParam {l : Loc T} {r : String} (h : l.root = .refParam r) : l.fromRefParam = true := by
  cases l with
  | path p =>
    obtain ⟨root, steps⟩ := p
    have : root = .refParam r := h
    subst this
    rfl
  | cover a t s _ =>
    obtain ⟨root, steps⟩ := a
    have : root = .refParam r := h
    subst this
    rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Each event stands at the node it is one of. -/
theorem same_node (h : nodesAgree bodies prog vm = true) {fn j : Nat} {b : Body T} {node : Node T} {e : Ev T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) (he : e ∈ node.evs) {f : Fn T K} {v : BodyView T}
    {n : Nat} {o : OverlapAt T} (hv : viewAt prog states vm fn j = some (f, v, n, o)) :
    sameNode vm fn (v.node n) e = true := by
  obtain ⟨hf, hbody, rfl, rfl⟩ := viewAt_some hv
  have one := functionsAll_at h hb hf
  try dsimp only at one
  rw [hbody] at one
  have two := List.all_eq_true.mp one j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  try dsimp only at two
  rw [hn] at two
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp two e he)).1

/-- FN-10's judgment of chapter 9's view gives chapter 7's premise that a
self-tail call's reference arguments name storage under the function's
reference parameters. -/
theorem tailArgs_of_views (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states) :
    tailArgsFromParams tc pr bodies = true := by
  have cl := clauses va.program
  unfold tailArgsFromParams
  refine evsAll_mono (evsAll_and cl.accesses cl.arguments) ?_
  intro fn b j node st e hb hn he both
  have arg := (Bool.and_eq_true_iff.mp both).2
  cases e with
  | call g args ws dest tail =>
    cases tail with
    | false => rfl
    | true =>
      obtain ⟨f, v, n, o, site, callee, ca, _⟩ := call_at arg (g := g) (args := args) (off := 0) rfl
      have at' := node_at va hb hn ca.view
      have node' := same_node cl.nodes hb hn he ca.view
      obtain ⟨facts, isTail⟩ : ∃ facts, v.node n = .tail site facts := by
        have hs := ca.makes
        cases hx : v.node n with
        | tail s facts =>
          rw [hx] at hs
          cases hs
          exact ⟨facts, rfl⟩
        | call s dests => rw [hx] at node'; cases node'
        | _ => rw [hx] at hs; cases hs
      have fn10 := accepted_call accepts at'.listed at'.body at'.bound isTail
      dsimp only
      refine List.all_eq_true.mpr fun a ha => ?_
      cases a with
      | own _ => rfl
      | ref p =>
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
        obtain ⟨x, hx, same⟩ := ca.same i _ hi
        obtain ⟨paths, rfl, names, _⟩ := ref_arg same
        obtain ⟨roots, sets⟩ := rooted_args fn10 hx
        refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun l hl => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
        · obtain ⟨a, ha, res⟩ := names l hl
          obtain ⟨r, hr⟩ := roots a ha
          exact from_refParam ((stepwise_root (ca.paths a (ref_path hx ha)).1 res).trans hr)
        · obtain ⟨s, hs, index, res⟩ := selector_of ca.selectors hi hd
          obtain ⟨r, hr⟩ := sets s hs index
          exact from_refParam ((stepwise_root (ca.paths s.2 (selector_path hs)).1 res).trans hr)
  | _ => rfl

/-! ## A call's reference arguments apart -/

/-- EFF-5's judgment of chapter 9's view, with the callee's row cut to what
chapter 7 states, gives chapter 7's premise on a call's reference arguments,
its key sets and an update's copied target. -/
theorem refArgs_of_views (va : ViewsAgree tc pr bodies prog states vm) (limit : coarseCallsOk prog states = true) :
    refArgsApart tc pr bodies = true := by
  have cl := clauses va.program
  unfold refArgsApart
  refine evsAll_mono (evsAll_and cl.accesses cl.arguments) ?_
  intro fn b j node st e hb hn he both
  obtain ⟨acc, arg⟩ := Bool.and_eq_true_iff.mp both
  dsimp only
  cases hr : e.calledRow bodies with
  | none => rfl
  | some r =>
    obtain ⟨sub, ws⟩ := r
    dsimp only
    obtain ⟨g, args, off, hm⟩ : ∃ g args off, e.madeCall (ctxAt tc (pr fn) b j) = some (g, args, off) := by
      cases e with
      | call f as w d t => exact ⟨_, _, _, rfl⟩
      | update p f as w => exact ⟨_, _, _, rfl⟩
      | _ => cases hr
    obtain ⟨f, v, n, o, site, callee, ca, _⟩ := call_at arg hm
    have at' := node_at va hb hn ca.view
    obtain ⟨cut, _, handles⟩ := coarse_at limit at'.listed at'.body at'.bound ca.makes ca.calls
    rw [← at'.answers] at cut handles
    unfold cutCallOk eff5Check at cut
    have eff := ca.effects sub ws hr
    have plain : ∀ a ∈ callPaths callee site, (o.resolve a).any (Loc.plain o.tc) = true := by
      intro a ha
      rw [at'.cells]
      exact (ca.paths a ha).2
    have proves : (ctxAt tc (pr fn) b j).proves = (o.withRow f.boundary).pr := at'.proves
    have apart : ∀ {a a' : CodePath} {l m : Loc T}, (o.withRow f.boundary).disjoint a a' = true →
        o.resolve a = some l → o.resolve a' = some m →
        overlapsLoc (ctxAt tc (pr fn) b j).tc (ctxAt tc (pr fn) b j).proves l m = false := by
      intro a a' l m d hl hm
      rw [proves]
      have := locations_apart (o := o.withRow f.boundary) d hl hm
      have cells : (o.withRow f.boundary).tc = tc := at'.cells
      rw [cells] at this
      exact this
    have rowMem : ∀ x ∈ callee.cut.substRow site.args,
        x ∈ callAccesses callee.cut (site.args.map (CallArg.sparing (v.written n))) :=
      fun x hx => row_accesses (substRow_sparing _ hx)
    have handle : ∀ {a : CodePath} {l' k : Loc T},
        a ∈ site.args.flatMap (fun | .ref paths => paths | _ => []) ++ site.selectors.map (·.2) →
        o.resolve a = some l' → l'.handlePart = some k → ∀ {x : CallEffect}, x ∈ callAccesses callee.cut site.args →
        x.access.write = true → ∀ {m : Loc T}, o.resolve x.access.path = some m →
        overlapsLoc (ctxAt tc (pr fn) b j).tc (ctxAt tc (pr fn) b j).proves m k = false := by
      intro a l' k ha resa part x hx write m resm
      have one := List.all_eq_true.mp handles a ha
      rw [show (o.withRow f.boundary).resolve a = some l' from resa, Option.all_some, part, Option.all_some] at one
      have two := List.all_eq_true.mp one x (List.mem_filter.mpr ⟨hx, write⟩)
      rw [show (o.withRow f.boundary).resolve x.access.path = some m from resm, Option.all_some,
        show (o.withRow f.boundary).tc = tc from at'.cells, ← proves] at two
      exact (Bool.not_eq_true' _).mp two
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · -- a key set or a handle beside a write or a consumption
      unfold argSetsApart
      dsimp only
      refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun k hk =>
        List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun l hl => ?_
      rw [Bool.not_eq_true']
      obtain ⟨i, hi⟩ := listed_ref hm hq
      rcases List.mem_append.mp hk with set | part
      rotate_left
      · obtain ⟨l', hl', part⟩ := List.mem_filterMap.mp part
        obtain ⟨a, ha, resa⟩ : ∃ a ∈ site.args.flatMap (fun | .ref paths => paths | _ => []) ++ site.selectors.map (·.2),
            o.resolve a = some l' := by
          rcases List.mem_append.mp hl' with target | set
          · obtain ⟨x, hx, same⟩ := ca.same i _ hi
            obtain ⟨paths, rfl, names, _⟩ := ref_arg same
            obtain ⟨a, ha, res⟩ := names l' target
            exact ⟨a, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hx, ha⟩), res⟩
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
            obtain ⟨s, hs, _, res⟩ := selector_of ca.selectors hi hd
            exact ⟨s.2, List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩), res⟩
        rcases List.mem_append.mp hp with written | consumed
        · obtain ⟨⟨i', c, p'⟩, mem, eq⟩ := List.mem_filterMap.mp written
          dsimp only at eq
          split at eq
          · rename_i isWrite
            cases eq
            obtain ⟨x, hx, _, write, resx⟩ := effect_of eff mem hl
            exact handle ha resa part (row_accesses hx) (write.trans isWrite) resx
          · cases eq
        · obtain ⟨⟨c, p'⟩, mem, eq⟩ := List.mem_filterMap.mp consumed
          dsimp only at eq
          split at eq
          · rename_i isMove
            cases eq
            subst isMove
            obtain ⟨i', sp, hi', moved⟩ := consumed_arg hm mem
            obtain ⟨x, hx, same⟩ := ca.same i' _ hi'
            obtain ⟨place, offsets, val, rfl, names⟩ := moved_arg same moved
            obtain ⟨a', ha', resa'⟩ := names l hl
            exact handle ha resa part (place_accesses hx ha') rfl resa'
          · cases eq
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
      obtain ⟨s, hs, _, res⟩ := selector_of ca.selectors hi hd
      rcases List.mem_append.mp hp with written | consumed
      · obtain ⟨⟨i', k, p'⟩, mem, eq⟩ := List.mem_filterMap.mp written
        dsimp only at eq
        split at eq
        · rename_i isWrite
          cases eq
          obtain ⟨x, hx, _, write, resx⟩ := effect_of eff mem hl
          exact apart (selector_apart cut (rowMem x hx) hs (write.trans isWrite) (plain _ (row_path hx))
            (plain _ (selector_path hs))) resx res
        · cases eq
      · obtain ⟨⟨k, p'⟩, mem, eq⟩ := List.mem_filterMap.mp consumed
        dsimp only at eq
        split at eq
        · rename_i isMove
          cases eq
          subst isMove
          obtain ⟨i', sp, hi', moved⟩ := consumed_arg hm mem
          obtain ⟨x, hx, same⟩ := ca.same i' _ hi'
          obtain ⟨place, offsets, val, rfl, names⟩ := moved_arg same moved
          obtain ⟨a, ha, resa⟩ := names l hl
          have spared : (site.args.map (CallArg.sparing (v.written n)))[i']? =
              some (.byValue true place offsets val) := by
            rw [List.getElem?_map, hx]
            rfl
          exact apart (selector_apart cut (place_accesses spared ha) hs rfl
            (plain a (value_path hx (List.mem_append_left _ ha))) (plain _ (selector_path hs))) resa res
        · cases eq
    · -- an update's copied target beside a write
      unfold copyTargetApart
      cases e with
      | update p g' as w =>
        dsimp only
        cases hm
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        refine List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr fun r hr' => ?_
        obtain ⟨i, k, q⟩ := r
        dsimp only
        cases isWrite : k == RowCat.writes with
        | false => simp [bne, isWrite]
        | true =>
          refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun m hm' => ?_))
          rw [Bool.not_eq_true']
          obtain ⟨y, hy, argy, write, resy⟩ := effect_of eff hr' hm'
          unfold accessesAt at acc
          have view : viewAt prog states vm fn j = some (f, v, n, o) := ca.view
          rw [show (ctxAt tc (pr fn) b j).node = j from rfl, view] at acc
          have target := List.all_eq_true.mp (Bool.and_eq_true_iff.mp acc).2 l hl
          have named := (Bool.and_eq_true_iff.mp target).2
          rw [ca.makes, Option.bind_some] at named
          cases hx : site.args[0]? with
          | none => rw [hx] at named; cases named
          | some x =>
            rw [hx] at named
            cases x with
            | ref paths => cases named
            | byValue mv place offsets val =>
              dsimp only at named
              obtain ⟨a, ha, resa⟩ := List.any_eq_true.mp named
              obtain ⟨ha, kept⟩ := List.mem_filter.mp ha
              have resa : o.resolve a = some l := beq_iff_eq.mp resa
              obtain ⟨z, hz, argz, pathz⟩ : ∃ z ∈ callAccesses callee.cut
                  (site.args.map (CallArg.sparing (v.written n))), z.arg = 0 ∧ z.access.path = a := by
                cases mv with
                | true =>
                  have spared : (site.args.map (CallArg.sparing (v.written n)))[0]? =
                      some (.byValue true place offsets val) := by
                    rw [List.getElem?_map, hx]
                    rfl
                  rcases List.mem_append.mp ha with inPlace | inOffsets
                  · exact ⟨_, place_accesses spared inPlace, rfl, rfl⟩
                  · exact ⟨_, offset_accesses spared inOffsets, rfl, rfl⟩
                | false =>
                  have spared : (site.args.map (CallArg.sparing (v.written n)))[0]? =
                      some (.byValue false (place.filter (v.written n).contains)
                        (offsets.filter (v.written n).contains) val) := by
                    rw [List.getElem?_map, hx]
                    rfl
                  rcases List.mem_append.mp ha with inPlace | inOffsets
                  · refine ⟨_, place_accesses (a := a) spared ?_, rfl, rfl⟩
                    cases place with
                    | none => cases inPlace
                    | some w =>
                      have eq : a = w := by simpa using inPlace
                      subst eq
                      rw [Option.filter_some, ite_eq_left kept]
                      exact List.mem_singleton.mpr rfl
                  · exact ⟨_, offset_accesses spared (List.mem_filter.mpr ⟨inOffsets, kept⟩), rfl, rfl⟩
              have d := effects_apart cut hz (rowMem y hy) (by rw [argz, argy]; omega)
                (by rw [write, isWrite, Bool.or_true])
                (by rw [pathz]; exact plain a (value_path hx ha)) (plain _ (row_path hy))
              rw [pathz] at d
              exact apart d resa resy
      | _ => rfl
    · -- two entries of the callee's row
      refine List.all_eq_true.mpr fun r hr' => ?_
      obtain ⟨i, k, p⟩ := r
      dsimp only
      cases isWrite : k == RowCat.writes with
      | false => simp [bne, isWrite]
      | true =>
        refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun r' hr'' => ?_))
        obtain ⟨i', k', q⟩ := r'
        dsimp only
        by_cases same : i = i'
        · subst same
          rw [beq_self_eq_true, Bool.true_or]
        · refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr fun m hm' => ?_))
          rw [Bool.not_eq_true']
          obtain ⟨x, hx, argx, write, resx⟩ := effect_of eff hr' hl
          obtain ⟨y, hy, argy, _, resy⟩ := effect_of eff hr'' hm'
          exact apart (effects_apart cut (rowMem x hx) (rowMem y hy) (by rw [argx, argy]; omega)
            (by rw [write, isWrite, Bool.true_or]) (plain _ (row_path hx)) (plain _ (row_path hy))) resx resy

end ViewsProof
end Kernel
