module

public import Whitefoot.StateProof.Values

/-!
# What the proofs of `TransfersExtend` share: well-formed states, and what adding to one keeps

`WF` lists the conditions of `State.WellFormed` one by one, and
`wellFormed_iff` says they are the same; `kindOk` is what `State.nodeKinds`
asks of one node. A transfer builds its state by a few operations: it adds a
node (`State.addNode`), a fact (`State.addFact`), an alias, a carried form or
a root's version, and it takes a root's entries away (`State.leave`). For
each, this file gives what the operation needs so that the state stays well
formed, and what it leaves as it was:

- `Adds st T`: `T` has every node, fact, join and carried form of `st`, and
  each name that is a node of `st` is the same node in `T`. It gives
  `State.Extends` (`Adds.extends`).
- `Quiet st T`: besides, the roots, the names, the known formals and the
  carried forms are those of `st`, and the only versions added hold a private
  observation. Every read is quiet.
- `Facts st T`: besides, only facts were added.

A condition a node or a fact of `st` meets is met in `T` as well, because it
asks only that names are nodes of a kind and a type, or that a constant's
name is no node (`kindOk_mono`, `FactOk.mono`).

The names a transfer makes contain a space, which no named constant's name
does (`StateLaws.const_names`), and only the read of a version begins with
`v `: `Plain` states both of a text, and a longer text keeps them.

The lemmas are in `Kernel.StateProof.Extend`, apart from those of the pieces
that prove what each transfer covers.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

/-! ## Lists -/

theorem noRepeat_iff : ∀ {l : List String}, noRepeat l = true ↔ l.Nodup
  | [] => ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | x :: l => by
    rw [List.nodup_cons]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := noRepeat_cons h
      exact ⟨h1, noRepeat_iff.1 h2⟩
    · intro h
      exact noRepeat_cons_of h.1 (noRepeat_iff.2 h.2)

/-- A fold keeps what each of its steps keeps. -/
theorem foldl_inv {α β : Type} (P : β → Prop) {g : β → α → β} :
    ∀ (l : List α), (∀ b, ∀ a ∈ l, P b → P (g b a)) → ∀ b, P b → P (l.foldl g b)
  | [], _, _, h => h
  | a :: l, hg, b, h => by
    rw [List.foldl_cons]
    exact foldl_inv P l (fun b' a' ha' => hg b' a' (List.mem_cons_of_mem _ ha')) _
      (hg b a List.mem_cons_self h)

theorem any_mono {α : Type} {o o' : Option α} {p : α → Bool} (h : ∀ a, o = some a → o' = some a)
    (hp : o.any p = true) : o'.any p = true := by
  cases ho : o with
  | none =>
    rw [ho] at hp
    simp at hp
  | some a =>
    rw [h a ho]
    rw [ho] at hp
    exact hp

theorem bind_mono {α β : Type} {o o' : Option α} {g : α → Option β} (h : ∀ a, o = some a → o' = some a) :
    ∀ b, o.bind g = some b → o'.bind g = some b := by
  intro b hb
  cases ho : o with
  | none =>
    rw [ho] at hb
    simp at hb
  | some a =>
    rw [h a ho]
    rw [ho] at hb
    exact hb

/-! ## The nodes of a state -/

theorem has_iff {st : State σ} {x : String} : st.has x = true ↔ ∃ n ∈ st.nodes, n.name = x := by
  constructor
  · exact node_of_has
  · intro h
    obtain ⟨n, hn, hx⟩ := h
    subst hx
    exact has_of_mem hn

theorem has_false_iff {st : State σ} {x : String} : st.has x = false ↔ ∀ n ∈ st.nodes, n.name ≠ x := by
  constructor
  · intro h n hn hx
    rw [has_iff.2 ⟨n, hn, hx⟩] at h
    cases h
  · intro h
    cases hh : st.has x with
    | false => rfl
    | true =>
      obtain ⟨n, hn, hx⟩ := has_iff.1 hh
      exact absurd hx (h n hn)

theorem isVal_iff {st : State σ} {x : String} :
    st.isVal x = true ↔ ∃ n sv, st.node? x = some n ∧ n.kind = .val sv := by
  constructor
  · intro h
    unfold State.isVal at h
    cases hf : st.node? x with
    | none =>
      rw [hf] at h
      simp at h
    | some n =>
      obtain ⟨nm, kind, ty⟩ := n
      cases kind with
      | val sv => exact ⟨_, sv, rfl, rfl⟩
      | ver v =>
        rw [hf] at h
        simp at h
  · intro h
    obtain ⟨⟨nm, kind, ty⟩, sv, hn, hk⟩ := h
    cases hk
    simp [State.isVal, hn]

theorem isVer_iff {st : State σ} {x : String} :
    st.isVer x = true ↔ ∃ n v, st.node? x = some n ∧ n.kind = .ver v := by
  constructor
  · intro h
    unfold State.isVer at h
    cases hf : st.node? x with
    | none =>
      rw [hf] at h
      simp at h
    | some n =>
      obtain ⟨nm, kind, ty⟩ := n
      cases kind with
      | ver v => exact ⟨_, v, rfl, rfl⟩
      | val sv =>
        rw [hf] at h
        simp at h
  · intro h
    obtain ⟨⟨nm, kind, ty⟩, v, hn, hk⟩ := h
    cases hk
    simp [State.isVer, hn]

theorem tyOf_of_node? {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) :
    st.tyOf x = some n.ty := by
  simp [State.tyOf, h]

theorem node?_of_tyOf {st : State σ} {x : String} {ty : σ.Ty} (h : st.tyOf x = some ty) :
    ∃ n, st.node? x = some n ∧ n.ty = ty := by
  unfold State.tyOf at h
  cases hf : st.node? x with
  | none =>
    rw [hf] at h
    simp at h
  | some n =>
    rw [hf] at h
    exact ⟨n, rfl, by simpa using h⟩

/-- Each name that is a node of `st` is the same node in `T`. -/
def NodesKept (st T : State σ) : Prop :=
  ∀ x n, st.node? x = some n → T.node? x = some n

/-- No node has the name of a named constant. -/
def NoConst (st : State σ) : Prop :=
  ∀ n ∈ st.nodes, (σ.constant n.name).isNone = true

theorem NodesKept.isVal {st T : State σ} (hn : NodesKept st T) {x : String} (h : st.isVal x = true) :
    T.isVal x = true := by
  obtain ⟨n, sv, h1, h2⟩ := isVal_iff.1 h
  exact isVal_iff.2 ⟨n, sv, hn x n h1, h2⟩

theorem NodesKept.isVer {st T : State σ} (hn : NodesKept st T) {x : String} (h : st.isVer x = true) :
    T.isVer x = true := by
  obtain ⟨n, v, h1, h2⟩ := isVer_iff.1 h
  exact isVer_iff.2 ⟨n, v, hn x n h1, h2⟩

theorem NodesKept.tyOf {st T : State σ} (hn : NodesKept st T) {x : String} :
    ∀ ty, st.tyOf x = some ty → T.tyOf x = some ty := by
  intro ty h
  obtain ⟨n, h1, h2⟩ := node?_of_tyOf h
  rw [tyOf_of_node? (hn x n h1), h2]

theorem NodesKept.has {st T : State σ} (hn : NodesKept st T) {x : String} (h : st.has x = true) : T.has x = true := by
  unfold State.has at h
  obtain ⟨n, h1⟩ := Option.isSome_iff_exists.1 h
  exact has_of_node? (hn x n h1)

theorem kept_of_nodes {st T : State σ} (h : T.nodes = st.nodes) : NodesKept st T := by
  intro x n hn
  unfold State.node? at hn ⊢
  rw [h]
  exact hn

/-! ## What a node, a clause and a fact ask of the state -/

/-- What `State.nodeKinds` asks of a node. -/
def kindOk (st : State σ) (n : SNode σ) : Bool :=
  match n.kind with
  | .val (.row r args) => args.all st.isVal && st.operandTypes r args
  | .val (.construct _ fields) => fields.all fun f => st.isVal f.2
  | .ver (.value x) => st.isVal x && (st.tyOf x).any (σ.sameTy n.ty)
  | .val (.read ver path) =>
    st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty path).any fun ty => σ.sameTy ty n.ty
  | .val (.refRead reads _) => reads.all fun r =>
    st.isVer r.version && (r.source.isSome ||
      ((st.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy n.ty))
  | _ => true

theorem nodeKinds_eq (st : State σ) :
    st.nodeKinds = (st.roots.all (fun rv => st.isVer rv.2) && st.nodes.all (kindOk st)) := rfl

theorem kindOk_mono {st T : State σ} (hn : NodesKept st T) {n : SNode σ} (h : kindOk st n = true) :
    kindOk T n = true := by
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | ver v =>
    cases v with
    | value x =>
      have h' : (st.isVal x && (st.tyOf x).any (σ.sameTy ty)) = true := h
      show (T.isVal x && (T.tyOf x).any (σ.sameTy ty)) = true
      rw [Bool.and_eq_true] at h' ⊢
      exact ⟨hn.isVal h'.1, any_mono hn.tyOf h'.2⟩
    | _ => rfl
  | val v =>
    cases v with
    | row r args =>
      have h' : (args.all st.isVal && st.operandTypes r args) = true := h
      show (args.all T.isVal && T.operandTypes r args) = true
      rw [Bool.and_eq_true] at h' ⊢
      exact ⟨List.all_eq_true.2 fun x hx => hn.isVal (List.all_eq_true.1 h'.1 x hx),
        operandTypes_mono (fun _ _ => hn.tyOf) h'.2⟩
    | construct tag fields =>
      have h' : (fields.all fun f => st.isVal f.2) = true := h
      show (fields.all fun f => T.isVal f.2) = true
      rw [List.all_eq_true] at h' ⊢
      exact fun x hx => hn.isVal (h' x hx)
    | read ver path =>
      have h' : (st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty path).any
        fun t => σ.sameTy t ty) = true := h
      show (T.isVer ver && ((T.tyOf ver).bind fun ty => pathTy σ ty path).any
        fun t => σ.sameTy t ty) = true
      rw [Bool.and_eq_true] at h' ⊢
      exact ⟨hn.isVer h'.1, any_mono (bind_mono hn.tyOf) h'.2⟩
    | refRead reads sel =>
      have h' : (reads.all fun r => st.isVer r.version && (r.source.isSome ||
        ((st.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy ty))) = true := h
      show (reads.all fun r => T.isVer r.version && (r.source.isSome ||
        ((T.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy ty))) = true
      rw [List.all_eq_true] at h' ⊢
      intro r hr
      have h1 := h' r hr
      rw [Bool.and_eq_true, Bool.or_eq_true] at h1 ⊢
      exact ⟨hn.isVer h1.1, h1.2.imp_right fun h => any_mono (bind_mono hn.tyOf) h⟩
    | _ => rfl

theorem readsValues_mono {st T : State σ} (hn : NodesKept st T) (hc : NoConst T) {s : Stated}
    (h : st.readsValues s = true) : T.readsValues s = true := by
  unfold State.readsValues at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have h1 := h x hx
  rw [Bool.or_eq_true, Bool.and_eq_true] at h1 ⊢
  rcases h1 with h1 | h1
  · exact Or.inl (hn.isVal h1)
  · refine Or.inr ⟨h1.1, ?_⟩
    cases hh : T.has x with
    | false => rfl
    | true =>
      obtain ⟨n, hm, he⟩ := has_iff.1 hh
      have h2 := hc n hm
      rw [he, Option.isNone_iff_eq_none] at h2
      have h3 := h1.1
      rw [h2] at h3
      simp at h3

theorem routeReads_mono {st T : State σ} (hn : NodesKept st T) (hc : NoConst T) {r : Option (String × String)}
    (h : st.routeReads r = true) : T.routeReads r = true := by
  cases r with
  | none => rfl
  | some p =>
    obtain ⟨x, v⟩ := p
    have h' : (st.isVal x && st.readsValues (routeTest x v)) = true := h
    show (T.isVal x && T.readsValues (routeTest x v)) = true
    rw [Bool.and_eq_true] at h' ⊢
    exact ⟨hn.isVal h'.1, readsValues_mono hn hc h'.2⟩

/-- What a well-formed state asks of a fact. -/
structure FactOk (st : State σ) (f : Fact) : Prop where
  reads : st.readsValues f.stated = true
  inScope : f.stated.scoped = true
  route : st.routeReads f.route = true
  stable : f.stated.stable = true
  source : st.factSourceOk f = true

theorem FactOk.mono {st T : State σ} (hn : NodesKept st T) (hc : NoConst T) {f : Fact} (h : FactOk st f) :
    FactOk T f :=
  by
    refine ⟨readsValues_mono hn hc h.reads, h.inScope, routeReads_mono hn hc h.route, h.stable, ?_⟩
    have src := h.source
    unfold State.factSourceOk at src ⊢
    cases e : f.backExit with
    | none => rw [e] at src; exact src
    | some d =>
      rw [e] at src
      simp only [Bool.and_eq_true, List.all_eq_true] at src ⊢
      obtain ⟨⟨⟨origin, before⟩, after⟩, names⟩ := src
      exact ⟨⟨⟨origin, hn.isVer before⟩, hn.isVer after⟩, fun x hx => hn.isVal (names x hx)⟩

/-- What a well-formed state asks of a carried form. -/
def CarriedOk (st : State σ) (c : CarriedForm) : Prop :=
  c.rel.stable = true ∧ st.readsValues (.rel c.rel) = true

/-- What a well-formed state asks of a known formal, `names` being the
state's. -/
structure KnownOk (st : State σ) (names : List (String × String)) (e : String × FormalReads) : Prop where
  unnamed : names.any (·.2 == e.1) = false
  entry : st.isVer (entryVerName e.1) = true
  capture : st.isVal e.2.capture = true
  typed : (((st.tyOf e.2.capture).bind σ.referent).any fun ty =>
    (st.tyOf (entryVerName e.1)).any (σ.sameTy ty)) = true

/-- A capture refers to its referent's type in each state that keeps the
nodes. -/
theorem captureOf_mono {st T : State σ} (hn : NodesKept st T) {c v : String}
    (h : (((st.tyOf c).bind σ.referent).any fun ty => (st.tyOf v).any (σ.sameTy ty)) = true) :
    (((T.tyOf c).bind σ.referent).any fun ty => (T.tyOf v).any (σ.sameTy ty)) = true := by
  cases ho : (st.tyOf c).bind σ.referent with
  | none =>
    rw [ho] at h
    simp at h
  | some ty =>
    rw [ho] at h
    have h' : (st.tyOf v).any (σ.sameTy ty) = true := h
    rw [bind_mono hn.tyOf ty ho]
    show (T.tyOf v).any (σ.sameTy ty) = true
    exact any_mono hn.tyOf h'

theorem KnownOk.mono {st T : State σ} (hn : NodesKept st T) {names : List (String × String)}
    {e : String × FormalReads} (h : KnownOk st names e) : KnownOk T names e :=
  ⟨h.unnamed, hn.isVer h.entry, hn.isVal h.capture, captureOf_mono hn h.typed⟩

/-- The conditions of `State.WellFormed`, one by one. -/
structure WF (st : State σ) : Prop where
  nodup : noRepeat (st.nodes.map (·.name)) = true
  older : readsOlder st.nodes = true
  noConst : NoConst st
  facts : ∀ f ∈ st.facts, FactOk st f
  rootsVer : ∀ rv ∈ st.roots, st.isVer rv.2 = true
  kinds : ∀ n ∈ st.nodes, kindOk st n = true
  named : ∀ n ∈ st.nodes, readNamed n = true
  carried : ∀ c ∈ st.carried, CarriedOk st c
  knownNodup : noRepeat (st.known.map (·.1)) = true
  aliases : ∀ a ∈ st.aliases, st.has a.1 = false
  known : ∀ e ∈ st.known, KnownOk st st.names e

theorem wellFormed_iff {st : State σ} : st.WellFormed = true ↔ WF st := by
  constructor
  · intro h
    simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨h5, h6⟩, h7⟩, ⟨h8, h9⟩, h10, h11⟩ := h
    rw [nodeKinds_eq, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h5
    refine ⟨h1, h2, h3, fun f hf => ⟨(h4 f hf).1, (h4 f hf).2, (h7 f hf).1, (h7 f hf).2.1, (h7 f hf).2.2⟩,
      h5.1, h5.2, h6, h8, h9, fun a ha => ?_, fun e he => ?_⟩
    · have := h10 a ha
      rw [Bool.not_eq_true'] at this
      exact this
    · obtain ⟨r, d⟩ := e
      have := h11 (r, d) he
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := this
      rw [Bool.not_eq_true'] at k1
      exact ⟨k1, k2, k3, k4⟩
  · intro w
    simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨w.nodup, w.older⟩, w.noConst⟩, fun f hf => ⟨(w.facts f hf).reads, (w.facts f hf).inScope⟩⟩,
      ⟨⟨?_, w.named⟩, fun f hf => ⟨(w.facts f hf).route, (w.facts f hf).stable, (w.facts f hf).source⟩⟩,
      ⟨w.carried, w.knownNodup⟩, fun a ha => ?_, fun e he => ?_⟩
    · rw [nodeKinds_eq, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      exact ⟨w.rootsVer, w.kinds⟩
    · rw [Bool.not_eq_true']
      exact w.aliases a ha
    · obtain ⟨r, d⟩ := e
      have k := w.known (r, d) he
      refine ⟨⟨⟨?_, k.entry⟩, k.capture⟩, k.typed⟩
      rw [Bool.not_eq_true']
      exact k.unnamed

theorem WF.wellFormed {st : State σ} (w : WF st) : st.WellFormed = true := wellFormed_iff.2 w

theorem WF.reads {st : State σ} (w : WF st) {n : SNode σ} (hn : n ∈ st.nodes) : ∀ y ∈ n.reads, st.has y = true := by
  intro y hy
  exact has_iff.2 (readsOlder_mem st.nodes w.older n hn y hy)

theorem WF.isVal_of_kind {st : State σ} (w : WF st) {n : SNode σ} (hn : n ∈ st.nodes) {sv : SVal}
    (hk : n.kind = .val sv) : st.isVal n.name = true :=
  isVal_of_node w.nodup hn hk

/-- A name that is a node stands for itself. -/
theorem WF.canon {st : State σ} (w : WF st) {x : String} (h : st.has x = true) : st.canon x = x :=
  canon_of_has w.wellFormed h

/-- A state that differs from a well-formed one in no node is well formed
where the parts that differ meet their conditions there. -/
theorem WF.sameNodes {st T : State σ} (w : WF st) (hn : T.nodes = st.nodes) (hf : ∀ f ∈ T.facts, FactOk st f)
    (hr : ∀ rv ∈ T.roots, st.isVer rv.2 = true) (hc : ∀ c ∈ T.carried, CarriedOk st c)
    (hk : noRepeat (T.known.map (·.1)) = true) (ha : ∀ a ∈ T.aliases, st.has a.1 = false)
    (hkn : ∀ e ∈ T.known, KnownOk st T.names e) : WF T := by
  have kept : NodesKept st T := kept_of_nodes hn
  have back : NodesKept T st := kept_of_nodes hn.symm
  have hnc : NoConst T := by
    intro n hm
    rw [hn] at hm
    exact w.noConst n hm
  refine ⟨by rw [hn]; exact w.nodup, by rw [hn]; exact w.older, hnc, fun f h => (hf f h).mono kept hnc,
    fun rv h => kept.isVer (hr rv h), fun n h => ?_, fun n h => ?_,
    fun c h => ⟨(hc c h).1, readsValues_mono kept hnc (hc c h).2⟩, hk, fun a h => ?_,
    fun e h => (hkn e h).mono kept⟩
  · rw [hn] at h
    exact kindOk_mono kept (w.kinds n h)
  · rw [hn] at h
    exact w.named n h
  · cases hh : T.has a.1 with
    | false => rfl
    | true =>
      have := ha a h
      rw [back.has hh] at this
      cases this

/-! ## What a larger state keeps -/

/-- `T` has what `st` has, each node of `st` under its own name. -/
structure Adds (st T : State σ) : Prop where
  nodes : ∀ n ∈ st.nodes, n ∈ T.nodes
  kept : NodesKept st T
  facts : ∀ f ∈ st.facts, f ∈ T.facts
  joins : T.joins = st.joins
  carried : ∀ c ∈ st.carried, c ∈ T.carried

theorem Adds.refl (st : State σ) : Adds st st :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => h⟩

theorem Adds.trans {a b c : State σ} (h1 : Adds a b) (h2 : Adds b c) : Adds a c :=
  ⟨fun n h => h2.nodes n (h1.nodes n h), fun x n h => h2.kept x n (h1.kept x n h),
    fun f h => h2.facts f (h1.facts f h), h2.joins.trans h1.joins, fun x h => h2.carried x (h1.carried x h)⟩

theorem Adds.extends {st T : State σ} (h : Adds st T) : st.Extends T := by
  refine ⟨⟨h.nodes, fun f hf => ⟨f, h.facts f hf, rfl, rfl, rfl, rfl, fun _ _ hc => hc⟩, fun e he => ?_⟩, ?_⟩
  · exact ⟨e, by rw [h.joins]; exact he, rfl, fun _ _ hc => hc⟩
  · intro c hc
    exact h.carried c hc

/-- `y` names a node of the state that is no reference value. -/
def ObservedValue (st : State σ) (y : String) : Prop :=
  ∃ n ∈ st.nodes, n.name = y ∧ ∀ ts, n.kind ≠ .val (.ref ts)

theorem ObservedValue.mono {st T : State σ} {y : String} (h : ObservedValue st y) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) :
    ObservedValue T y := by
  obtain ⟨n, mem, named, plain⟩ := h
  exact ⟨n, sub n mem, named, plain⟩

/-- `T` has what `st` has, at the same roots, names and known formals, and
carries the same forms. A version `st` does not have holds one value that is
no reference: the snapshot a projected measure of a contract is read from. -/
structure Quiet (st T : State σ) : Prop where
  adds : Adds st T
  roots : T.roots = st.roots
  names : T.names = st.names
  known : T.known = st.known
  carried : T.carried = st.carried
  versions : ∀ n ∈ T.nodes, ∀ v, n.kind = .ver v → n ∈ st.nodes ∨ ∃ y, v = .value y ∧ ObservedValue T y

theorem Quiet.refl (st : State σ) : Quiet st st := ⟨Adds.refl st, rfl, rfl, rfl, rfl, fun _ h _ _ => .inl h⟩

theorem Quiet.trans {a b c : State σ} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨h1.adds.trans h2.adds, h2.roots.trans h1.roots, h2.names.trans h1.names, h2.known.trans h1.known,
    h2.carried.trans h1.carried, fun n h v k => by
      rcases h2.versions n h v k with old | new
      · rcases h1.versions n old v k with first | ⟨y, same, seen⟩
        · exact .inl first
        · exact .inr ⟨y, same, seen.mono h2.adds.nodes⟩
      · exact .inr new⟩

theorem Quiet.rootVer {st T : State σ} (h : Quiet st T) (r : String) : T.rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [h.roots]

theorem Quiet.formal? {st T : State σ} (h : Quiet st T) (r : String) : T.formal? r = st.formal? r := by
  unfold State.formal?
  rw [h.known, h.names]

theorem Quiet.projectionOf {st T : State σ} (h : Quiet st T) (r : String) :
    T.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf
  rw [h.formal? r]

/-- `T` is `st` with more facts. -/
structure Facts (st T : State σ) : Prop where
  nodes : T.nodes = st.nodes
  roots : T.roots = st.roots
  names : T.names = st.names
  aliases : T.aliases = st.aliases
  joins : T.joins = st.joins
  known : T.known = st.known
  carried : T.carried = st.carried
  facts : ∀ f ∈ st.facts, f ∈ T.facts

theorem Facts.refl (st : State σ) : Facts st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Facts.trans {a b c : State σ} (h1 : Facts a b) (h2 : Facts b c) : Facts a c :=
  ⟨h2.nodes.trans h1.nodes, h2.roots.trans h1.roots, h2.names.trans h1.names, h2.aliases.trans h1.aliases,
    h2.joins.trans h1.joins, h2.known.trans h1.known, h2.carried.trans h1.carried,
    fun f h => h2.facts f (h1.facts f h)⟩

theorem Facts.kept {st T : State σ} (h : Facts st T) : NodesKept st T := kept_of_nodes h.nodes

theorem Facts.quiet {st T : State σ} (h : Facts st T) : Quiet st T :=
  ⟨⟨fun n hn => by rw [h.nodes]; exact hn, h.kept, h.facts, h.joins, fun c hc => by rw [h.carried]; exact hc⟩,
    h.roots, h.names, h.known, h.carried, fun n hn _ _ => .inl (by rw [← h.nodes]; exact hn)⟩

theorem Facts.canon {st T : State σ} (h : Facts st T) (x : String) : T.canon x = st.canon x :=
  canon_of_aliases h.aliases x

theorem Facts.wf {st T : State σ} (h : Facts st T) (w : WF st) (hf : ∀ f ∈ T.facts, FactOk st f) : WF T := by
  refine w.sameNodes h.nodes hf ?_ ?_ ?_ ?_ ?_
  · rw [h.roots]; exact w.rootsVer
  · rw [h.carried]; exact w.carried
  · rw [h.known]; exact w.knownNodup
  · rw [h.aliases]; exact w.aliases
  · rw [h.known, h.names]; exact w.known

/-- What the operations below give of the state they are applied to: it stays
well formed, and only facts are added. -/
def FactsWF (st T : State σ) : Prop := Facts st T ∧ WF T

/-- What a read gives of the state it is made in. -/
def QuietWF (st T : State σ) : Prop := Quiet st T ∧ WF T

theorem FactsWF.quiet {st T : State σ} (h : FactsWF st T) : QuietWF st T := ⟨h.1.quiet, h.2⟩

theorem QuietWF.trans {a b c : State σ} (h1 : QuietWF a b) (h2 : QuietWF b c) : QuietWF a c :=
  ⟨h1.1.trans h2.1, h2.2⟩

/-- A fold of steps that only add facts only adds facts. -/
theorem factsWF_foldl {α : Type} {g : State σ → α → State σ} {st : State σ} (w : WF st) (l : List α)
    (hg : ∀ s, Facts st s → WF s → ∀ a ∈ l, FactsWF s (g s a)) : FactsWF st (l.foldl g st) := by
  refine foldl_inv (fun s => FactsWF st s) l (fun s a ha h => ?_) st ⟨Facts.refl st, w⟩
  have h' := hg s h.1 h.2 a ha
  exact ⟨h.1.trans h'.1, h'.2⟩

/-! ## Adding a fact -/

theorem publishFact_facts (st : State σ) (f : Fact) : Facts st (st.publishFact f) := by
  unfold State.publishFact State.addFact
  split
  · exact Facts.refl st
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => List.mem_append_left _ h⟩

theorem publishFact_wf {st : State σ} (w : WF st) {f : Fact} (h : FactOk st f) :
    FactsWF st (st.publishFact f) := by
  have hm := publishFact_facts st f
  refine ⟨hm, hm.wf w fun g hg => ?_⟩
  unfold State.publishFact State.addFact at hg
  split at hg
  · exact w.facts g hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact w.facts g hg
    · rw [List.mem_singleton.1 hg]
      exact h

theorem addFact_facts (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : Facts st (st.addFact id c s src route) :=
  publishFact_facts st { id, cond := c, stated := s, source := src, route }

theorem addFact_wf {st : State σ} (w : WF st) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String))
    (h : FactOk st { id, cond := c, stated := s, source := src, route }) :
    FactsWF st (st.addFact id c s src route) :=
  publishFact_wf w h

theorem routeTest_names {x v y : String} (h : y ∈ (routeTest x v).names) : y = x := by
  simp only [routeTest, Stated.names, Rel.names, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨t, ht, hty⟩ := h
  have hr : (Rel.isV (.name x) false v).reads = [.name x] := rfl
  rw [hr] at ht
  rw [List.mem_singleton.1 ht] at hty
  exact (Option.some.inj hty).symm

/-- A clause is added only where the state can read it, so the state stays
well formed. -/
theorem addRead_wf_of {st : State σ} (w : WF st) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) (hs : (route.isNone || src == .call || src == .join || src == .row) = true) :
    FactsWF st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine addFact_wf w id c s src route ⟨h1, h2, ?_, h3, hs⟩
    · cases route with
      | none => rfl
      | some p =>
        obtain ⟨x, v⟩ := p
        have hx : st.isVal x = true := h4
        show (st.isVal x && st.readsValues (routeTest x v)) = true
        rw [hx, Bool.true_and]
        unfold State.readsValues
        rw [List.all_eq_true]
        intro y hy
        rw [routeTest_names hy, hx]
        rfl
  · exact ⟨Facts.refl st, w⟩

theorem addRead_wf {st : State σ} (w : WF st) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) (hs : route = none ∨ src = .call) :
    FactsWF st (st.addRead id c s src route) := by
  refine addRead_wf_of w id c s src route ?_
  rcases hs with hs | hs
  · subst hs
    rfl
  · subst hs
    cases route <;> rfl

theorem addMapped_wf {st : State σ} (w : WF st) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) (hs : route = none ∨ src = .call) :
    FactsWF st (st.addMapped id s m src route) := by
  unfold State.addMapped
  split
  · exact addRead_wf w id [] _ src route hs
  · exact ⟨Facts.refl st, w⟩

theorem foldl_isV_stable (x : String) : ∀ (vs : List String) (r : Rel), r.stable = true →
    (vs.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) r).stable = true
  | [], _, h => h
  | w :: vs, r, h => by
    rw [List.foldl_cons]
    exact foldl_isV_stable x vs _ (by simp [Rel.stable, Term.stable, h])

/-- A type fact of a value is a relation that no write changes. -/
theorem typeFacts_stable {x : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ x ty) :
    s.scoped = true ∧ s.stable = true := by
  unfold typeFacts at hs
  cases hr : σ.range ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    simp only [hr, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | none =>
    cases hv : σ.variants ty with
    | none => simp [hr, hv] at hs
    | some vs =>
      cases vs with
      | nil => simp [hr, hv] at hs
      | cons v vs =>
        simp only [hr, hv, List.mem_singleton] at hs
        subst hs
        exact ⟨rfl, foldl_isV_stable x vs (.isV (.name x) false v) rfl⟩

theorem addTypeFacts_wf {st : State σ} (w : WF st) (site : String) {value : String} (ty : σ.Ty)
    (hv : st.isVal value = true) : FactsWF st (st.addTypeFacts site value ty) := by
  unfold State.addTypeFacts
  refine factsWF_foldl w _ fun s hs ws a ha => ?_
  obtain ⟨t, i⟩ := a
  have hm := mem_of_mem_zipIdx ha
  obtain ⟨h1, h2⟩ := typeFacts_stable hm
  refine addFact_wf ws _ _ _ _ _ ⟨?_, h1, rfl, h2, rfl⟩
  unfold State.readsValues
  rw [List.all_eq_true]
  intro y hy
  rw [typeFacts_names hm y hy, hs.kept.isVal hv]
  rfl

/-! ## Adding a node -/

theorem addNode_names (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).names = st.names := by
  unfold State.addNode
  split <;> rfl

theorem addNode_known (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).known = st.known := by
  unfold State.addNode
  split <;> rfl

theorem addNode_carried (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).carried = st.carried := by
  unfold State.addNode
  split <;> rfl

theorem addNode_kept (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    NodesKept st (st.addNode name k ty) := by
  intro x n hn
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name k ty hh]
    exact hn
  | false =>
    have hx : x ≠ name := by
      intro he
      rw [← he, has_of_node? hn] at hh
      cases hh
    rw [addNode_node?_ne st name k ty hx]
    exact hn

theorem addNode_adds (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    Adds st (st.addNode name k ty) :=
  ⟨addNode_keeps st name k ty, addNode_kept st name k ty,
    fun f hf => by rw [addNode_facts]; exact hf, addNode_joins st name k ty,
    fun c hc => by rw [addNode_carried]; exact hc⟩

theorem addNode_quiet (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    Quiet st (st.addNode name (.val v) ty) := by
  refine ⟨addNode_adds st name _ ty, addNode_roots st name _ ty, addNode_names st name _ ty,
    addNode_known st name _ ty, addNode_carried st name _ ty, fun n hn _ hk => ?_⟩
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name _ ty hh] at hn
    exact .inl hn
  | false =>
    rw [addNode_nodes st name _ ty hh] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · cases hk
    · exact .inl hn

/-- A snapshot of an observation is a version no root has. -/
theorem addSnapshot_quiet (st : State σ) (name : String) {y : String} (ty : σ.Ty) (seen : ObservedValue st y) :
    Quiet st (st.addNode name (.ver (.value y)) ty) := by
  refine ⟨addNode_adds st name _ ty, addNode_roots st name _ ty, addNode_names st name _ ty,
    addNode_known st name _ ty, addNode_carried st name _ ty, fun n hn v hk => ?_⟩
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name _ ty hh] at hn
    exact .inl hn
  | false =>
    have grown := hn
    rw [addNode_nodes st name _ ty hh] at grown
    rcases List.mem_cons.1 grown with rfl | old
    · exact .inr ⟨y, (NodeKind.ver.inj hk).symm, seen.mono (addNode_keeps st name _ ty)⟩
    · exact .inl old

/-- What a node asks of the state it is added to: its name is free and no
constant's, what it reads is there, and it is of the kind its form asks. -/
structure NodeOk (st : State σ) (n : SNode σ) : Prop where
  free : st.aliases.lookup n.name = none
  noConst : (σ.constant n.name).isNone = true
  reads : ∀ y ∈ n.reads, st.has y = true
  kind : kindOk st n = true
  named : readNamed n = true

theorem addNode_wf {st : State σ} (w : WF st) {name : String} {k : NodeKind} {ty : σ.Ty}
    (h : st.has name = false → NodeOk st ⟨name, k, ty⟩) : Adds st (st.addNode name k ty) ∧ WF (st.addNode name k ty) := by
  refine ⟨addNode_adds st name k ty, ?_⟩
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name k ty hh]
    exact w
  | false =>
    have ok := h hh
    have hnodes := addNode_nodes st name k ty hh
    have kept := addNode_kept st name k ty
    have hnc : NoConst (st.addNode name k ty) := by
      intro n hn
      rw [hnodes] at hn
      rcases List.mem_cons.1 hn with hn | hn
      · rw [hn]
        exact ok.noConst
      · exact w.noConst n hn
    refine ⟨?_, ?_, hnc, fun f hf => ?_, fun rv hr => ?_, fun n hn => ?_, fun n hn => ?_, fun c hc => ?_, ?_,
      fun a ha => ?_, fun e he => ?_⟩
    · rw [hnodes, List.map_cons]
      refine noRepeat_cons_of ?_ w.nodup
      intro hm
      obtain ⟨n, hn, hne⟩ := List.mem_map.1 hm
      exact has_false_iff.1 hh n hn hne
    · rw [hnodes]
      show (((⟨name, k, ty⟩ : SNode σ).reads.all fun y => st.nodes.any (·.name == y)) && readsOlder st.nodes) = true
      rw [w.older, Bool.and_true, List.all_eq_true]
      intro y hy
      obtain ⟨n, hn, hne⟩ := has_iff.1 (ok.reads y hy)
      exact List.any_eq_true.2 ⟨n, hn, by simp [hne]⟩
    · rw [addNode_facts] at hf
      exact (w.facts f hf).mono kept hnc
    · rw [addNode_roots] at hr
      exact kept.isVer (w.rootsVer rv hr)
    · rw [hnodes] at hn
      rcases List.mem_cons.1 hn with hn | hn
      · rw [hn]
        exact kindOk_mono kept ok.kind
      · exact kindOk_mono kept (w.kinds n hn)
    · rw [hnodes] at hn
      rcases List.mem_cons.1 hn with hn | hn
      · rw [hn]
        exact ok.named
      · exact w.named n hn
    · rw [addNode_carried] at hc
      exact ⟨(w.carried c hc).1, readsValues_mono kept hnc (w.carried c hc).2⟩
    · rw [addNode_known]
      exact w.knownNodup
    · rw [addNode_aliases] at ha
      have hne : a.1 ≠ name := by
        intro he
        have := lookup_ne_none (x := a.1) (b := a.2) st.aliases ha
        rw [he] at this
        exact this ok.free
      rw [has_false_iff]
      intro n hn
      rw [hnodes] at hn
      rcases List.mem_cons.1 hn with hn | hn
      · rw [hn]
        exact fun h' => hne h'.symm
      · exact has_false_iff.1 (w.aliases a ha) n hn
    · rw [addNode_known] at he
      rw [addNode_names]
      exact (w.known e he).mono kept

theorem addNode_isVal {st : State σ} {name : String} {sv : SVal} {ty : σ.Ty}
    (h : st.has name = true → st.isVal name = true) : (st.addNode name (.val sv) ty).isVal name = true := by
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name _ ty hh]
    exact h hh
  | false => exact isVal_iff.2 ⟨_, sv, addNode_node?_self st name _ ty hh, rfl⟩

theorem addNode_has (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).has name = true := by
  cases hh : st.has name with
  | true =>
    rw [addNode_of_has st name _ ty hh]
    exact hh
  | false => exact has_of_node? (addNode_node?_self st name _ ty hh)

/-- A value added is no version. -/
theorem addVal_wf {st : State σ} (w : WF st) {name : String} {v : SVal} {ty : σ.Ty}
    (h : st.has name = false → NodeOk st ⟨name, .val v, ty⟩) : QuietWF st (st.addNode name (.val v) ty) :=
  ⟨addNode_quiet st name v ty, (addNode_wf w h).2⟩

theorem addValue_wf {st : State σ} (w : WF st) {name : String} {sv : SVal} {ty : σ.Ty}
    (h : st.has name = false → NodeOk st ⟨name, .val sv, ty⟩) : QuietWF st (st.addValue name sv ty) := by
  unfold State.addValue
  split
  · exact ⟨Quiet.refl st, w⟩
  · next hh =>
    have hh' : st.has name = false := by simpa using hh
    have h1 := addVal_wf w h
    refine h1.trans (addTypeFacts_wf h1.2 name ty (addNode_isVal fun h2 => ?_)).quiet
    rw [hh'] at h2
    cases h2

theorem addValue_has_name (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    (st.addValue name sv ty).has name = true := by
  have h := addNode_has st name (.val sv) ty
  rw [has_iff] at h ⊢
  rw [addValue_nodes]
  exact h

theorem addValue_isVal {st : State σ} {name : String} {sv : SVal} {ty : σ.Ty}
    (h : st.has name = true → st.isVal name = true) : (st.addValue name sv ty).isVal name = true := by
  have h' := addNode_isVal (sv := sv) (ty := ty) h
  exact (kept_of_nodes (addValue_nodes st name sv ty)).isVal h'

/-! ## Roots, aliases, carried forms and leaving -/

theorem setRoot_wf {st : State σ} (w : WF st) (r : String) {ver : String} (h : st.isVer ver = true) :
    Adds st (st.setRoot r ver) ∧ WF (st.setRoot r ver) := by
  refine ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => h⟩, ?_⟩
  refine w.sameNodes rfl w.facts ?_ w.carried w.knownNodup w.aliases w.known
  intro rv hrv
  have hrv' : rv ∈ (r, ver) :: st.roots.filter (·.1 != r) := hrv
  rcases List.mem_cons.1 hrv' with he | he
  · rw [he]
    exact h
  · exact w.rootsVer rv (List.mem_filter.1 he).1

theorem alias_known (st : State σ) (name x : String) : (st.alias name x).known = st.known := by
  unfold State.alias
  split <;> rfl

theorem alias_names (st : State σ) (name x : String) : (st.alias name x).names = st.names := by
  unfold State.alias
  split <;> rfl

theorem alias_joins (st : State σ) (name x : String) : (st.alias name x).joins = st.joins := by
  unfold State.alias
  split <;> rfl

theorem alias_carried (st : State σ) (name x : String) : (st.alias name x).carried = st.carried := by
  unfold State.alias
  split <;> rfl

theorem alias_wf {st : State σ} (w : WF st) (name x : String) : QuietWF st (st.alias name x) := by
  have hn := alias_nodes st name x
  refine ⟨⟨⟨fun n h => by rw [hn]; exact h, kept_of_nodes hn, fun f h => by rw [alias_facts]; exact h,
    alias_joins st name x, fun c h => by rw [alias_carried]; exact h⟩, alias_roots st name x, alias_names st name x,
    alias_known st name x, alias_carried st name x, fun n h _ _ => .inl (by rw [← hn]; exact h)⟩, ?_⟩
  refine w.sameNodes hn ?_ ?_ ?_ ?_ ?_ ?_
  · rw [alias_facts]; exact w.facts
  · rw [alias_roots]; exact w.rootsVer
  · rw [alias_carried]; exact w.carried
  · rw [alias_known]; exact w.knownNodup
  · intro a ha
    unfold State.alias at ha
    split at ha
    · exact w.aliases a ha
    · next h =>
      rcases List.mem_cons.1 ha with ha | ha
      · rw [ha]
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
        exact h.2
      · exact w.aliases a ha
  · rw [alias_known, alias_names]; exact w.known

/-- The name an alias gives stands for the value. -/
theorem alias_canon {st : State σ} (w : WF st) {name x : String} (hx : st.has x = true) :
    (st.alias name x).canon name = if st.has name then name else x := by
  unfold State.alias
  cases hh : st.has name with
  | true =>
    simp only [Bool.or_true, ↓reduceIte]
    exact w.canon hh
  | false =>
    cases he : name == x with
    | true =>
      rw [← beq_iff_eq.1 he, hh] at hx
      cases hx
    | false =>
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      show (((name, st.canon x) :: st.aliases).lookup name).getD name = x
      rw [w.canon hx]
      simp

theorem carry_wf {st : State σ} (w : WF st) (id : String) {r : Rel} (h : r.stable = true)
    (hr : st.readsValues (.rel r) = true) : Adds st (st.carry id r) ∧ WF (st.carry id r) := by
  unfold State.carry
  split
  · exact ⟨Adds.refl st, w⟩
  · refine ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => List.mem_append_left _ h⟩, ?_⟩
    refine w.sameNodes rfl w.facts w.rootsVer ?_ w.knownNodup w.aliases w.known
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact w.carried c hc
    · rw [List.mem_singleton.1 hc]
      exact ⟨h, hr⟩

/-- A name in scope reads a root that is no known formal's. -/
theorem addName_wf {st : State σ} (w : WF st) (x : String) {root : String}
    (h : ∀ e ∈ st.known, e.1 ≠ root) : WF { st with names := (x, root) :: st.names } := by
  refine w.sameNodes rfl w.facts w.rootsVer w.carried w.knownNodup w.aliases fun e he => ?_
  have k := w.known e he
  refine ⟨?_, k.entry, k.capture, k.typed⟩
  show ((x, root) :: st.names).any (·.2 == e.1) = false
  rw [List.any_cons, k.unnamed, Bool.or_false]
  exact beq_eq_false_iff_ne.2 fun hr => h e he hr.symm

theorem leave_wf {st : State σ} (w : WF st) (root : String) : Adds st (st.leave root) ∧ WF (st.leave root) := by
  refine ⟨⟨fun _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ h => h⟩, ?_⟩
  refine w.sameNodes rfl w.facts ?_ w.carried ?_ w.aliases ?_
  · intro rv h
    exact w.rootsVer rv (List.mem_filter.1 h).1
  · rw [noRepeat_iff]
    exact (noRepeat_iff.1 w.knownNodup).sublist
      ((List.filter_sublist (p := fun (e : String × FormalReads) => e.1 != root)).map _)
  · intro e he
    have k := w.known e (List.mem_filter.1 he).1
    refine ⟨?_, k.entry, k.capture, k.typed⟩
    rw [List.any_eq_false]
    intro p hp hpe
    exact (List.any_eq_false.1 k.unnamed) p (List.mem_filter.1 hp).1 hpe

/-! ## The names a transfer makes -/

/-- A text with a space that does not begin with `v `. -/
def Plain (l : List Char) : Prop := ' ' ∈ l ∧ ¬ ['v', ' '] <+: l

theorem Plain.append {l : List Char} (h : Plain l) (s : List Char) : Plain (l ++ s) := by
  refine ⟨List.mem_append_left _ h.1, fun hp => ?_⟩
  obtain ⟨t, ht⟩ := hp
  obtain ⟨h1, h2⟩ := h
  cases l with
  | nil => simp at h1
  | cons a l =>
    cases l with
    | nil =>
      rw [List.mem_singleton] at h1
      subst h1
      simp at ht
    | cons b l =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      exact h2 ⟨l, by simp [← ht.1, ← ht.2.1]⟩

theorem plain_pre {pre : String} (h : Plain pre.toList) (name : String) : Plain (pre ++ name).toList := by
  rw [String.toList_append]
  exact h.append _

theorem plain_unused (st : State σ) {base : String} (extra : List String) (h : Plain base.toList) :
    Plain (st.unused base extra).toList := by
  obtain ⟨s, hs⟩ := go_prefix (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) ((extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)).length + 1) base
  have h1 : (st.unused base extra).toList = base.toList ++ s := hs
  rw [h1]
  exact h.append s

theorem noConst_of_space (hl : StateLaws σ) {x : String} (h : ' ' ∈ x.toList) : (σ.constant x).isNone = true := by
  cases hc : σ.constant x with
  | none => rfl
  | some _ => exact absurd (by decide : ' ' ∈ [' ', '#', '?', '^', '&']) (hl.const_names x (by rw [hc]; rfl) ' ' h)

theorem not_v_of_plain {x : String} (h : Plain x.toList) : x.startsWith "v " = false := by
  cases hs : x.startsWith "v " with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff, show "v ".toList = ['v', ' '] by decide] at hs
    exact absurd hs h.2

theorem readNamed_of_not_v {n : SNode σ} (h : n.name.startsWith "v " = false) : readNamed n = true := by
  simp [readNamed, h]

/-- A node of a name the state chooses asks only what its form asks. -/
theorem nodeOk_unused (hl : StateLaws σ) (st : State σ) {base : String} (extra : List String)
    (h : Plain base.toList) {k : NodeKind} {ty : σ.Ty}
    (hr : ∀ y ∈ (⟨st.unused base extra, k, ty⟩ : SNode σ).reads, st.has y = true)
    (hk : kindOk st ⟨st.unused base extra, k, ty⟩ = true) : NodeOk st ⟨st.unused base extra, k, ty⟩ := by
  have hp := plain_unused st extra h
  exact ⟨(unused_apart st base extra).2.2, noConst_of_space hl hp.1, hr, hk,
    readNamed_of_not_v (not_v_of_plain hp)⟩

end Extend
end StateProof
end Kernel
