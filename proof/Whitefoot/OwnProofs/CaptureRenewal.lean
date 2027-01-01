module

public import Whitefoot.OwnProofs.CapturePass
public import Whitefoot.OwnProofs.HandlePaths

/-! # Updating formation and header positions without changing earlier captures -/

@[expose] public section


namespace Kernel.CaptureFresh

open CaptureTransport

variable {Ty : Type} {b : Body Ty} {k : Nat}

/-- The node order, the symbols actually written in formation operands, and
the roots and steps of the places references are formed of. Only the loop
analysis itself can mint a header symbol, and no source place names a
parameter's entry copy. A place in a frozen value has a captured handle to
carry as well, which these proofs do not follow. -/
def sourceShape (b : Body Ty) : Bool :=
  b.edgesFormed && (List.range b.nodes.length).all fun j =>
    let node := (b.nodes[j]?).getD {}
    node.evs.all fun e => e.boundRefs.isEmpty ||
      ((operands e).all fun
        | .at _ => true
        | .header .. => false) &&
      e.places.all fun p => !p.steps.any StepR.isContent &&
        match p.root with
        | .refParam _ => false
        | _ => true

theorem ordered (ok : sourceShape b = true) : Continuing.Ordered b := by
  intro h j hj
  obtain ⟨mem, hit⟩ := List.mem_filter.mp hj
  have check := List.all_eq_true.mp (show b.edgesFormed = true from (Bool.and_eq_true_iff.mp ok).1) j mem
  cases hn : b.nodes[j]? with
  | none => simp [hn] at hit
  | some n =>
    have hb : n.back = some h := by simpa [hn] using hit
    rw [hn] at check
    simpa [hb] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2

theorem header_origin (ok : sourceShape b = true) (g : String) (r : SRoot) (path : List StepTag) (e : Nat) :
    Origin b (.header k g r path e) k := by
  refine ⟨ordered ok, ?_, ?_⟩
  · intro j lt a t p n eq
    exact (Nat.ne_of_lt lt) (Sym.header.inj eq).1.symm
  intro j _ node hn ev he x hx mem
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  rw [hn] at check
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check ev he) with empty | clean
  · have : ev.boundRefs = [] := by simpa using empty
    simp [this] at hx
  · exact Bool.noConfusion (List.all_eq_true.mp (Bool.and_eq_true_iff.mp clean).1 _ mem)

def freshAt (b : Body Ty) (k n : Nat) : Bool :=
  (List.range k).all fun j => ((b.nodes[j]?).getD {}).evs.all fun e =>
    e.boundRefs.isEmpty || !(operands e).contains (.at n)

theorem occurrence_origin (ok : sourceShape b = true) {n : Nat} (fresh : freshAt b k n = true) :
    Origin b (.at n) k := by
  refine ⟨ordered ok, fun _ _ _ _ _ _ => by nofun, ?_⟩
  intro j lt node hn ev he x hx mem
  have check := List.all_eq_true.mp fresh j (List.mem_range.mpr lt)
  rw [hn] at check
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check ev he) with empty | absent
  · have : ev.boundRefs = [] := by simpa using empty
    simp [this] at hx
  · simp [mem] at absent

/-- Recorded operand values for one occurrence have to agree, including
when more than one operation in a formation uses that occurrence. -/
def compatible (b : Body Ty) (k : Nat) (reads : List (Nat × Nat)) : Bool :=
  reads.all fun pair => freshAt b k pair.1 && reads.lookup pair.1 == some pair.2

/-- Repeated reads of the written occurrence may contribute multiple
records. The value at the first lookup is the same as at every such cut. -/
theorem compatible_of_reads {reads : List (Nat × Nat)}
    (fresh : ∀ n v, (n, v) ∈ reads → freshAt b k n = true)
    (same : ∀ n v w, (n, v) ∈ reads → (n, w) ∈ reads → v = w) :
    compatible b k reads = true := by
  apply List.all_eq_true.mpr
  rintro ⟨n, v⟩ member
  refine Bool.and_eq_true_iff.mpr ⟨fresh n v member, beq_iff_eq.mpr ?_⟩
  have lookup (xs : List (Nat × Nat)) (included : xs ⊆ reads) (present : (n, v) ∈ xs) :
      xs.lookup n = some v := by
    induction xs with
    | nil => simp at present
    | cons pair rest ih =>
      obtain ⟨key, value⟩ := pair
      rw [List.lookup_cons]
      by_cases eq : n = key
      · subst key
        have values := same n value v (included List.mem_cons_self) (included present)
        simp [values]
      · rw [beq_eq_false_iff_ne.mpr eq]
        apply ih (fun _ m => included (List.mem_cons_of_mem _ m))
        rcases List.mem_cons.mp present with hit | tail
        · exact (eq (congrArg Prod.fst hit)).elim
        · exact tail
  exact lookup reads (fun _ m => m) member

def renew (k : Nat) (picked : String → Option (Loc Ty)) (reads : List (Nat × Nat))
    (old : Valuation) : Valuation
  | .at n => (reads.lookup n).getD (old (.at n))
  | .header j g r p e => combine k picked old (.header j g r p e)

theorem formed {reads : List (Nat × Nat)} (ok : compatible b k reads = true)
    (picked : String → Option (Loc Ty)) (old : Valuation) {n v : Nat} (mem : (n, v) ∈ reads) :
    renew k picked reads old (.at n) = v := by
  have eq : reads.lookup n = some v := by
    simpa using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).2
  simp [renew, eq]

/-- Every value of a renewal is an earlier value or an integer just read. -/
def Draws (reads : List (Nat × Nat)) (old next : Valuation) : Prop :=
  ∀ i, (∃ k, next i = old k) ∨ ∃ p ∈ reads, next i = p.2

theorem Draws.same (reads : List (Nat × Nat)) (old : Valuation) : Draws reads old old :=
  fun i => .inl ⟨i, rfl⟩

theorem Draws.holds {reads : List (Nat × Nat)} {old next : Valuation} (draws : Draws reads old next)
    {small : Nat → Prop} (now : ∀ p ∈ reads, small p.2) (before : ∀ i, small (old i)) : ∀ i, small (next i) := by
  intro i
  rcases draws i with ⟨k, eq⟩ | ⟨p, mem, eq⟩
  · exact eq ▸ before k
  · exact eq ▸ now p mem

theorem lookup_read {n v : Nat} : ∀ {reads : List (Nat × Nat)}, reads.lookup n = some v → (n, v) ∈ reads
  | [], found => by cases found
  | (m, w) :: rest, found => by
    rw [List.lookup_cons] at found
    split at found
    · next eq =>
      cases found
      rw [beq_iff_eq.mp eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_read found)

theorem renew_draws (k : Nat) (picked : String → Option (Loc Ty)) (reads : List (Nat × Nat)) (old : Valuation) :
    Draws reads old (renew k picked reads old) := by
  intro i
  cases i with
  | «at» n =>
    show (∃ k, (reads.lookup n).getD (old (.at n)) = old k) ∨ ∃ p ∈ reads, (reads.lookup n).getD (old (.at n)) = p.2
    cases found : reads.lookup n with
    | none => exact .inl ⟨.at n, rfl⟩
    | some v => exact .inr ⟨(n, v), lookup_read found, rfl⟩
  | header j g r p e =>
    refine .inl ?_
    have source : ∀ x, combine k picked old (.header j g r p e) = x → ∃ i, x = old i := by
      intro x eq
      simp only [combine, Joins.headerVal] at eq
      repeat' split at eq
      all_goals exact ⟨_, eq.symm⟩
    exact source _ rfl

/-- The values of a node come from the positions of one incoming path for each
reference and from the integers read there. -/
def Renews (b : Body Ty) (k : Nat) (reads : List (Nat × Nat)) (old next : Valuation) : Prop :=
  sourceShape b = true ∧ compatible b k reads = true ∧
    ∃ picked : String → Option (Loc Ty), next = renew k picked reads old

theorem Renews.draws {reads : List (Nat × Nat)} {old next : Valuation} (h : Renews b k reads old next) :
    Draws reads old next := by
  obtain ⟨_, _, picked, rfl⟩ := h
  exact renew_draws k picked reads old

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- Forming a reference starts from a place the event names and adds no step
into a frozen value. -/
theorem direct_place (ok : sourceShape b = true) {j : Nat} {node : Node Ty} (hn : b.nodes[j]? = some node)
    {e : Ev Ty} (he : e ∈ node.evs) {c : Ctx Ty} {x : String} (bound : x ∈ e.boundRefs) {p : RPlace Ty}
    (formed : e.formedPlace c x = some p) :
    .content ∉ p.steps ∧ ∀ name, p.root ≠ .refParam name := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  rw [hn] at check
  have from_ : ∃ q ss, q ∈ e.places ∧ p = q.extend ss ∧ .content ∉ ss := by
    cases e with
    | formRef r q =>
      simp only [Ev.formedPlace] at formed
      split at formed
      · cases formed
        exact ⟨p, [], List.mem_cons_self, by simp [RPlace.extend], List.not_mem_nil⟩
      · cases formed
    | formEntries r m keys i =>
      simp only [Ev.formedPlace] at formed
      split at formed
      · cases formed
        exact ⟨m, [.keys i], List.mem_cons_self, rfl, by simp⟩
      · cases formed
    | formRange r q lo hi =>
      simp only [Ev.formedPlace] at formed
      split at formed
      · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp formed
        exact ⟨q, [.range t lo hi], List.mem_cons_self, rfl, by simp⟩
      · cases formed
    | selectRef q v bs =>
      simp only [Ev.formedPlace] at formed
      obtain ⟨⟨_, i⟩, _, rfl⟩ := Option.map_eq_some_iff.mp formed
      exact ⟨q, [.payload v i], List.mem_cons_self, rfl, by simp⟩
    | _ => simp [Ev.formedPlace] at formed
  obtain ⟨q, ss, named, rfl, plain⟩ := from_
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check e he) with empty | clean
  · have : e.boundRefs = [] := by simpa using empty
    simp [this] at bound
  obtain ⟨steps, root⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp clean).2 q named)
  refine ⟨fun mem => ?_, fun name eq => ?_⟩
  · rcases List.mem_append.mp mem with inside | added
    · rw [List.any_eq_true.mpr ⟨_, inside, rfl⟩] at steps
      cases steps
    · exact plain added
  · have eq : q.root = .refParam name := eq
    rw [eq] at root
    cases root

/-- No location a reference may name at a node of the body lies in a frozen
value. `sourceShape` refuses the places that would lead into one, and this
checks the settled states themselves. -/
def ordinaryTargets (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) : Bool :=
  (analyzeBody tc pr b).pass.ins.all fun
    | some a => a.holders.all fun h => h.targets.all fun l => !l.throughContent
    | none => true

theorem ordinary_at {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ok : ordinaryTargets tc pr b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a)) :
    ∀ h ∈ a.holders, ∀ l ∈ h.targets, l.handlePart = none := by
  intro h hh l hl
  have one := List.all_eq_true.mp ok (some a) (List.mem_of_getElem? ha)
  have out := List.all_eq_true.mp (List.all_eq_true.mp one h hh) l hl
  cases e : l.handlePart with
  | none => rfl
  | some m =>
    rw [Joins.handle_content e] at out
    cases out

/-- What `HeaderLayouts` asks of a rebound holder's typed storage. -/
def HolderLayouts (tc : TypeCells Ty) (rb : List String) (a : AState Ty) (v : Valuation)
    (s : Store) (rt : Root → Option Ty) (act : ActId) : Prop :=
  ∀ g ∈ a.holders, g.invalid = none → g.name ∈ rb →
    (∃ w, holderLocated tc w s rt act g = true) → holderLocated tc v s rt act g = true

/-- Where no location enters a frozen value, there is no handle to carry. -/
theorem recorded_ordinary {tc : TypeCells Ty} {v : Valuation} {s : Store} {rt : Root → Option Ty}
    {act : ActId} {g : Holder Ty} (plain : ∀ l ∈ g.targets, l.handlePart = none) :
    recordedCarried tc b v s rt act g := by
  intro held _ q _ _ ⟨w, l, hl, k, hk, _⟩
  rw [plain l hl] at hk
  cases hk

/-- References outside every frozen value need no more than `HolderLayouts`. -/
theorem HolderLayouts.full {tc : TypeCells Ty} {rb : List String} {a : AState Ty} {v : Valuation}
    {s : Store} {rt : Root → Option Ty} {act : ActId} (layouts : HolderLayouts tc rb a v s rt act)
    (plain : ∀ g ∈ a.holders, ∀ l ∈ g.targets, l.handlePart = none)
    (outside : ∀ g ∈ a.holders, g.invalid = none → ∀ held, s.root? (.binding act g.name) = some held →
      held.intoFrozen = false) : HeaderLayouts tc b rb a v s rt act := by
  intro g mem valid rebound
  refine ⟨fun _ => layouts g mem valid rebound, fun _ => ?_, recorded_ordinary (plain g mem)⟩
  rintro ⟨w, joint⟩
  unfold holderWithHandle at joint
  cases stored : s.root? (.binding act g.name) with
  | none =>
    rw [stored] at joint
    cases joint
  | some held =>
    rw [stored] at joint
    have inside := (Bool.and_eq_true_iff.mp (show (held.intoFrozen && _) = true from joint)).1
    rw [outside g mem valid held stored] at inside
    cases inside

theorem ordinary_kept {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ok : sourceShape b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {reads : List (Nat × Nat)} (comp : compatible b k reads = true)
    (picked : String → Option (Loc Ty)) (old : Valuation)
    {g : Holder Ty} (hg : g ∈ a.holders) {n : Nat} (absent : Clean (.at n) g → False) :
    renew k picked reads old (.at n) = old (.at n) := by
  by_cases fresh : freshAt b k n = true
  · exact False.elim (absent (at_input (occurrence_origin ok fresh) ha hg (.inl (fun _ _ _ _ => by nofun))))
  have none : reads.lookup n = none := by
    have all : ∀ p ∈ reads, n ≠ p.1 := by
      intro p hp eq
      apply fresh
      rw [eq]
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp comp p hp)).1
    clear comp
    induction reads with
    | nil => rfl
    | cons p xs ih =>
      rw [List.lookup_cons]
      have ne := all p List.mem_cons_self
      rw [beq_eq_false_iff_ne.mpr ne]
      exact ih (fun q mem => all q (List.mem_cons_of_mem _ mem))
  simp [renew, none]

/-- Resumption reads ordinary operands at the waiting point. No loop
conversion takes place, so even rebound holders keep every position. -/
theorem resumed {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ok : sourceShape b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {reads : List (Nat × Nat)} (comp : compatible b k reads = true) (old : Valuation)
    {g : Holder Ty} (hg : g ∈ a.holders) {l : Loc Ty} (hl : l ∈ g.targets)
    (i : Sym) (hi : i ∈ l.syms) :
    renew k (fun _ => (none : Option (Loc Ty))) reads old i = old i := by
  cases i with
  | «at» n => exact ordinary_kept ok ha comp (fun _ => none) old hg (fun clean => clean.targets l hl hi)
  | header j y r path e =>
    exact unchanged k (fun _ => (none : Option (Loc Ty))) old
      (.header j y r path e) (fun _ _ hit => by cases hit)

theorem preserves {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    (ok : sourceShape b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {reads : List (Nat × Nat)} (comp : compatible b k reads = true)
    (picked : String → Option (Loc Ty)) (old : Valuation)
    {g : Holder Ty} (hg : g ∈ a.holders) (fixed : g.name ∉ reboundAt b k) :
    let v := renew k picked reads old
    (∀ l ∈ g.targets, ∀ i ∈ l.syms, v i = old i) ∧
      ∀ d ∈ g.dependencies, ∀ i ∈ d.selector.syms, i.keyed = false → v i = old i := by
  have same (i : Sym) (absent : Clean i g → False) : renew k picked reads old i = old i := by
    cases i with
    | «at» n =>
      exact ordinary_kept ok ha comp picked old hg absent
    | header j y r path e =>
      by_cases eq : j = k
      · subst j
        exact False.elim (absent (at_input (header_origin ok y r path e) ha hg (.inr fixed)))
      · simp [renew, combine, eq]
  exact ⟨fun l hl i hi => same i (fun clean => clean.targets l hl hi),
    fun d hd i hi _ => same i (fun clean => clean.selectors d hd hi)⟩

/-- A delivered path is chosen before conversion, with its own typed
selection. Neither selection nor storage typing singles out the path. -/
def Delivered (tc : TypeCells Ty) (k : Nat) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (old : Valuation) (picked : String → Option (Loc Ty)) (x : Holder Ty) : Prop :=
  ∃ l y held ts, picked x.name = some l ∧ s.root? (.binding act x.name) = some held ∧
    held.targets = some ts ∧ Joins.Resolved l ∧ locHolds tc old s act l ts held.base = true ∧
    l.knownTyped tc old s rt act = true ∧ l.atHeader k x.name ∈ y.targets ∧ Joins.Retains k y x

theorem carried {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {a : AState Ty}
    {s : Store} {rt : Root → Option Ty} {act : ActId} {old : Valuation}
    (ok : sourceShape b = true) (ha : (analyzeBody tc pr b).pass.ins[k]? = some (some a))
    {reads : List (Nat × Nat)} (comp : compatible b k reads = true)
    {picked : String → Option (Loc Ty)}
    (paths : ∀ x ∈ a.holders, x.invalid = none → x.name ∈ reboundAt b k → Delivered tc k s rt act old picked x) :
    let v := renew k picked reads old
    CapturesCarried tc (reboundAt b k) a old v s act ∧ HolderLayouts tc (reboundAt b k) a v s rt act := by
  let v := renew k picked reads old
  have located (x : Holder Ty) (hx : x ∈ a.holders) (valid : x.invalid = none) (rb : x.name ∈ reboundAt b k) :
      holderSelected tc v s act x = true ∧ holderLocated tc v s rt act x = true := by
    obtain ⟨l, y, held, ts, hit, seen, places, path, holds, typed, mem, keep⟩ := paths x hx valid rb
    obtain ⟨_, _, _, _, _, _, _, _, result⟩ := together (v := v) (picked := picked)
      (fun _ _ _ _ => rfl) hit seen places path holds typed mem keep
    exact result
  exact ⟨fun x hx hv => ⟨fun rb _ => (located x hx hv rb).1, preserves ok ha comp picked old hx⟩,
    fun x hx hv rb _ => (located x hx hv rb).2⟩

end Kernel.CaptureFresh
