module

public import Whitefoot.StateProof.ComparedCalls

/-!
# Comparing a selected implementation under a formal boundary

The parameters of the formal are used as one common argument vector
for both declarations. This renames parameter roots and positions by
ordinal using the ordinary EFF-5 substitution, including both ends of a
range. The same check on the actual operands handles the caller's paths
and the positions the contract keeps or widens.
-/

@[expose] public section


namespace Kernel.StateProof.SuppliedComparison

open ComparedCalls

variable {T K P : Type} [TypeSys T] [ContractReads K]

/-- A covering effect must belong to the same operand even when two
operands happen to be the same place. A write must cover a write. -/
def covers (actual formal : CallEffect) : Bool :=
  actual.arg == formal.arg && (!actual.access.write || formal.access.write) &&
    actual.access.path.root == formal.access.path.root &&
    formal.access.path.steps.isPrefixOf actual.access.path.steps

/-- Row reads may use a formal write. Only proof reads may also use a
formal footprint. Captured lengths are handled by EFF-5's footprint. -/
def coveredAt (actual formal : Boundary T K) (args : List CallArg) : Bool :=
  let row := formal.substRow args
  (actual.substRow args).all (fun e => row.any (covers e)) &&
    (footprint actual args).all (fun e => (row ++ footprint formal args).any (covers e))

def agrees [DecidableEq T] (actual formal : Boundary T K) (args : List CallArg) : Bool :=
  decide (actual.params.map (fun p => (p.mode, p.type)) = formal.params.map (fun p => (p.mode, p.type))) &&
    decide (actual.results = formal.results) && coveredAt actual formal (selfArgs formal) &&
    coveredAt actual formal args

variable {actual formal : Boundary T K} {site : CallSite} {args : List CallArg}

theorem covered [DecidableEq T] (h : agrees actual formal args = true) :
    (∀ e ∈ actual.substRow args, ∃ f ∈ formal.substRow args, covers e f = true) ∧
    (∀ e ∈ footprint actual args, ∃ f ∈ formal.substRow args ++ footprint formal args, covers e f = true) := by
  have both := Bool.and_eq_true_iff.mp (show coveredAt actual formal args = true from
    (Bool.and_eq_true_iff.mp h).2)
  exact ⟨fun e he => List.any_eq_true.mp (List.all_eq_true.mp both.1 e he),
    fun e he => List.any_eq_true.mp (List.all_eq_true.mp both.2 e he)⟩

/-- Check the execution name separately from the declaration that supplied
the operands. Even a different implementation with an identical row fails
the first comparison. -/
def matchesAt [DecidableEq T] (prog : Prog T K) (target : String) (call : CallSite) : Bool :=
  call.targetName == target &&
    match boundaryOf prog target, boundaryOf prog call.callee with
    | some a, some b => agrees a b call.args
    | _, _ => false

/-- Substitution preserves the argument ordinal, even if several arguments
denote the same place. Only the formal write may have a shorter path. -/
theorem writes_at [DecidableEq T] {prog : Prog T K} {target : String}
    (ok : matchesAt prog target site = true) :
    site.targetName = target ∧ ∃ a b, boundaryOf prog target = some a ∧
      boundaryOf prog site.callee = some b ∧
      ∀ e ∈ a.substRow site.args, e.access.write = true →
        ∃ f ∈ b.substRow site.args, f.arg = e.arg ∧ f.access.write = true ∧
          f.access.path.root = e.access.path.root ∧
          f.access.path.steps.isPrefixOf e.access.path.steps = true := by
  unfold matchesAt at ok
  obtain ⟨name, check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq name, ?_⟩
  cases ha : boundaryOf prog target with
  | none => simp [ha] at check
  | some a =>
    cases hb : boundaryOf prog site.callee with
    | none => simp [ha, hb] at check
    | some b =>
      rw [ha, hb] at check
      change agrees a b site.args = true at check
      refine ⟨a, b, rfl, rfl, fun e he write => ?_⟩
      obtain ⟨f, hf, cov⟩ := (covered check).1 e he
      simp only [covers, write, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at cov
      exact ⟨f, hf, cov.1.1.1.symm, cov.1.1.2, cov.1.2.symm, cov.2⟩

/-- The evidence for one actual effect, relative to the caller's formal
declaration. An effect of the row is never turned into a clause read. -/
structure FromEffect (actual formal : Boundary T K) (args : List CallArg) (a : ComparedPart)
    (e f : CallEffect) : Prop where
  arg : actual.params.findIdx? (·.name == a.argument) = some e.arg
  row : a.contractRead = false → e ∈ actual.substRow args ∧ f ∈ formal.substRow args ∧
    ∃ d ss, a.declared = some d ∧ e.declared = some ss ∧ writtenAs d ss = true
  clause : a.contractRead = true → (e ∈ actual.substRow args ∨ e ∈ footprint actual args) ∧ f ∈ formal.substRow args ++ footprint formal args
  write : a.writes = true → e.access.write = true
  cover : covers e f = true

variable {a b : ComparedPart} {e f g k : CallEffect}

theorem FromEffect.ordinal (h : FromEffect actual formal args a e f) :
    actual.params.findIdx? (·.name == a.argument) = some f.arg := by
  have eq : e.arg = f.arg := eq_of_beq (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.cover).1).1).1
  rw [h.arg, eq]

theorem FromEffect.in_row (h : FromEffect actual formal args a e f) (w : a.writes = true) :
    f ∈ callAccesses formal args := by
  cases c : a.contractRead with
  | false => exact List.mem_append_left _ (h.row c).2.1
  | true =>
    rcases List.mem_append.mp (h.clause c).2 with row | foot
    · exact List.mem_append_left _ row
    · have cov := h.cover
      simp [covers, h.write w, footprint_reads foot] at cov

theorem FromEffect.member (h : FromEffect actual formal args a e f) :
    f ∈ callAccesses formal args ∨ f ∈ footprint formal args := by
  cases c : a.contractRead with
  | false => exact .inl (List.mem_append_left _ (h.row c).2.1)
  | true => exact (List.mem_append.mp (h.clause c).2).imp_left (List.mem_append_left _)

def Pair (formal : Boundary T K) (site : CallSite) (f k : CallEffect) : Prop :=
  let pairs := comparedPairs (callAccesses formal site.args) (footprint formal site.args) (keySetReads site)
  (f, k) ∈ pairs ∨ (k, f) ∈ pairs

/-- Across arguments, the caller necessarily compared the covering
effects. The two argument names used here are both the actual's. -/
theorem cross (ha : FromEffect actual formal site.args a e f) (hb : FromEffect actual formal site.args b g k)
    (different : a.argument ≠ b.argument) (w : a.writes = true ∨ b.writes = true) : Pair formal site f k := by
  have ne : f.arg ≠ k.arg := by
    intro eq
    obtain ⟨_, x, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ha.ordinal
    obtain ⟨_, y, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hb.ordinal
    have x := eq_of_beq x
    simp only [eq] at x
    exact different (x.symm.trans (eq_of_beq y))
  rcases w with wa | wb
  · rcases hb.member with row | read
    · exact own_compared (ha.in_row wa) row (.inl ne)
    · exact .inr (feet_compared read (ha.in_row wa) ne)
  · rcases ha.member with row | read
    · exact own_compared row (hb.in_row wb) (.inl ne)
    · exact .inl (feet_compared read (hb.in_row wb) ne.symm)

/-- When two paths collapse under one formal write, the actual layout
can still distinguish them. The divergent components are physical
offsets. No inequality on logical indices alone suffices. -/
def DifferentBranches (a b : ComparedPart) : Prop :=
  ∃ p pre u v xs ys, Branch p pre u xs a ∧ Branch p pre v ys b ∧ u ≠ v

/-- In insert_at the filled slots and next can both be covered by
one write. The existence of next bounds both logical offsets by the
capacity, exactly the domain of the slot law in LawfulCells. -/
theorem filled_next {p : Place} {slot : Nat → Nat} {n c i j : Nat} {xs ys : Path}
    (inj : ∀ x y, x < c → y < c → slot x = slot y → x = y)
    (filled : i ∈ (partOffsets .filled n c).map slot)
    (next : j ∈ (partOffsets .next n c).map slot)
    (left : Branch p [Layout.slots] i xs a) (right : Branch p [Layout.slots] j ys b) :
    DifferentBranches a b := by
  refine ⟨p, [Layout.slots], i, j, xs, ys, left, right, ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp filled
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp next
  obtain ⟨rfl, lt⟩ := mem_partOffsets_next.mp hy
  have before := mem_partOffsets_filled.mp hx
  exact fun eq => (Nat.ne_of_lt before) (inj _ _ (Nat.lt_trans before lt) lt eq)

variable [DecidableEq T] {r : Realization T P} {m : Machine P} {fr : Frame P}
  {fn : String} {i : Nat} {passed : List (String × Held)}

/-- The actual effect responsible for a part, before looking up its
cover in the formal. A clause may use either kind of formal cover. -/
structure Origin (actual : Boundary T K) (args : List CallArg) (a : ComparedPart) (e : CallEffect) : Prop where
  arg : actual.params.findIdx? (·.name == a.argument) = some e.arg
  row : a.contractRead = false → e ∈ actual.substRow args ∧
    ∃ d ss, a.declared = some d ∧ e.declared = some ss ∧ writtenAs d ss = true
  clause : a.contractRead = true → e ∈ actual.substRow args ∨ e ∈ footprint actual args
  write : a.writes = true → e.access.write = true

theorem lift_effect (agree : agrees actual formal args = true) (origin : Origin actual args a e) :
    ∃ f, FromEffect actual formal args a e f := by
  cases c : a.contractRead with
  | false =>
    obtain ⟨row, steps⟩ := origin.row c
    obtain ⟨f, hf, cov⟩ := (covered agree).1 e row
    exact ⟨f, origin.arg, fun _ => ⟨row, hf, steps⟩, (fun h => by cases c.symm.trans h), origin.write, cov⟩
  | true =>
    have foot := origin.clause c
    have lift : ∃ f ∈ formal.substRow args ++ footprint formal args, covers e f = true := by
      rcases foot with row | read
      · obtain ⟨f, hf, cov⟩ := (covered agree).1 e row
        exact ⟨f, List.mem_append_left _ hf, cov⟩
      · exact (covered agree).2 e read
    obtain ⟨f, hf, cov⟩ := lift
    exact ⟨f, origin.arg, (fun h => by cases c.symm.trans h), fun _ => ⟨foot, hf⟩, origin.write, cov⟩

/-- Transfer the caller's comparison to the actual's observations.
The two obligations after interpreting the actual paths concern single
selections and the layout of pairs not compared by the formal. -/
theorem transfer [PointReading P] (judged : ArgumentsApart r m fr fn i site formal passed)
    (agree : agrees actual formal site.args = true) {parts : List ComparedPart}
    (origins : ∀ a ∈ parts, a.descriptor = false → ∃ e, Origin actual site.args a e ∧
      Selection r m fr fn i a e ∧ ∀ f, FromEffect actual formal site.args a e f → Selection r m fr fn i a f)
    (inside : ∀ a ∈ parts, ∀ b ∈ parts, a.argument = b.argument →
      a.descriptor = false → b.descriptor = false → a.contractRead = false → b.contractRead = false →
      (a.writes = true ∨ b.writes = true) →
      (a.declared.any fun x => b.declared.any fun y => overlapAtEveryPosition x.declared y.declared) = false →
      ∀ e f g k, FromEffect actual formal site.args a e f → FromEffect actual formal site.args b g k →
      Pair formal site f k ∨ DifferentBranches a b) :
    ComparedPart.separated parts = true := by
  apply separated_of
  intro a ha b hb
  unfold ComparedPart.compatible
  split
  · rfl
  rename_i wr
  split
  · rfl
  rename_i desc
  split
  · rfl
  rename_i exemption
  have noExemption := exemption
  have w : a.writes = true ∨ b.writes = true := by
    cases wa : a.writes with
    | true => exact .inl rfl
    | false =>
      cases wb : b.writes with
      | true => exact .inr rfl
      | false => rw [wa, wb] at wr; exact absurd rfl wr
  have nd : a.descriptor = false ∧ b.descriptor = false := by simpa using desc
  obtain ⟨e, he, _, sa⟩ := origins a ha nd.1
  obtain ⟨g, hg, _, sb⟩ := origins b hb nd.2
  obtain ⟨f, hf⟩ := lift_effect agree he
  obtain ⟨k, hk⟩ := lift_effect agree hg
  by_cases same : a.argument = b.argument
  · simp [same] at exemption
    rcases inside a ha b hb same nd.1 nd.2 exemption.1.1 exemption.1.2 w exemption.2 e f g k hf hk with
      pair | ⟨p, pre, u, v, xs, ys, left, right, ne⟩
    · exact selected_apart judged.toComparedPathsApart (sa f hf) (sb k hk) pair w
    · have result := window_compatible left right ne
      unfold ComparedPart.compatible at result
      rw [ite_eq_right wr, ite_eq_right desc, ite_eq_right noExemption] at result
      exact result
  · exact selected_apart judged.toComparedPathsApart (sa f hf) (sb k hk) (cross hf hk same w) w

end Kernel.StateProof.SuppliedComparison
