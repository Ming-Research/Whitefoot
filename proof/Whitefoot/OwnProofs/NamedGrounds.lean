module

public import Whitefoot.OwnProofs.NamedSelections
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.ViewsProof.Grounds
public import Whitefoot.ViewsProof.Typed

/-! # Grounds of a separation answer at a member's source store

An entry path may be shorter than an operand, or absent from this row.
The caller supplies evidence for the entry itself in either case.
-/

@[expose] public section


namespace Kernel.MemberSelections

variable {T : Type} {g : Root → Root} {ok : Held → Prop} {s t : Store}
  {tc : TypeCells T} {v : Valuation} {base : ActId} {p q : RPlace T}

def separated (x y : Sel) : Bool :=
  (x.reach.all fun a => y.reach.all fun b => !a.clashes b) &&
  (x.reach.all fun a => !(y.base?.any a.strikes)) &&
  (y.reach.all fun b => !(x.base?.any b.strikes))

def clear (x : Sel) (root : Option Sel) (steps : List (StepR T)) : Bool :=
  match root, steps with
  | some (.elems _ es), .measure _ :: _ =>
    x.reach.all fun w => es.all fun z => !machineRel.properPrefix w z
  | _, _ => true

theorem separatedNamed (names : RootMap g) (inj : ∀ a b, g a = g b → a = b) (x y : Sel) :
    separated (renamed g x) (renamed g y) = separated x y := by
  have keep (z : Sel) (a : Place) :
      (renamed g z).base?.any (a.renamed g).strikes = z.base?.any a.strikes := by
    cases z with
    | one => rfl
    | elems b _ => simp [Sel.base?, renamed, Place.strikes, Place.covers_renamed inj, frozenRoot names]
  simp only [separated, reach, List.all_map, Function.comp_def, Place.clashes, Place.overlaps_renamed inj, frozenRoot names, keep]

theorem clearNamed (inj : ∀ a b, g a = g b → a = b) (x : Sel) (r : Option Sel) (steps : List (StepR T)) :
    clear (renamed g x) (r.map (renamed g)) steps = clear x r steps := by
  cases r with
  | none => rfl
  | some z =>
    cases z with
    | one => rfl
    | elems b es =>
      cases steps with
      | nil => rfl
      | cons a rest =>
        cases a <;> first | rfl | skip
        have same (w z : Place) :
            machineRel.properPrefix (w.renamed g) (z.renamed g) = machineRel.properPrefix w z := by
          simp only [machineRel, Place.renamed, beq_names inj]
        change ((renamed g x).reach.all fun w => (es.map (Place.renamed g)).all fun z =>
          !machineRel.properPrefix w z) = (x.reach.all fun w => es.all fun z => !machineRel.properPrefix w z)
        simp only [reach, List.all_map, Function.comp_def, same]

def Compared (tc : TypeCells T) (v : Valuation) (t : Store) (base : ActId) (p q : RPlace T) : Prop :=
  ∃ x y, concretize tc v t base p = some x ∧ concretize tc v t base q = some y ∧
    separated x y = true ∧ clear x (rootSel t base q.root) q.steps = true ∧
    clear y (rootSel t base p.root) p.steps = true

theorem compared (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    {locate : String → ActId} (eq : ∀ n, g (.binding (locate n) n) = .binding base n)
    {x y : Sel} (left : concretize tc v s (rootAct locate base p.root) p = some x)
    (right : concretize tc v s (rootAct locate base q.root) q = some y)
    (apart : separated x y = true)
    (forward : clear x (rootSel s (rootAct locate base q.root) q.root) q.steps = true)
    (back : clear y (rootSel s (rootAct locate base p.root) p.root) p.steps = true) :
    Compared tc v t base p q := by
  refine ⟨renamed g x, renamed g y, ?_, ?_, (separatedNamed names inj x y).trans apart, ?_, ?_⟩
  · rw [path seen names inj eq, left]; rfl
  · rw [path seen names inj eq, right]; rfl
  · rw [root seen names eq, clearNamed inj]; exact forward
  · rw [root seen names eq, clearNamed inj]; exact back

theorem Compared.covering (h : Compared tc v t base p q) :
    coveringPathsApart tc v t base p q = true := by
  obtain ⟨x, y, left, right, apart, forward, back⟩ := h
  have length {a b : RPlace T} {z : Sel} (hit : concretize tc v t base a = some z)
      (safe : clear z (rootSel t base b.root) b.steps = true) :
      clearOfLength tc v t base a b = true := by
    unfold clearOfLength
    rw [hit]
    exact safe
  unfold coveringPathsApart
  rw [length left forward, length right back, left, right]
  simp only [Query.holds, left, right, Option.map_some, Option.bind_some, Option.getD_some,
    Option.isSome_some, Bool.true_and, Bool.and_true]
  exact apart

variable [DecidableEq T]

def EntryPairs (tc : TypeCells T) (pr : Query T → Bool) (b : Body T) (v : Valuation)
    (t : Store) (base : ActId) (p q : RPlace T) : Prop :=
  ∀ e ∈ b.row, ∀ x, p.root = .refParam x →
    (∀ f ∈ b.row, ∀ y, q.root = .refParam y → entryCovers tc pr x false p e = true →
      entryCovers tc pr y false q f = true → (e.cat = .writes ∨ f.cat = .writes) →
      Compared tc v t base e.path.place f.path.place) ∧
    ∀ c, q.root = .constant c → entryCovers tc pr x true p e = true →
      Compared tc v t base e.path.place ⟨.constant c, []⟩

theorem EntryPairs.entries {pr : Query T → Bool} {b : Body T} (h : EntryPairs tc pr b v t base p q) :
    EntriesApartAt tc pr b v t base p q := by
  intro e he x hx
  obtain ⟨pair, constant⟩ := h e he x hx
  exact ⟨fun f hf y hy ep fq writes => (pair f hf y hy ep fq writes).covering,
    fun k hk ep => (constant k hk ep).covering⟩

theorem ground {K : Type} [TypeSys T] [ContractReads K]
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {prog : Prog T K}
    {states : String → Nat → OverlapAt T} {vm : ViewMap} {fn j : Nat} {c st node}
    (va : ViewsAgree tc pr bodies prog states vm) (alone : RowAloneSeparates prog states)
    (at_ : nodeAt? tc bodies pr fn j = some (c, st, node)) (yes : pr fn j (.apart p q) = true)
    (pairs : EntryPairs tc (pr fn j) c.body v t base p q)
    (reverse : (∃ k, p.root = .constant k) → EntryPairs tc (pr fn j) c.body v t base q p) :
    ∃ b, bodies[fn]? = some b ∧ apartGround tc (pr fn j) b v t base p q = true := by
  obtain ⟨b, hb, _, hn, rfl⟩ := nodeAt?_some at_
  have cl := ViewsProof.clauses va.program
  obtain ⟨f, body, hf, hv, _⟩ := ViewsProof.view_exists cl.functions cl.numbered hb hn
  exact ⟨b, hb, ViewsProof.apartGround_of_views va alone hb hn hf hv yes pairs.entries
    (fun h => (reverse h).entries)⟩

#print axioms compared
#print axioms ground

end Kernel.MemberSelections
