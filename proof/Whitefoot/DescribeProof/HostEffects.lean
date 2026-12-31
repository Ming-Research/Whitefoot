module

public import Whitefoot.OwnProofs.Interface
public import Whitefoot.ViewsProof.Pairs
public import Whitefoot.StateCallsAgree

/-! # Recovering a host write at the actual argument index

A host has no body node at which to compare its rows. At the caller,
the two substitutions agree in both directions. A whole write occurs
at every location of the argument. Choosing a shortest one rules out
obtaining all those effects by extending other locations of that argument.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

def BareWrite (row : List RowEntry) (x : String) : Prop :=
  ∃ item ∈ row, item.cat = .writes ∧ item.path.param = x ∧ item.path.steps = []

def depth {T : Type} : Loc T → Nat
  | .path p => p.steps.length
  | .cover _ _ suffix _ => suffix.length

private theorem shortest {T : Type} {ls : List (Loc T)} {l : Loc T} (mem : l ∈ ls) :
    ∃ a ∈ ls, ∀ b ∈ ls, depth a ≤ depth b := by
  induction ls generalizing l with
  | nil => cases mem
  | cons a ls ih =>
    by_cases exists' : ∃ b ∈ ls, depth b < depth a
    · obtain ⟨b, hb, lt⟩ := exists'
      obtain ⟨c, hc, least⟩ := ih (l := b) hb
      refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact Nat.le_trans (least b hb) (Nat.le_of_lt lt)
      · exact least d h
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_of_not_gt fun lt => exists' ⟨d, h, lt⟩

variable {T K : Type} [DecidableEq T]

omit [DecidableEq T] in
private theorem bare_substitution {cb : Body T} {args : List (Arg T)} {st : AState T}
    {off i : Nat} {p : RPlace T} {x : String} {t : T}
    (slot : cb.params[i + off]? = some (x, t, .ref)) (arg : args[i]? = some (.ref p))
    {l : Loc T} (least : ∀ b ∈ resolve st p, depth l ≤ depth b)
    {q : RPlace T} (mem : (i, .writes, q) ∈ substRow cb args off)
    (hit : l ∈ resolve st q) : BareWrite cb.row x := by
  unfold substRow at mem
  obtain ⟨j, _, entry⟩ := List.mem_flatMap.mp mem
  have eq : j = i := by
    cases a : args[j]? with
    | none => simp [a] at entry
    | some v =>
      cases v with
      | own => simp [a] at entry
      | ref z =>
        cases h : cb.params[j + off]? with
        | none => simp [a, h] at entry
        | some w =>
          obtain ⟨name, ty, mode⟩ := w
          simp only [a, h] at entry
          obtain ⟨_, _, same⟩ := List.mem_map.mp entry
          exact congrArg Prod.fst same
  subst j
  simp only [arg, slot] at entry
  obtain ⟨item, listed, eq⟩ := List.mem_map.mp entry
  obtain ⟨inRow, name⟩ := List.mem_filter.mp listed
  obtain ⟨cat, place⟩ := Prod.mk.inj (Prod.mk.inj eq).2
  rw [← place, RowComparison.resolve_row_subst] at hit
  obtain ⟨b, hb, same⟩ := List.mem_map.mp hit
  have bound := least b hb
  rw [← same] at bound
  refine ⟨item, inRow, cat, eq_of_beq name, ?_⟩
  have len : depth (b.extend (item.path.steps.map RowStep.toStepR)) =
      depth b + item.path.steps.length := by
    cases b <;> simp [depth, Loc.extend, RPlace.extend]
  rw [len] at bound
  exact List.length_eq_zero_iff.mp (by omega)

theorem bare_of_effects {actual : Boundary T K} {o : OverlapAt T} {st : AState T}
    {cb : Body T} {args : List (Arg T)} {site : CallSite} {off i : Nat} {x : String}
    {t : T} {p : RPlace T} {paths : List CodePath} {l : Loc T}
    (slot : cb.params[i + off]? = some (x, t, .ref)) (arg : args[i]? = some (.ref p))
    (loc : l ∈ resolve st p) (names : ∀ b ∈ resolve st p, ∃ a ∈ paths, o.resolve a = some b)
    (refs : site.args[i + off]? = some (.ref paths))
    (effects : o.sameEffects st off (actual.cut.substRow site.args) (substRow cb args off) = true)
    (index : actual.params.findIdx? (·.name == x) = some (i + off))
    (listed : (x, []) ∈ actual.entriesOf .writes) : BareWrite cb.row x := by
  obtain ⟨b, hb, least⟩ := shortest loc
  obtain ⟨a, ha, resolved⟩ := names b hb
  unfold Boundary.entriesOf at listed
  obtain ⟨e, filtered, eq⟩ := List.mem_map.mp listed
  obtain ⟨mem, cat⟩ := List.mem_filter.mp filtered
  obtain ⟨root, steps⟩ := Prod.mk.inj eq
  have effect : ({ arg := i + off, declared := some [], access := { write := true, path := a } } :
      CallEffect) ∈ actual.cut.substRow site.args := by
    refine ViewsProof.mem_substRow.mpr ⟨{ e with steps := staticSteps e.steps },
      List.mem_map_of_mem mem, i + off, ?_, paths, refs, a, ha, ?_⟩
    · change actual.params.findIdx? (·.name == e.root) = some (i + off)
      rw [root, index]
    · have write : e.cat = .writes := eq_of_beq cat
      simp [steps, staticSteps, write]
  unfold OverlapAt.sameEffects at effects
  obtain ⟨⟨j, k, q⟩, sub, hit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp effects).2 _ effect)
  obtain ⟨pair, atLoc⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨pos, kind⟩ := Bool.and_eq_true_iff.mp pair
  change (i + off == j + off) = true at pos
  change (true == (k == .writes)) = true at kind
  have ji : i = j := Nat.add_right_cancel (eq_of_beq pos)
  have writes : k = .writes := eq_of_beq (eq_of_beq kind).symm
  subst j k
  obtain ⟨z, hz, same⟩ := List.any_eq_true.mp atLoc
  have bz : b = z := Option.some.inj (resolved.symm.trans (eq_of_beq same))
  subst z
  exact bare_substitution slot arg least sub hz

end Kernel.DescribeProof.HostCalls
