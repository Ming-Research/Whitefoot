module

public import Whitefoot.StateProof.ActMeasures
public import Whitefoot.DescribeProof.Forms.Evaluating

/-! # Measure demands of source evaluations -/

@[expose] public section


namespace Kernel.StateProof
open Extend Growing DescribeProof.Formed

variable {σ : StateSetting}

/-- Conditions on the facts published by the source setting, separate
from state formation and from the worklist's MeasureSources. -/
structure SourceCells (σ : StateSetting) : Prop where
  rows : σ.rowFacts = exactRowFacts
  measures : ∀ ty m t x, ∀ r ∈ σ.measureFacts ty m t (.name x), r.valueMeasures = []

namespace NoDemand

private theorem row_empty (st : State σ) (args : List String) (op x : String) (r : Rel)
    (mem : r ∈ exactRowFacts op (args.map st.termOf) (.name x)) :
    r.valueMeasures = [] := by
  match args with
  | [a,b] =>
    simp only [List.map_cons, List.map_nil] at mem
    unfold State.termOf at mem
    repeat' split at mem
    all_goals
      unfold exactRowFacts at mem
      split at mem <;> simp only [List.mem_singleton, List.not_mem_nil] at mem <;>
        first | contradiction | (subst r; rename_i eq; cases eq <;> rfl)
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp only [List.map_cons, List.map_nil] at mem
    unfold exactRowFacts at mem
    split at mem <;> first | contradiction | (rename_i eq; have len := congrArg List.length eq; simp at len)

theorem row (cells : SourceCells σ) (s : State σ) (name op : String) (args : List String) (ty : σ.Ty) :
    NoDemand s (s.applyRow name op args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact same (alias_facts _ _ _)
  · rw [cells.rows]
    refine foldl_inv (NoDemand s) _ ?_ _ (value _ _ _ _)
    rintro t ⟨r,i⟩ mem old
    exact old.trans (fact _ _ _ _ _ (row_empty _ _ _ _ _ (mem_of_mem_zipIdx mem)))

theorem measure (cells : SourceCells σ) (s : State σ) (name x m : String) :
    ∀ p, PlainlyRead (s.measureOf name x m) p → PlainlyRead s p ∨ p.1 = s.canon x := by
  unfold State.measureOf
  dsimp only
  split
  · refine foldl_inv (fun t => ∀ p, PlainlyRead t p → PlainlyRead s p ∨ p.1 = s.canon x)
      _ ?_ _ (fun p hp => .inl (addSame _ _ _ _ p hp))
    rintro t ⟨r,i⟩ mem old
    unfold State.addFact
    split
    · exact old
    · rintro p ⟨f,hf,hp,q,hq,hm⟩
      rcases List.mem_append.mp hf with prior | new
      · exact old p ⟨f,prior,hp,q,hq,hm⟩
      obtain rfl := List.mem_singleton.mp new
      cases hq
      rcases List.mem_append.mp (mem_of_mem_zipIdx mem) with literal | linked
      · rw [cells.measures _ _ _ _ _ literal] at hm
        cases hm
      · exact .inr (link_source linked hm)
  · exact fun _ h => .inl h

private theorem selected {st t : State σ} {act : Act σ} {u z : SValuation} {x name m : String}
    (cells : SourceCells σ) (prior : NoDemand st t) (eq : st.perform act = t.measureOf name x m)
    (source : MeasuredSourceTyped (st.perform act) u (t.canon x)) (out : ActOutput st act u z) :
    ∀ p, PlainlyRead (st.perform act) p → PlainlyRead st p ∨ TypedName (st.perform act) z p.1 := by
  intro p hp
  rw [eq] at hp
  rcases measure cells t name x m p hp with old | same
  · exact .inl (prior p old)
  · right
    rw [same]
    intro n hn called c hc
    apply source.2 n hn called c
    rw [called, out.2 _ source.1, ← called]
    exact hc

/-- A name after `canonTerm`: a name or a constant. -/
private theorem substituted (s : State σ) (xs : List String) (x : String) :
    (∃ y, (Term.name x).substMany (xs.map fun z => (z, s.termOf z)) = .name y) ∨
      ∃ b g n, (Term.name x).substMany (xs.map fun z => (z, s.termOf z)) = .lit b g n := by
  rw [Term.substMany]
  split
  · next t h =>
    obtain ⟨z,_,eq⟩ := List.mem_map.mp (mem_of_lookup _ h)
    have same : s.termOf z = t := congrArg Prod.snd eq
    rw [← same]
    unfold State.termOf
    split
    · exact .inr ⟨_, _, _, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨x,rfl⟩

private theorem extent (s : State σ) (x hi lo : String) :
    (Rel.cmp .eq (.name x) (s.canonTerm (.sub (.name hi) (.name lo)))).valueMeasures = [] := by
  let xs := (Term.sub (.name hi) (.name lo)).names
  unfold State.canonTerm
  rw [Term.substMany]
  rcases substituted s xs hi with ⟨_, a⟩ | ⟨_, _, _, a⟩ <;> rcases substituted s xs lo with ⟨_, b⟩ | ⟨_, _, _, b⟩ <;>
    rw [a, b] <;> rfl

private theorem number (s : State σ) (x y : String) :
    (Rel.cmp .eq (.name x) (s.canonTerm (.name y))).valueMeasures = [] := by
  unfold State.canonTerm
  rcases substituted s (Term.name y).names y with ⟨_, a⟩ | ⟨_, _, _, a⟩ <;> rw [a] <;> rfl

theorem range (s : State σ) (x len root : String) (path : SPath) (ty : σ.Ty)
    (sel : Capture) {e : Term} (shape : sourceShape (Act.formRange (σ := σ) x len root path ty sel e) = true) :
    NoDemand s (s.perform (.formRange x len root path ty sel e)) := by
  cases e <;> try exact False.elim (Bool.false_ne_true shape)
  case name =>
    rw [State.perform]
    unfold State.formRange
    split
    · exact refl _
    · exact ((value s _ _ _).trans (value _ _ _ _)).trans (fact _ _ _ _ _ (number s _ _))
  rename_i a b
  cases a <;> try exact False.elim (Bool.false_ne_true shape)
  cases b <;> try exact False.elim (Bool.false_ne_true shape)
  rw [State.perform]
  unfold State.formRange
  split
  · exact refl _
  · refine ((value s _ _ _).trans (value _ _ _ _)).trans (fact _ _ _ _ _ (extent s _ _ _))

theorem slice (s : State σ) (x len ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty)
    {e : Term} (shape : sourceShape (Act.slice (σ := σ) x len ref mode lo hi ty e) = true) :
    NoDemand s (s.perform (.slice x len ref mode lo hi ty e)) := by
  cases e <;> try exact False.elim (Bool.false_ne_true shape)
  rename_i a b
  cases a <;> try exact False.elim (Bool.false_ne_true shape)
  cases b <;> try exact False.elim (Bool.false_ne_true shape)
  rw [State.perform]
  unfold State.slice
  exact ((value s _ _ _).trans (value _ _ _ _)).trans (fact _ _ _ _ _ (extent s _ _ _))

theorem entries (s : State σ) (x len map set : String) (ty : σ.Ty) {e : Term}
    (shape : sourceShape (Act.entries (σ := σ) x len map set ty e) = true) :
    NoDemand s (s.perform (.entries x len map set ty e)) := by
  cases e <;> try exact False.elim (Bool.false_ne_true shape)
  rw [State.perform]
  unfold State.selectEntries
  exact ((value s _ _ _).trans (value _ _ _ _)).trans (fact _ _ _ _ _ (number s _ _))

private theorem query_empty (s : State σ) (op : String) (args : List String) :
    (Rel.bare (.row op [] (args.foldr (fun a acc => .cons (s.termOf a) acc) .nil))).valueMeasures = [] := by
  unfold Rel.valueMeasures Rel.reads Term.reads Term.norm
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, Term.normAt, Term.formedReads, Terms.normAt, Terms.formedReads,
      List.filterMap_append] at ih ⊢
    rw [ih]
    unfold State.termOf
    split <;> rfl

theorem stated (s : State σ) (fuel : Nat) (x : String) :
    (s.statedBy fuel x).valueMeasures = [] := by
  induction fuel generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [State.statedBy]
    split
    · split
      · unfold State.termOf
        repeat' split
        all_goals rfl
      · exact ih _
      · unfold Rel.valueMeasures at ih ⊢
        rw [Rel.reads, List.filterMap_append, ih, ih]
        rfl
      · split
        · exact query_empty _ _ _
        · rfl
    · rfl

theorem branch (s : State σ) (x : String) (truth : Bool) (site : String) :
    NoDemand s (s.branch x truth site) := by
  unfold State.branch
  dsimp only
  apply fact
  split <;> exact stated _ _ _

end NoDemand

theorem evaluation_demands (cells : SourceCells σ) {act : Act σ}
    (ok : outsideEvaluation act = false) : ActDemands act := by
  obtain ⟨free,shape⟩ := Bool.or_eq_false_iff.mp ok
  have form : sourceShape act = true := by simpa using shape
  cases act with
  | measureAt name root path m =>
    intro st u z a b _ _ _ taken out
    obtain ⟨_, _, _, _, _, source⟩ := taken
    exact NoDemand.selected (act := .measureAt name root path m) (name := name) (x := st.measuredName name)
      (m := m) cells (NoDemand.measured st (st.measuredName name) root path m) rfl source out
  | measureThrough name ref path m =>
    intro st u z a b _ _ _ taken out
    obtain ⟨_, _, _, _, _, source⟩ := taken
    exact NoDemand.selected (act := .measureThrough name ref path m) (name := name) (x := st.measuredName name)
      (m := m) cells (NoDemand.measuredThrough st (st.measuredName name) ref path m) rfl source out
  | lit | construct | own | refPart => apply NoDemand.act; intro st; exact NoDemand.value _ _ _ _
  | read => apply NoDemand.act; intro st; exact NoDemand.place _ _ _ _
  | readThrough => apply NoDemand.act; intro st; exact NoDemand.readThrough _ _ _ _
  | row => apply NoDemand.act; intro st; exact NoDemand.row cells _ _ _ _ _
  | lengthOf => apply NoDemand.act; intro st; exact NoDemand.addSame _ _ _ _
  | form x root path ty extent =>
    apply NoDemand.act
    intro st
    have eq : extent = none := Option.isNone_iff_eq_none.mp form
    subst extent
    rw [State.perform]
    unfold State.formRef
    split
    · exact NoDemand.value _ _ _ _
    · exact NoDemand.refl _
  | formRange => apply NoDemand.act; intro st; exact NoDemand.range st _ _ _ _ _ _ form
  | slice => apply NoDemand.act; intro st; exact NoDemand.slice st _ _ _ _ _ _ _ form
  | entries => apply NoDemand.act; intro st; exact NoDemand.entries st _ _ _ _ _ form
  | write => apply NoDemand.act; intro st; exact NoDemand.write st _ _ _ _
  | through => apply NoDemand.act; intro st; exact NoDemand.through st _ _ _ _ _ _
  | branch => apply NoDemand.act; intro st; exact NoDemand.branch _ _ _ _
  | arm => cases form
  | constant | declare | atomic | binder | leave => cases free

theorem run_demands (cells : SourceCells σ)
    {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow}
    {e : Tree} {acts : List (Act σ)} {src : RunSource}
    (read : runActs rd name fuel run e = some (acts, src)) :
    ∀ act ∈ acts, ActDemands act :=
  fun act mem => evaluation_demands cells ((walks_evaluated rd fuel).run name run e _ read act mem)

end Kernel.StateProof
