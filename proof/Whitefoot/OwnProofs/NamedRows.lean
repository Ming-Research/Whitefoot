module

public import Whitefoot.OwnProofs.NamedAccess

/-! # Building the two access checks from individual member instructions -/

@[expose] public section


namespace Kernel.NamedRows

variable {T : Type} [DecidableEq T]

structure Checks (T : Type) where
  c : Ctx T
  v : Valuation
  entry : Store
  before : Nat → Option Store
  types : Store → Root → Option T
  act : ActId
  dests : List Place
  static : List (SAccess T)

open MemberSelections

namespace Checks

variable (d : Checks T)

def remaining (prior tail : List RowEvent) : Prop :=
  let k := (RowEvent.accesses prior).length
  accessesHeldFrom d.c d.v d.entry d.before d.types d.act prior tail (d.static.drop k) = true ∧
  accessesMatch d.c.tc d.v d.entry (fun n => d.before (n + k)) d.act d.dests
    (RowEvent.accesses tail) (d.static.drop k) = true

def one (prior : List RowEvent) (a : Access) : Prop :=
  let k := (RowEvent.accesses prior).length
  ∃ sa now, d.static[k]? = some sa ∧ d.before k = some now ∧
    accessMatches d.c.tc d.v d.entry now d.act d.dests a sa = true ∧
    accessHeld d.c d.v d.entry now (d.types now) d.act prior a sa = true

theorem binding {prior tail extra : List RowEvent} (empty : RowEvent.accesses extra = [])
    (rest : d.remaining (prior ++ extra) tail) : d.remaining prior (extra ++ tail) := by
  induction extra generalizing prior with
  | nil => simpa using rest
  | cons e es ih =>
    cases e with
    | access => simp [RowEvent.accesses] at empty
    | refBind r ts b =>
      have h := ih (prior := prior ++ [.refBind r ts b]) empty (by simpa using rest)
      have skipBind : RowEvent.accesses (prior ++ [.refBind r ts b]) = RowEvent.accesses prior := by
        rw [RowEvent.accesses_append]
        exact List.append_nil _
      simp only [remaining, skipBind] at h
      exact h

theorem prepend {prior tail : List RowEvent} {a : Access} {w : Option Held}
    (checked : d.one prior a) (rest : d.remaining (prior ++ [.access a w]) tail) :
    d.remaining prior (.access a w :: tail) := by
  obtain ⟨sa, now, at_, store, matches_, held⟩ := checked
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have count : (RowEvent.accesses (prior ++ [.access a w])).length =
      (RowEvent.accesses prior).length + 1 := by rw [RowEvent.accesses_append, List.length_append]; rfl
  unfold remaining at rest ⊢
  simp only [count] at rest
  simp only [List.drop_eq_getElem_cons lt, eq, accessesHeldFrom, store, Option.any_some, held, Bool.true_and]
  refine ⟨rest.1, ?_⟩
  change accessesMatch _ _ _ _ _ _ (a :: RowEvent.accesses tail) (sa :: _) = true
  rw [accessesMatch, Nat.zero_add, store, Option.any_some, matches_, Bool.true_and]
  simpa only [Nat.add_assoc, Nat.add_comm 1] using rest.2

theorem complete (g : Root → Root) {P : Type} {R : StrandReach} {r : Row P} {s t es ctl}
    (ran : execRow R r s [] = .ok t es ctl)
    (count : (RowEvent.accesses es).length = d.static.length)
    (each : ∀ {row now prior a added next after}, RowPrefix R r s row now prior →
      RowAdvance R row now a added next after → execRow R next after (prior ++ added) = .ok t es ctl →
      d.one (prior.map (RowEvent.renamed g)) (a.renamed g))
    (crossings : completedCrossings d.c d.v d.entry d.before d.act
      (RowEvent.accesses (es.map (RowEvent.renamed g))) d.static none = true) :
    accessesHeld d.c d.v d.entry d.before d.types d.act (es.map (RowEvent.renamed g)) d.static = true ∧
    accessesMatch d.c.tc d.v d.entry d.before d.act d.dests (RowEvent.accesses (es.map (RowEvent.renamed g))) d.static = true := by
  have all : ∀ tail, d.remaining (es.map (RowEvent.renamed g)) tail → d.remaining [] (es.map (RowEvent.renamed g) ++ tail) := by
    refine execRow_induction R r s t es ctl ran
      (fun _ prior => ∀ tail, d.remaining (prior.map (RowEvent.renamed g)) tail → d.remaining [] (prior.map (RowEvent.renamed g) ++ tail)) ?_ ?_
    · exact fun _ h => h
    · intro row now prior a added next after past move finish ih tail rest
      rw [List.map_append, List.append_assoc]
      apply ih
      have checked := each past move finish
      have single := move.one_access
      obtain ⟨w, extra, rfl⟩ := move.starts
      simp only [List.map_cons, RowEvent.renamed, List.cons_append]
      apply d.prepend checked
      have empty : RowEvent.accesses extra = [] := (List.cons.inj
        (show a :: RowEvent.accesses extra = [a] from single)).2
      have skipExtra : RowEvent.accesses (extra.map (RowEvent.renamed g)) = [] := by
        rw [RowEvent.accesses_renamed, empty]; rfl
      exact d.binding skipExtra (by simpa [RowEvent.renamed] using rest)
  have done_ : d.remaining (es.map (RowEvent.renamed g)) [] := by
    simp only [remaining, RowEvent.accesses_renamed, List.length_map, count, List.drop_length]
    exact ⟨rfl, rfl⟩
  have h := all [] done_
  rw [List.append_nil] at h
  obtain ⟨held, matches_⟩ := h
  exact ⟨Bool.and_eq_true_iff.mpr ⟨held, crossings⟩, matches_⟩

/-- The types the source judges a written place at, in its store `viewed`
before the access and after the named records `es` (`RowEdit.writtenTy`). -/
def judged (g : Root → Root) (es : List RowEvent) (viewed : Store) (p : RPlace T) : Root → Option T :=
  RowEdit.writtenTy d.c d.v d.entry viewed (d.types viewed) d.act (boundSoFar d.act (es.map (RowEvent.renamed g)))
    (boundSelectors d.act (es.map (RowEvent.renamed g))) p

/-- Evidence at the actual operand. The type functions are those of the
source, read at the image of the inspected physical root: `types` declares
the roots of its stack, and `judged` types what a written place reaches. -/
inductive Operand (c : Ctx T) (v : Valuation) (entry now : Store) (types : Root → Option T)
    (judged : RPlace T → Root → Option T)
    (g : Root → Root) (locate : String → ActId) (base : ActId) (es : List RowEvent)
    (a : Access) (sa : SAccess T) : Prop
  | preparation (x : String) (operand : sa.place = none) (subject : sa.subject = some (.preparation x))
    (decl : c.body.isRef x = true) (atRoot : a.place = Place.binding (locate x) x)
    (selection : ((now.root? (.binding (locate x) x)).all fun h => h.sel?.isSome) = true)
  | whole (operand : sa.place = none) (subject : sa.subject = none)
  | written (p : RPlace T) (z : Sel)
    (operand : sa.place = some p)
    (picked : RowEdit.fresh c v entry now (judged p ∘ g) (rootAct locate base p.root)
      (boundSoFar (rootAct locate base p.root) es) p = some z)
    (hit : a.place ∈ z.places)
    (typed : RowEdit.editTyped c now (judged p ∘ g) a p = true)
    (crossing : ∀ q i, sa.subject = some (.crossing q i) → a.kind = .read ∧ p = q.take i ∧
      crossingAddress c q i = true ∧ handleAddress c now (judged p ∘ g) p z a.place = true)
    (readable : a.kind = .read → RowEdit.lengthPlace c.tc now (judged p ∘ g) a.place = true ∨
      ∃ l ∈ sa.locs, let act := rootAct locate base l.known.root
                    let st := formationStore entry now act l.known.root
                    l.stored c.tc v st act a.place = true ∨
                      (a.place.root.isFrozen = true ∧ l.throughContent = true ∧
                        concretizesB c.tc v st act l a.place = true))
  | key (r : KeyRead) (b : RunBase) (ps : List Place)
    (operand : sa.place = none) (subject : sa.subject = some (.key r))
    (picked : RowEdit.fresh c v entry now (judged (keyPlace r.var) ∘ g) (locate r.var)
      (boundSoFar (locate r.var) es) (keyPlace r.var) = some (.elems b ps))
    (size : r.byte = none → ps.length = (Sparse.bytes (v r.sym)).length)
    (read : ∀ n, r.byte = some n → ∃ byte, (Sparse.bytes (v r.sym))[n]? = some byte ∧
      ps[n]? = some a.place ∧ ∀ h, now.get? a.place = some h →
        ∃ value, h = .owned value ∧ Prelude.KeySet.byte (some value) = some byte)
  | cell (p : RPlace T) (q : Place) (o : ObjId) (flag : Bool)
    (operand : sa.place = none) (subject : sa.subject = some (.word p flag))
    (picked : RowEdit.fresh c v entry now (types ∘ g) (rootAct locate base p.root)
      (boundSoFar (rootAct locate base p.root) es) p = some (.one q))
    (handle : now.get? q = some (.owned (.handle o))) (target : a.place = ⟨.word o, []⟩)
    (typed : (RowEdit.addressTy c.tc now (types ∘ g) q).any c.tc.namesWord = true)

theorem atAttempt {g ok D C R entry r u} (pair : NamedRows g ok D C R entry d.entry r u)
    {locate : String → ActId} (eq : ∀ n, g (.binding (locate n) n) = .binding d.act n)
    {row now prior a value} (past : RowPrefix R r entry row now prior)
    (attempt : row.attempt R = .access a value)
    (point : SourcePt) (before : d.before = u.storeBefore R point d.entry)
    (dests : List Place) (destinations : d.dests = dests.map (Place.renamed g))
    (sa : SAccess T) (at_ : d.static[(RowEvent.accesses prior).length]? = some sa)
    (kind : a.kind = sa.kind) (mark : a.updateTarget = sa.updateTarget)
    (dest : a.updateTarget = true → dests = [a.place])
    (hit : LocatedAt d.c.tc d.v entry now locate d.act a sa)
    (operand : ∀ viewed, NamedAs g ok now viewed → d.before (RowEvent.accesses prior).length = some viewed →
      Operand d.c d.v entry now (d.types viewed) (d.judged g prior viewed) g locate d.act prior a sa) :
    d.one (prior.map (RowEvent.renamed g)) (a.renamed g) ∧
      ∃ src viewed, RowPrefix R u d.entry src viewed (prior.map (RowEvent.renamed g)) ∧
        src.attempt R = .access (a.renamed g) (value.map (Held.renamed g)) := by
  obtain ⟨src, viewed, pre, cut⟩ := pair.atPrefix past
  have store := pre.storeBefore (point := point)
  rw [RowEvent.accesses_renamed, List.length_map, ← before] at store
  refine ⟨?_, src, viewed, pre, cut.attempt attempt⟩
  simp only [one, RowEvent.accesses_renamed, List.length_map]
  refine ⟨sa, viewed, at_, store, ?_, ?_⟩
  · rw [destinations]
    exact matched pair.seen cut.seen pair.names pair.inj eq d.c.tc d.v dests a sa kind mark dest hit
  · cases operand viewed cut.seen store with
    | preparation x op sub decl atRoot selection =>
      have roots := cut.seen.root (.binding (locate x) x)
      rw [eq] at roots
      simp only [accessHeld, op, sub, Option.all_some, decl, Access.renamed, atRoot,
        Place.renamed, Place.binding, eq, roots, beq_self_eq_true, Bool.true_and]
      cases got : now.root? (.binding (locate x) x) with
      | none => rfl
      | some h =>
        rw [got] at selection
        cases h <;> exact selection
    | whole p sub => simp [accessHeld, p, sub]
    | written p z op picked mem ty cross read =>
      exact MemberSelections.written pair.seen cut.seen pair.names pair.inj eq _ _ _ (d.judged g prior viewed p)
        _ _ _ p z rfl op picked mem ty cross read
    | key k b ps op sub picked size read =>
      exact MemberSelections.key pair.seen cut.seen pair.names pair.inj eq _ _ _
        (d.judged g prior viewed (keyPlace k.var)) _ _ _ k b ps rfl op sub picked size read
    | cell p q o flag op sub picked handle target ty =>
      exact MemberSelections.cell pair.seen cut.seen pair.names pair.inj eq _ _ _ _ _ _ p q o flag op sub picked handle target ty

end Checks

#print axioms Checks.atAttempt

#print axioms Checks.complete

end Kernel.NamedRows
