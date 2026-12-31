module

public import Whitefoot.MemberSelections
public import Whitefoot.OwnProofs.RowPart

/-! # Ordered members at a cut inside a row

The two executions have the same access index even when a write also
records a binding. The comparison keeps the unexecuted continuations.
-/

@[expose] public section


namespace Kernel

theorem RowEvent.accesses_renamed (g : Root → Root) (es : List RowEvent) :
    accesses (es.map (renamed g)) = (accesses es).map (Access.renamed g) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [accesses, renamed] at ih ⊢ <;> exact ih

namespace NamedRows

variable {g : Root → Root} {ok : Held → Prop} {D : String → Control SourcePt → Prop}
  {C : Control SourcePt → Control SourcePt → Prop} {R : StrandReach}
  {s t : Store} {r u : Row SourcePt}

private theorem put (h : NamedRows g ok D C R s t r u) {p : Place} {w : Option Held}
    (good : ∀ v, w = some v → ok v) {s' : Store} (did : s.put p w = some s') :
    ∃ t', t.put (p.renamed g) (w.map (Held.renamed g)) = some t' ∧ NamedAs g ok s' t' := by
  rcases h.seen.put h.inj h.owned p w good with ⟨bad, _⟩ | ⟨_, _, eq, out, seen⟩
  · rw [did] at bad; contradiction
  · cases eq.symm.trans did
    exact ⟨_, out, seen⟩

theorem advance (h : NamedRows g ok D C R s t r u) {a es next s'}
    (move : RowAdvance R r s a es next s') :
    ∃ next' t', RowAdvance R u t (a.renamed g) (es.map (RowEvent.renamed g)) next' t' ∧
      NamedRows g ok D C R s' t' next next' := by
  have along := h.along
  have plain := h.plain
  cases move with
  | read ha hd hg =>
    cases along with
    | read p k =>
      have good := h.seen.got h.owned hg
      exact ⟨_, _, .read (by rw [ha, plain]; rfl) ((h.seen.defined h.names a _).trans hd)
        ((h.seen.get _).trans (by rw [hg]; rfl)), {h with along := k _ good}⟩
  | consume ha hd hg hp =>
    rename_i _ _ flag _
    cases along with
    | consume p mark k =>
      have good := h.seen.got h.owned hg
      obtain ⟨_, out, seen⟩ := h.put (w := none) (fun _ e => nomatch e) hp
      have eq := (h.seen.get _).trans (congrArg (Option.map (Held.renamed g)) hg)
      refine ⟨_, _, ?_, {h with seen, along := k _ good}⟩
      cases flag <;> exact .consume (by rw [ha, plain]; rfl) ((h.seen.defined h.names a _).trans hd) eq out
  | write ha hd hp =>
    cases along with
    | write p v hv k =>
      obtain ⟨_, out, seen⟩ := h.put (fun _ e => by cases e; exact hv) hp
      rw [← RowEvent.ofWrite_renamed]
      exact ⟨_, _, .write (by rw [ha, plain]; rfl) ((h.seen.defined h.names a _).trans hd) out,
        {h with seen, along := k}⟩
  | claim ha hd hg hu hp =>
    cases along with
    | claim p update good k =>
      have old := h.seen.got h.owned hg
      have get := (h.seen.get _).trans (congrArg (Option.map (Held.renamed g)) hg)
      have set := (update _ old).trans (congrArg (Option.map (Held.renamed g)) hu)
      have defined := (h.seen.defined h.names a _).trans hd
      have fine := fun w e => good _ w old (hu.trans e)
      split at hp
      · cases hp
        exact ⟨_, _, .claim (by rw [ha, plain]; rfl) defined get set rfl, {h with along := k _ old}⟩
      · obtain ⟨_, out, seen⟩ := h.put fine hp
        exact ⟨_, _, .claim (by rw [ha, plain]; rfl) defined get set out, {h with seen, along := k _ old}⟩

theorem atPrefix (h : NamedRows g ok D C R s t r u) {row now acc}
    (pre : RowPrefix R r s row now acc) :
    ∃ src viewed, RowPrefix R u t src viewed (acc.map (RowEvent.renamed g)) ∧
      NamedRows g ok D C R now viewed row src := by
  induction pre with
  | entry => exact ⟨_, _, .entry, h⟩
  | step _ move ih =>
    obtain ⟨_, _, past, pair⟩ := ih
    obtain ⟨_, _, did, tail⟩ := pair.advance move
    rw [List.map_append]
    exact ⟨_, _, .step past did, tail⟩

theorem beforeStore (h : NamedRows g ok D C R s t r u) {row now acc}
    (pre : RowPrefix R r s row now acc) (p q : SourcePt) :
    r.storeBefore R p s (RowEvent.accesses acc).length = some now ∧
    ∃ viewed, u.storeBefore R q t (RowEvent.accesses acc).length = some viewed ∧ NamedAs g ok now viewed := by
  obtain ⟨_, _, past, pair⟩ := h.atPrefix pre
  have store := past.storeBefore (point := q)
  rw [RowEvent.accesses_renamed, List.length_map] at store
  exact ⟨pre.storeBefore, _, store, pair.seen⟩

theorem attempt (h : NamedRows g ok D C R s t r u) {a v} (at_ : r.attempt R = .access a v) :
    u.attempt R = .access (a.renamed g) (v.map (Held.renamed g)) := by
  have plain := h.plain
  cases h.along <;> simp only [Row.attempt, plain, Attempt.access.injEq] at at_ ⊢ <;>
    first | contradiction | obtain ⟨rfl, rfl⟩ := at_; exact ⟨rfl, rfl⟩

theorem claimed (h : NamedRows g ok D C R s t r u) :
    u.claimed R t = (r.claimed R s).map (Held.renamed g) := by
  have plain := h.plain
  have seen := h.seen
  have owned := h.owned
  cases h.along with
  | @claim p f _ _ _ update _ _ =>
    simp only [Row.claimed, plain, show ∀ x : Place, x.redirectBy [] = x from fun _ => rfl, seen.get]
    cases get : s.get? p with
    | none => rfl
    | some old =>
      simp only [Option.map_some, update old (seen.got owned get)]
      cases f old <;> rfl
  | _ => rfl

private theorem getBack (seen : NamedAs g ok s t) {p : Place} {v : Held}
    (src : t.get? (p.renamed g) = some v) :
    ∃ old, s.get? p = some old ∧ old.renamed g = v := by
  rw [seen.get] at src
  exact Option.map_eq_some_iff.mp src

private theorem putBack (h : NamedRows g ok D C R s t r u) {p : Place} {v : Option Held}
    (good : ∀ w, v = some w → ok w) {t'} (src : t.put (p.renamed g) (v.map (Held.renamed g)) = some t') :
    ∃ s', s.put p v = some s' := by
  rcases h.seen.put h.inj h.owned p v good with ⟨_, bad⟩ | ⟨_, _, did, _⟩
  · rw [src] at bad; contradiction
  · exact ⟨_, did⟩

/-- A source finish may mask a refusal. Only that case needs a separate
classification of the original reason. -/
theorem starts (h : NamedRows g ok D C R s t r u)
    (refusal : ∀ why c, D why c → stuckOwner why ≠ some .ownership)
    (src : u.StartsDefined R t) : r.StartsDefined R s := by
  have plain := h.plain
  have seen := h.seen
  have names := h.names
  cases h.along with
  | outside => exact src
  | refused bad => exact refusal _ _ bad
  | finish => exact True.intro
  | read =>
    simp only [Row.StartsDefined, Row.attempt, plain,
      show ∀ x : Place, x.redirectBy [] = x from fun _ => rfl] at src ⊢
    obtain ⟨_, _, _, move⟩ := src
    cases move with
    | read _ hd hg =>
      obtain ⟨_, get, _⟩ := getBack seen hg
      exact ⟨_, _, _, .read (by rw [plain]; rfl) ((seen.defined names _ _).symm.trans hd) get⟩
  | consume =>
    simp only [Row.StartsDefined, Row.attempt, plain,
      show ∀ x : Place, x.redirectBy [] = x from fun _ => rfl] at src ⊢
    obtain ⟨_, _, _, move⟩ := src
    cases move with
    | consume _ hd hg hp =>
      obtain ⟨_, get, _⟩ := getBack seen hg
      obtain ⟨_, put⟩ := h.putBack (v := none) (fun _ e => nomatch e) hp
      exact ⟨_, _, _, .consume (by rw [plain]; rfl) ((seen.defined names _ _).symm.trans hd) get put⟩
  | @write p v _ _ good _ =>
    simp only [Row.StartsDefined, Row.attempt, plain,
      show ∀ x : Place, x.redirectBy [] = x from fun _ => rfl] at src ⊢
    obtain ⟨_, _, _, move⟩ := src
    cases move with
    | write _ hd hp =>
      obtain ⟨_, put⟩ := h.putBack (v := some v) (fun _ e => by cases e; exact good) hp
      exact ⟨_, _, _, .write (by rw [plain]; rfl) ((seen.defined names _ _).symm.trans hd) put⟩
  | @claim p update _ _ _ same good _ =>
    simp only [Row.StartsDefined, Row.attempt, plain,
      show ∀ x : Place, x.redirectBy [] = x from fun _ => rfl] at src ⊢
    obtain ⟨_, _, _, move⟩ := src
    cases move with
    | claim _ hd hg hu hp =>
      obtain ⟨old, get, rfl⟩ := getBack seen hg
      have valid := seen.got h.owned get
      have defined := (seen.defined names
        ({ kind := .write, place := p, claim := true } : Access) _).symm.trans hd
      cases e : update old with
      | none => exact ⟨_, _, _, .claim (by rw [plain]; rfl) defined get e rfl⟩
      | some w =>
        have value := hu.symm.trans ((same old valid).trans (congrArg (Option.map (Held.renamed g)) e))
        cases value.symm
        obtain ⟨_, did⟩ := h.putBack (v := some w) (fun _ eq => by cases eq; exact good old w valid e) hp
        exact ⟨_, _, _, .claim (by rw [plain]; rfl) defined get e did⟩

theorem not_stuck (h : NamedRows g ok D C R s t r u)
    (refusal : ∀ why c, D why c → stuckOwner why ≠ some .ownership)
    (src : ∀ row now acc, RowPrefix R u t row now acc → row.StartsDefined R now)
    {why} (stopped : execRow R r s [] = .stuck why) : stuckOwner why ≠ some .ownership := by
  refine Row.not_stuck (start := r) (initial := s) ?_ _ _ _ .entry why stopped
  intro row now acc pre
  obtain ⟨_, _, past, pair⟩ := h.atPrefix pre
  exact pair.starts refusal (src _ _ _ past)

#print axioms starts
#print axioms not_stuck

#print axioms atPrefix
#print axioms beforeStore
#print axioms attempt
#print axioms claimed

end NamedRows
end Kernel
