module

public import Whitefoot.ConcurrencyProof.SerialMemberStart
public import Whitefoot.ConcurrencyProof.SerialMemberRow
public import Whitefoot.ConcurrencyProof.SerialOutsideRow

/-!
# A place the running member accesses, in the starter's store below

The starter's store holds what the run `LevelSite.varied` holds at each place
the member's step accesses, read as the starter reaches it (`same_at`): a copy
is the cell it stands for, a binding of the member's was put back from the run,
and any other place is as it is above, since no other open site is in it and
neither the site's reductions nor the copies put into its cells reach it.
-/

@[expose] public section


namespace Kernel.SerialJoins

variable {P : Type} {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId}

/-! ## What the reductions leave below a place -/

/-- A join's reductions leave each place apart from the parts they combine the
same in both stores. -/
theorem agrees_cells {q : Place} {cells : List Cell} (ok : reduceCells m y r acts 0 cells = .ok n)
    (away : ∀ cl ∈ joinedParts m.store acts 0 cells, (cl.cell.redirectBy r.redirect).overlaps q = false) : PlaceAgrees m.store n.store q :=
  PlaceFrame.observe_agrees _ _ _ fun _ cover =>
    (kept_cells ok fun cl hc => SerialMemberStart.uncovered (away cl hc) cover).symm

end Kernel.SerialJoins

namespace Kernel.SerialMemberPlaces

open SerialSites SerialMember SerialMemberStart Lineage

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- No strand is below a member of a site an origin of length `L` reached: a
member of a site inside it is of an origin too long to be overlapped, and a
context is started by none. -/
theorem none_under {u : Machine P} (all : Everywhere (P := P) c (env.below (L + 1)) J T)
    (reach : Reaches c (env.below (L + 1)) (Machine.start c) u) (live : u.ended = none) {base : StrandId} {i : Nat}
    (edge : x.id = base ++ [i]) (level : base.length = L) (look : u.strand? x.id = some x)
    (member : x.member = true) {t : StrandId} (here : Present u t) (under : x.id <+: t) : t = x.id := by
  have s := all.state reach live
  obtain ⟨w, hw⟩ := here
  obtain rfl : w.id = t := foundId hw
  cases free : w.member with
  | false =>
    exfalso
    obtain ⟨d, hd, no⟩ := s.contexts w hw free x.id ⟨_, look⟩ under
    cases Option.some.inj (look.symm.trans hd)
    rw [member] at no
    cases no
  | true =>
    obtain ⟨k', tk⟩ := s.marked w hw free
    obtain ⟨b, occ, starts⟩ := SerialSites.launched all reach live w.id k' tk
    have on : (env.overlap b.frame.origin (b.before.counts b.frame.origin).sites &&
        decide (b.frame.origin.length < L + 1)) = true := occ.2.2.2.2.2.2.1
    have deep : b.frame.origin.length < L + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
    refine (Lineage.equal under ?_).symm
    rw [starts.2.2.2.2.1, starts.1, edge, List.length_append, List.length_append, level]
    exact deep

/-- No strand is below the running member. -/
theorem nothing_below (h : Runner c env J T L n os o x st k) {t : StrandId} (here : Present n t)
    (under : x.id <+: t) : t = x.id := by
  obtain ⟨_, edge⟩ := h.waiter.members _ h.listed
  exact none_under h.stage.all h.stage.reach h.stage.live edge h.waiter.level h.look
    ((state h).member h.look h.taken) here under

/-- Each activation below the member is one it holds. -/
theorem held_own (h : Runner c env J T L n os o x st k) {a : ActId} (there : a ∈ n.store.acts)
    (own : x.id <+: a.1) : a ∈ x.activations := by
  have used : Reserved n a.1 :=
    ((FrameStep.inv_reaches h.stage.reach (FrameStep.inv_start c)).acts a there).2
  have owner : Owner n x.id a.1 := by
    refine ⟨used, own, fun t ht pre => ?_⟩
    rcases Nat.le_total t.length x.id.length with le | le
    · exact Lineage.shorter pre own le
    · rw [nothing_below h ht (Lineage.shorter own pre le)]
      exact self _
  rw [activations_held]
  have inner : a.1 ≠ [] := by
    obtain ⟨_, edge⟩ := h.waiter.members _ h.listed
    intro root
    rw [root, edge] at own
    simp at own
  rcases StrandOrigins.holder h.stage.reach there inner owner h.look with held | ⟨_, done⟩
  · exact held
  · rw [h.live] at done
    cases done

/-- A root in no other open site is in none, where it is not in the member's. -/
theorem off_sites (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os) {p : Place}
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (off : ¬ o.region p.root) : ∀ q ∈ os, ¬ q.region p.root := by
  intro q hq
  by_cases same : q.site.starter.id = o.site.starter.id
  · rw [nodup_inj h.stage.sites.distinct q hq o mem same]
    exact off
  · obtain ⟨w, wq, _⟩ := h.stage.waiter hq
    have ord := h.stage.all.ordinary h.stage.reach h.stage.live
    obtain ⟨z, _, ctx, apart⟩ := contexts_apart h.stage.all b.path h.stage.live h.waiter wq
      (fun e => same (by rw [← h.waiter.id, ← wq.id, e]))
    refine (wq.covers h.stage.all h.stage.reach h.stage.live).untouched ord h.look h.live
      (fun alike => apart ?_) loc held
    exact (h.waiter.side (state h) ord ctx (a := (x.id, 0)) (.inl ⟨x.id, h.listed, self _⟩)).trans (alike z ctx).symm

/-- Above and below agree at a place of another strand's that is in no sibling
and keeps off the cells. -/
theorem outer_agrees (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) {p : Place} (site : ReplayKeep.OnSite o.site (· ∈ o.parts) x.id p)
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (apart : ∀ a name, p.root = .binding a name → ∀ z ∈ o.ids, ¬ z <+: a.1) :
    PlaceAgrees m.store n.store p := by
  by_cases reg : o.region p.root
  · obtain ⟨q, red, roots, acts⟩ := lowered b mem first
    obtain ⟨root, live⟩ := lowered_root roots acts reg (copy_free fun z hz _ root => apart _ _ root z hz (self _))
      (own_free h fun _ _ root => apart _ _ root _ h.listed)
    have put : PlaceAgrees m.store (filled o x q.store) p := ReplayEdits.agrees_of_root root live
    have fill : PlaceAgrees q.store (filled o x q.store) p :=
      fold_apart (to := fun X : CellPart => o.site.starter.reached X.cell)
        (v := fun X : CellPart => o.varied.store.get? (X.copy (x.id, 0))) o.parts q.store fun X hX =>
          ReplayKeep.overlaps_symm (site.apart (h.waiter.inside X hX))
    obtain ⟨st', q', look, cells, rfl⟩ := reduced_some.mp red
    cases Option.some.inj (h.known.look.symm.trans look)
    have joined : PlaceAgrees n.store q'.store p := by
      refine SerialJoins.agrees_cells cells fun cl hc => ?_
      rw [h.known.redirect]
      exact ReplayKeep.overlaps_symm (site.apart (joinedParts_in hc))
    have dropped : PlaceAgrees q'.store (q'.dropActivations (ended o n)).store p := by
      refine ReplayEdits.agrees_of_root (SerialJoins.dropped_other fun a ha name root => ?_).symm
        (exists_like fun a name root => ?_)
      · obtain ⟨z, hz, rfl⟩ := ended_mem ha
        exact apart _ _ root z hz (self _)
      · rw [StrandOrigins.mem_dropAll]
        refine ⟨fun there => ⟨there, fun gone => ?_⟩, fun both => both.1⟩
        obtain ⟨z, hz, rfl⟩ := ended_mem gone
        exact apart _ _ root z hz (self _)
    exact StorePut.agrees_trans put (StorePut.agrees_symm
      (StorePut.agrees_trans joined (StorePut.agrees_trans dropped fill)))
  · have off := off_sites h b mem loc held reg
    refine ReplayEdits.agrees_of_root (b.holds.roots _ off) (exists_like fun a name root => ?_)
    refine b.holds.acts a ?_
    rw [root] at off
    exact off

/-- The starter's store holds, at a place the member's step accesses, what the
run `varied` holds there. -/
theorem same_at (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) {p : Place} (site : ReplayKeep.OnSite o.site (· ∈ o.parts) x.id p)
    (copies : p.root.copyOf x.id → ∃ i, i < o.site.cells.length ∧ p.root = (copyPlace (x.id, 0) i).root)
    (live : ∀ a name, p.root = .binding a name → a ∈ o.varied.store.acts)
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (apart : ∀ a name, p.root = .binding a name → ¬ x.id <+: a.1 → ∀ z ∈ o.ids, ¬ z <+: a.1)
    (agree : (∀ a name, p.root = .binding a name → ¬ x.id <+: a.1) → PlaceAgrees n.store o.actual.store p) :
    PlaceProjects m.store (o.site.onStack x.id p) o.varied.store p := by
  have start := beside_start h b mem first
  rcases ReplayKeep.placeCases h.waiter.inside site with ⟨X, rest, hX, eq, stack⟩ | ⟨notCopy, stack⟩
  · rw [stack]
    have cell : PlaceProjects m.store
        ⟨(o.site.starter.reached X.cell).root, (o.site.starter.reached X.cell).path ++ rest⟩
        o.varied.store ⟨(X.copy (x.id, 0)).root, (X.copy (x.id, 0)).path ++ rest⟩ :=
      SerialBeside.projects_below (start.cells X hX) rest
    rw [← eq] at cell
    exact cell
  rw [stack]
  refine SerialBeside.projects_of_agrees ?_
  by_cases own : ∃ a name, p.root = .binding a name ∧ x.id <+: a.1
  · obtain ⟨a, name, root, own⟩ := own
    have mine := held_own h ((own_acts h own).mpr (live a name root)) own
    obtain ⟨acts, same⟩ := start.own a mine
    refine ReplayEdits.agrees_of_root ?_ (exists_like fun a' name' root' => ?_)
    · rw [root]
      refine same name fun copy => ?_
      obtain ⟨j, hj, at'⟩ := copies (by rw [root]; exact copy)
      exact notCopy j hj at'
    · rw [root] at root'
      cases root'
      exact acts
  · have out : ∀ a name, p.root = .binding a name → ¬ x.id <+: a.1 :=
      fun a name root pre => own ⟨a, name, root, pre⟩
    have runs : PlaceAgrees o.actual.store o.varied.store p := by
      refine ReplayEdits.agrees_of_root ?_ (exists_like fun a name _ => by rw [h.twin.acts])
      exact (h.twin.reads ⟨p.root, []⟩ out).symm
    exact StorePut.agrees_trans
      (outer_agrees h b mem first site loc held fun a name root => apart a name root (out a name root))
      (StorePut.agrees_trans (agree out) runs)

end

end Kernel.SerialMemberPlaces
