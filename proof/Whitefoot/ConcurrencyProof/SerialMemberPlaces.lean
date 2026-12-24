import Whitefoot.ConcurrencyProof.SerialMemberStart
import Whitefoot.ConcurrencyProof.SerialMemberRow
import Whitefoot.ConcurrencyProof.SerialOutsideRow

/-!
# A place the running member accesses, in the starter's store below

The starter's store holds what the run `LevelSite.varied` holds at each place
the member's step accesses, read as the starter reaches it (`same_at`): a copy
is the cell it stands for, a binding of the member's was put back from the run,
and any other place is as it is above, since no other open site is in it and
neither the site's reductions nor the copies put into its cells reach it.
-/

namespace Kernel.SerialJoins

variable {P : Type} {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId}

/-! ## What the reductions leave below a place -/

theorem agrees_write {hs : List ObjId} {p q : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n)
    (away : p.overlaps q = false) : PlaceAgrees m.store n.store q := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact StorePut.apartAgrees put away
  · cases ok

theorem agrees_cell {i : Nat} {cl : Cell} {q : Place} (ok : reduceCell m y r acts i cl = .ok n)
    (away : (cl.cell.redirectBy r.redirect).overlaps q = false) : PlaceAgrees m.store n.store q := by
  obtain ⟨p, family⟩ := cl
  cases family with
  | op e op =>
    simp only [reduceCell] at ok
    split at ok
    · split at ok
      · cases ok
      · have kept := agrees_write ok away
        rwa [FrameStep.emit_store] at kept
    · cases ok
  | mark x =>
    simp only [reduceCell] at ok
    split at ok
    · have kept := agrees_write ok away
      rwa [FrameStep.emit_store] at kept
    · cases ok
      rw [FrameStep.emit_store]
      exact (StorePut.Agrees.refl m.store q).1

/-- A join's reductions leave each place apart from the cells the same in both
stores. -/
theorem agrees_cells {q : Place} : ∀ {cells : List Cell} {m n : Machine P} {i : Nat},
    reduceCells m y r acts i cells = .ok n →
    (∀ cl ∈ cells, (cl.cell.redirectBy r.redirect).overlaps q = false) → PlaceAgrees m.store n.store q
  | [], m, n, i, ok, _ => by
    simp only [reduceCells, Except.ok.injEq] at ok
    rw [ok]
    exact (StorePut.Agrees.refl n.store q).1
  | cl :: cs, m, n, i, ok, away => by
    cases h : reduceCell m y r acts i cl with
    | error e => simp [reduceCells, h] at ok
    | ok u =>
      simp only [reduceCells, h] at ok
      exact StorePut.agrees_trans (agrees_cell h (away cl List.mem_cons_self))
        (agrees_cells ok fun c hc => away c (List.mem_cons_of_mem _ hc))

end Kernel.SerialJoins

namespace Kernel.SerialMemberPlaces

open SerialSites SerialMember SerialMemberStart Lineage

/-- A root exists in both stores where its activation does. -/
theorem exists_like {s t : Store} {r : Root}
    (acts : ∀ a name, r = .binding a name → (a ∈ s.acts ↔ a ∈ t.acts)) : s.rootExists r = t.rootExists r := by
  cases r with
  | binding a name =>
    show s.acts.contains a = t.acts.contains a
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact acts a name rfl
  | _ => rfl

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- No strand is below the running member: a member of a site inside it is of
an origin too long to be overlapped, and a context is started by none. -/
theorem nothing_below (h : Runner c env J T L m n os o x later y st k) {t : StrandId} (here : Present n t)
    (under : x.id <+: t) : t = x.id := by
  have s := state h
  obtain ⟨w, hw⟩ := here
  obtain rfl : w.id = t := foundId hw
  obtain ⟨i, edge⟩ := h.waiter.members _ h.listed
  obtain ⟨x', hx', member⟩ := h.waiter.present _ h.listed
  cases free : w.member with
  | false =>
    exfalso
    obtain ⟨d, hd, no⟩ := s.contexts w hw free x.id ⟨_, h.look⟩ under
    cases Option.some.inj (hx'.symm.trans hd)
    rw [member] at no
    cases no
  | true =>
    obtain ⟨k', tk⟩ := s.marked w hw free
    obtain ⟨b, occ, starts⟩ := SerialSites.launched h.between.all h.between.reach h.between.live w.id k' tk
    have on : (env.overlap b.frame.origin (b.before.counts b.frame.origin).sites &&
        decide (b.frame.origin.length < L + 1)) = true := occ.2.2.2.2.2.2.1
    have deep : b.frame.origin.length < L + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
    refine (Lineage.equal under ?_).symm
    rw [starts.2.2.2.2.1, starts.1, edge, List.length_append, List.length_append, h.waiter.level]
    exact deep

/-- Each activation below the member is one it holds. -/
theorem held_own (h : Runner c env J T L m n os o x later y st k) {a : ActId} (there : a ∈ n.store.acts)
    (own : x.id <+: a.1) : a ∈ x.activations := by
  have used : Reserved n a.1 :=
    ((FrameStep.inv_reaches h.between.reach (FrameStep.inv_start c)).acts a there).2
  have owner : Owner n x.id a.1 := by
    refine ⟨used, own, fun t ht pre => ?_⟩
    rcases Nat.le_total t.length x.id.length with le | le
    · exact Lineage.shorter pre own le
    · rw [nothing_below h ht (Lineage.shorter own pre le)]
      exact self _
  rw [activations_held]
  rcases StrandOrigins.holder h.between.reach there owner h.look with held | ⟨_, done⟩
  · exact held
  · rw [h.live] at done
    cases done

/-- A root in no other open site is in none, where it is not in the member's. -/
theorem off_sites (h : Runner c env J T L m n os o x later y st k) (mem : o ∈ os) {p : Place}
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (off : ¬ o.region p.root) : ∀ q ∈ os, ¬ q.region p.root := by
  intro q hq
  by_cases same : q.site.starter.id = o.site.starter.id
  · rw [nodup_inj h.between.sites.distinct q hq o mem same]
    exact off
  · obtain ⟨w, wq, _⟩ := h.between.waiter hq
    have ord := h.between.all.ordinary h.between.reach h.between.live
    obtain ⟨z, _, ctx, apart⟩ := contexts_apart h.between.all h.between.path h.between.live h.waiter wq
      (fun e => same (by rw [← h.waiter.id, ← wq.id, e]))
    refine (wq.covers h.between.all h.between.reach h.between.live).untouched ord h.look h.live
      (fun alike => apart ?_) loc held
    exact (h.waiter.side (state h) ord ctx (a := (x.id, 0)) (.inl ⟨x.id, h.listed, self _⟩)).trans (alike z ctx).symm

/-- Above and below agree at a place of another strand's that is in no sibling
and keeps off the cells. -/
theorem outer_agrees (h : Runner c env J T L m n os o x later y st k) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) {p : Place} (site : ReplayKeep.OnSite o.site x.id p)
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (apart : ∀ a name, p.root = .binding a name → ∀ z ∈ o.ids, ¬ z <+: a.1) :
    PlaceAgrees m.store n.store p := by
  by_cases reg : o.region p.root
  · obtain ⟨q, red, roots, acts⟩ := lowered h mem first
    have notCopy : copyRoot o p.root = false := by
      cases test : copyRoot o p.root with
      | false => rfl
      | true =>
        exfalso
        unfold copyRoot at test
        split at test
        · rename_i z name root
          exact apart _ _ root z (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1) (self _)
        · cases test
    have notOwn : SerialSites.ownRoot x p.root = false := by
      cases test : SerialSites.ownRoot x p.root with
      | false => rfl
      | true =>
        exfalso
        unfold SerialSites.ownRoot at test
        split at test
        · rename_i a name root
          exact apart _ _ root _ h.listed (h.known.own _ h.listed _ h.look a (List.contains_iff_mem.mp test))
        · cases test
    have put : PlaceAgrees m.store (filled o x q.store) p := by
      refine ReplayEdits.agrees_of_root ?_ (exists_like fun a name root => ?_)
      · rw [roots _ reg, inPlace_root, notCopy, notOwn]
        simp
      · rw [filled_acts]
        refine acts a ?_
        rw [root] at reg
        exact reg
    have fill : PlaceAgrees q.store (filled o x q.store) p :=
      fold_apart (to := fun c : Nat × Cell => o.site.starter.reached c.2.cell)
        (v := fun c : Nat × Cell => o.varied.store.get? (copyPlace (x.id, 0) c.1)) _ q.store fun c hc => by
          obtain ⟨j, hj, eq⟩ := ReplayPlaces.mem_numbered.mp hc
          rw [eq]
          exact ReplayKeep.overlaps_symm (site.apart (List.getElem_mem hj))
    obtain ⟨st', q', look, cells, rfl⟩ := reduced_some.mp red
    cases Option.some.inj (h.known.look.symm.trans look)
    have joined : PlaceAgrees n.store q'.store p := by
      refine SerialJoins.agrees_cells cells fun cl hc => ?_
      rw [h.known.redirect]
      exact ReplayKeep.overlaps_symm (site.apart hc)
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
  · have off := off_sites h mem loc held reg
    refine ReplayEdits.agrees_of_root (h.between.holds.roots _ off) (exists_like fun a name root => ?_)
    refine h.between.holds.acts a ?_
    rw [root] at off
    exact off

/-- The starter's store holds, at a place the member's step accesses, what the
run `varied` holds there. -/
theorem same_at (h : Runner c env J T L m n os o x later y st k) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later) {p : Place} (site : ReplayKeep.OnSite o.site x.id p)
    (copies : p.root.copyOf x.id → ∃ i, i < o.site.cells.length ∧ p.root = (copyPlace (x.id, 0) i).root)
    (live : ∀ a name, p.root = .binding a name → a ∈ o.varied.store.acts)
    (loc : Ordinary.Local n x.id p) (held : ∀ i, p.root = .state i → i ∈ x.reach.holding)
    (apart : ∀ a name, p.root = .binding a name → ¬ x.id <+: a.1 → ∀ z ∈ o.ids, ¬ z <+: a.1)
    (agree : (∀ a name, p.root = .binding a name → ¬ x.id <+: a.1) → PlaceAgrees n.store o.actual.store p) :
    PlaceProjects m.store (o.site.onStack x.id p) o.varied.store p := by
  have start := beside_start h mem first
  rcases ReplayKeep.placeCases site with ⟨i, cl, hi, eq, stack⟩ | ⟨notCopy, stack⟩
  · rw [stack]
    have cell : PlaceProjects m.store
        ⟨(o.site.starter.reached cl.cell).root, (o.site.starter.reached cl.cell).path ++ p.path⟩
        o.varied.store ⟨(copyPlace (x.id, 0) i).root, p.path⟩ :=
      SerialBeside.projects_below (start.cells i cl hi) p.path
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
      (outer_agrees h mem first site loc held fun a name root => apart a name root (out a name root))
      (StorePut.agrees_trans (agree out) runs)

end

end Kernel.SerialMemberPlaces
