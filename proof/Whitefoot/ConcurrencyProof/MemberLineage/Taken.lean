import Whitefoot.ConcurrencyProof.MemberLineage.InOrder

/-! # The taken choice

The append supplies a strand for each reserved origin and the same
identities to the starter's join. The member key counts from zero,
independently of the child number at which this batch begins.
-/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {entries : List (P × List (String × Held))} {cells : List Cell} {pt : P}
  {ids : List StrandId} {eff : List Effect} {b : MemberSite P} {x : StrandId} {k : MemberKey}

def suspended (st : Strand P) (ids : List StrandId) (cells : List Cell) (pt : P) : Strand P :=
  { running st with mode := .joining ids cells pt }

theorem New.sound {s : StrandId} {reach : StrandReach} (h : New s cells reach t)
    (used : Reserved n t.id) (positive : 0 < (n.counts t.id).acts)
    (live : (t.id, 0) ∈ n.store.acts) (inherited : Redirects t.id reach.redirect) :
    Sound n t ∧ t.member = true := by
  obtain ⟨entry, eq⟩ := h
  rw [eq]
  refine ⟨⟨used, ?_, ?_, ?_, ?_, singleton entry positive used live,
    fun _ => ⟨_, _, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [Result]
  · intro d hd
    exact (List.mem_append.mp hd).elim (copies_local _ _ d) (inherited d)
  all_goals simp [Queue]

theorem New.waiting (h : New b.starter.id b.cells b.starter.reach t)
    (get : n.strand? b.starter.id = some (suspended b.starter ids b.cells b.next))
    (active : b.starter.completed = false) (listed : t.id ∈ ids)
    (all : ∀ w ∈ ids, ∃ l, b.Starts w l) :
    Waiting b n t (suspended b.starter ids b.cells b.next) ids := by
  obtain ⟨entry, eq⟩ := h
  rw [eq]
  refine ⟨rfl, get, active, rfl, rfl, listed, all, rfl, rfl, rfl, rfl,
    ⟨copies t.id b.cells, rfl⟩, ?_⟩
  intro i cl hi
  exact List.mem_append_left _ (copy_mem t.id hi)

theorem Executing.take
    (r : Executing c env last m n u st f fs (.overlap entries cells pt))
    (chosen : env.overlap f.origin (m.counts f.origin).sites = true)
    (batch : startMembers (siteStep u f.origin) st.id f.origin (m.counts f.origin).sites
      cells st.reach 0 entries = (v, ids))
    (eq : n = commit (v.setStrand (suspended st ids cells pt)) eff) :
    Advance c env last m n st.id := by
  obtain ⟨store, occ⟩ := r.launch _ _ _ rfl chosen
  let b : MemberSite P := ⟨m, st, f, entries, cells, pt, store, n⟩
  let parent := suspended st ids cells pt
  have roots := (r.quiet.store r.turn.state.roots).1
  obtain ⟨alloc, listed, extra, strands, fresh, all⟩ :=
    startBatch (m := siteStep u f.origin) roots r.inputs batch
  have a := r.allocate alloc (.refl v) eq
  rw [r.base] at listed fresh all
  have upd : Update m n parent extra := by
    refine ⟨?_, r.turn.present, ?_⟩
    · have list : v.strands = m.strands ++ extra :=
        strands.trans (congrArg (· ++ extra) r.quiet.strands)
      rw [eq]
      change (v.strands.map _) = _
      rw [list]
    · intro d hd used
      exact used.excludes (fresh _ hd).1 (self _)
  have g := a.growth upd
  have kids : ∀ z ∈ ids, Child n f.origin z := by
    intro z hz
    have new := (listed _).mp hz
    obtain ⟨child, hc, idc⟩ := all _ new
    exact ⟨idc ▸ upd.present hc, new.child⟩
  have targets : ∀ cl ∈ cells, Local f.origin cl.cell := by
    intro cl hc
    exact r.operands.places _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)
  have sound : Sound n parent := by
    have old := r.turn.ok.move g (fun _ => a.keep _)
    refine ⟨old.used, old.result, old.redirects, old.within, old.empty, old.stack,
      old.running, old.finished, by simp [parent, suspended, running, Queue],
      by simp [parent, suspended, running], by simp [parent, suspended, running], ?_⟩
    intro js cs next mode
    change Mode.joining ids cells pt = Mode.joining js cs next at mode
    cases mode
    change (∀ z ∈ ids, Child n st.origin z) ∧ (∀ cl ∈ cells, Local st.origin cl.cell)
    rw [r.origin]
    exact ⟨kids, targets⟩
  have starts : ∀ z ∈ ids, ∃ l, b.Starts z l := by
    intro z hz
    obtain ⟨i, hi, identity⟩ := (listed _).mp hz
    let key : MemberKey := ⟨f.origin, (m.counts f.origin).sites, i, true⟩
    refine ⟨key, rfl, rfl, rfl, hi, identity, ?_, ?_⟩
    · intro prior
      exact (r.turn.state.records z key prior).excludes ((listed _).mp hz) (self _)
    · apply (a.records _).mpr
      exact .inr ⟨i, hi, by simp [key, identity]⟩
  refine r.batch a upd ⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩ sound ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨new, init⟩ := fresh d hd
    have pre : f.origin <+: d.id := by
      obtain ⟨i, e⟩ := new.child
      exact ⟨[i], e.symm⟩
    obtain ⟨ok, member⟩ := init.sound (g.fresh r.stack.head.owner.used a.next new)
      (Nat.lt_of_lt_of_le (r.turn.state.positive _) (g.numbers _))
      (a.live new) (r.safe.extend pre)
    obtain ⟨key, start⟩ := starts d.id ((listed _).mpr new)
    exact ⟨ok, by simp [member], fun _ => ⟨key, start.2.2.2.2.2.2, start.2.2.1⟩⟩
  · intro z key mem absent
    obtain ⟨new, keyEq, index, identity⟩ := a.newRecord mem absent
    refine ⟨g.fresh r.stack.head.owner.used a.next new, ?_⟩
    intro taken
    have origin : key.origin = f.origin := congrArg MemberKey.origin keyEq
    have site : key.site = (m.counts f.origin).sites := congrArg MemberKey.site keyEq
    have start : b.Starts z key := by
      refine ⟨origin, ?_, taken, index, ?_, absent, mem⟩
      · rw [origin]; exact site
      · rw [origin]; exact identity
    obtain ⟨child, get⟩ := (kids _ ((listed _).mpr new)).1
    have inExtra : child ∈ extra := by
      rcases upd.classify get with rfl | ⟨prior, _⟩ | extraChild
      · have old : Present m z := by rw [← foundId get]; exact upd.existing
        exact False.elim ((r.turn.state.used old).excludes new (self _))
      · exact False.elim ((r.turn.state.used ⟨_, prior⟩).excludes new (self _))
      · exact extraChild
    have init := (fresh child inExtra).2
    have member : child.member = true := by
      obtain ⟨_, e⟩ := init
      rw [e]
    have listedChild : child.id ∈ ids := (listed _).mpr (fresh child inExtra).1
    exact ⟨b, occ, rfl, start, child, parent, ids, get, member,
      New.waiting (b := b) init upd.here r.turn.live listedChild starts⟩

theorem Executing.overlap {accs : List Access}
    (r : Executing c env last m n u st f fs (.overlap entries cells pt))
    (run : Yields n (applyControl env u (running st) f fs (.overlap entries cells pt) accs eff)) :
    Advance c env last m n st.id := by
  simp only [applyControl] at run
  split at run
  · rename_i chosen
    have same : (u.counts f.origin).sites = (m.counts f.origin).sites :=
      congrArg Counts.sites (r.quiet.count f.origin)
    change Yields n (let (v, ids) := startMembers (siteStep u f.origin) st.id f.origin
      (u.counts f.origin).sites cells st.reach 0 entries;
      StrandStep.next (v.setStrand (suspended st ids cells pt)) eff) at run
    rw [same] at chosen run
    cases batch : startMembers (siteStep u f.origin) st.id f.origin (m.counts f.origin).sites
        cells st.reach 0 entries with
    | mk w js =>
      rw [batch] at run
      exact r.take chosen batch run
  · cases batch : inOrderMembers (siteStep u f.origin) f.origin (u.counts f.origin).sites
        0 entries with
    | mk w gs =>
      change Yields n (let (v, fs') := inOrderMembers (siteStep u f.origin) f.origin
        (u.counts f.origin).sites 0 entries;
        StrandStep.next ((v.emit st.id (frameEvents fs' entries)).setStrand
          (resumeWith st (fs' ++ { f with point := pt } :: fs))) eff) at run
      rw [batch] at run
      exact r.order batch run

end Kernel.Lineage
