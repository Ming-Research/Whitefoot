module

public import Whitefoot.CalleeStack

/-! # Replacing a strand and installing a site's children -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep StrandOrigins DescribeProof.MemberStacks

variable {ms : Ledger} {c : Started SiteCode} {m n : Machine SourcePt} {x t : Strand SourcePt}
  {p : Option (Frame SourcePt)} {f : Frame SourcePt} {fs : Frames} {s : StrandId}

theorem found_id (look : m.strand? s = some x) : x.id = s :=
  by
    have found : m.strands.find? (·.id == s) = some x := look
    have eq := List.find?_some found
    simpa using eq

theorem Aligned.keep (ok : Aligned ms c m) (same : n.strands = m.strands) : Aligned ms c n := by
  unfold Aligned Waiting Machine.strand? at *
  rw [same]
  exact ok

/-- A parent cannot advance while one of its joined children is running. -/
def Free (m : Machine SourcePt) (x : Strand SourcePt) : Prop :=
  x.pending = [] → ∀ ids cells q, x.mode = .joining ids cells q → waitingAtJoin m ids = none

theorem free_run (m : Machine SourcePt) (run : x.mode = .run) : Free m x := by
  intro _ _ _ _ eq
  rw [run] at eq
  cases eq

theorem append_lookup {more : List (Strand SourcePt)} (same : n.strands = m.strands ++ more)
    (look : m.strand? s = some x) : n.strand? s = some x := by
  simp only [Machine.strand?, same, List.find?_append, show m.strands.find? (·.id == s) = some x from look]
  rfl

theorem Aligned.install {more : List (Strand SourcePt)} (ok : Aligned ms c m) (look : m.strand? x.id = some x)
    (free : Free m x) (live : t.completed = false → x.completed = false) (wait : Waiting m x p)
    (same : n.strands = m.strands ++ more)
    (id : t.id = x.id) (member : t.member = x.member) (starter : t.starter = x.starter)
    (fits : Fits ms c p t)
    (born : ∀ z ∈ more, z.id ≠ t.id → ∃ q, Waiting (n.setStrand t) z q ∧ Fits ms c q z) :
    Aligned ms c (n.setStrand t) := by
  have here := strand?_setStrand_self n id (append_lookup same look)
  intro i z found
  by_cases self : i = t.id
  · rw [self, id, here] at found
    cases found
    refine ⟨p, ?_, fits⟩
    refine ⟨fun no => wait.1 (member.symm.trans no), ?_⟩
    intro mem active
    obtain ⟨ne, par, h, rest, ids, cells, q, parent, data⟩ := wait.2 (member ▸ mem) (live active)
    rw [starter, id]
    exact ⟨ne, par, h, rest, ids, cells, q,
      (strand?_setStrand_other n (by rw [id]; exact ne)).trans (append_lookup same parent), data⟩
  rw [strand?_setStrand_other n self] at found
  have zi := found_id found
  cases old : m.strand? i with
  | none =>
    unfold Machine.strand? at old found
    rw [same, List.find?_append, old] at found
    exact born z (List.mem_of_find?_eq_some (show more.find? (·.id == i) = some z from found))
      (zi ▸ self)
  | some v =>
    obtain rfl := Option.some.inj ((append_lookup same old).symm.trans found)
    obtain ⟨q, parent, ready⟩ := ok i v old
    refine ⟨q, ⟨parent.1, ?_⟩, ready⟩
    intro mem active
    obtain ⟨ne, par, h, rest, ids, cells, next, atParent, alive, empty, frames, head, joins, child⟩ :=
      parent.2 mem active
    have apart : v.starter ≠ t.id := by
      intro eq
      rw [eq, id, look] at atParent
      cases atParent
      rw [zi] at child
      have done := waited (free empty _ _ _ joins) child old
      simp [active] at done
    exact ⟨ne, par, h, rest, ids, cells, next,
      (strand?_setStrand_other n apart).trans (append_lookup same atParent), alive, empty, frames, head, joins, child⟩

structure Moving (ms : Ledger) (c : Started SiteCode) (m : Machine SourcePt) (x : Strand SourcePt)
    (p : Option (Frame SourcePt)) : Prop where
  ok : Aligned ms c m
  look : m.strand? x.id = some x
  free : Free m x
  live : x.completed = false
  wait : Waiting m x p
  fits : Fits ms c p x

theorem Moving.set (mv : Moving ms c m x p) (same : n.strands = m.strands)
    (id : t.id = x.id) (member : t.member = x.member) (starter : t.starter = x.starter) (fits : Fits ms c p t) :
    Aligned ms c (n.setStrand t) :=
  mv.ok.install (more := []) mv.look mv.free (fun _ => mv.live) mv.wait (by simpa using same)
    id member starter fits (by simp)

theorem Stack.rest (stack : Stack ms c p (f :: fs)) : Stack ms c p fs :=
  ⟨fun l before ch => (stack.extend l before ch).rest,
    fun g hg => stack.tags g (List.mem_cons_of_mem _ hg), stack.homes.2, stack.seats.2.2⟩

theorem Stack.onward (stack : Stack ms c p (f :: fs)) {g : Frame SourcePt}
    (act : g.act = f.act) (origin : g.origin = f.origin)
    (good : c.code.Good g.point) (same : SameRole g.point f.point) :
    Stack ms c p (g :: fs) := by
  refine ⟨fun l before ch => (stack.extend l before ch).resume good act origin same.1,
    List.forall_mem_cons.mpr ⟨?_, stack.rest.tags⟩, ?_, ?_⟩
  · simpa only [Tagged, FirstOf, same.1, act] using stack.tags f List.mem_cons_self
  · exact ⟨fun w eq => stack.homes.1 w (same.2.symm.trans eq), stack.homes.2⟩
  · obtain ⟨seat, body, rest⟩ := stack.seats
    have read := same_read act same.1
    refine ⟨⟨by rw [act, origin]; exact seat.act, by rw [read, origin]; exact seat.read, fun w eq => ?_⟩, ?_, rest⟩
    · rw [origin]
      exact seat.seen w (same.2.symm.trans eq)
    · rw [read]
      rcases body with ⟨h, here, eq⟩ | parent
      · rcases List.mem_cons.mp here with rfl | below
        · exact .inl ⟨g, List.mem_cons_self, act.trans eq⟩
        · exact .inl ⟨h, List.mem_cons_of_mem _ below, eq⟩
      · exact .inr parent

theorem Stack.top (stack : Stack ms c p (f :: fs)) {g : Frame SourcePt}
    (good : c.code.Good g.point) (plain : g.point.memberOf = none) (origin : g.origin = f.origin)
    (act : g.act.1 = g.origin) (new : ¬ FirstOf ms g) : Stack ms c p (g :: f :: fs) := by
  refine ⟨?_, List.forall_mem_cons.mpr ⟨Tagged.body plain new, stack.tags⟩, Homes.free plain stack.homes,
    Seats.free plain act stack.seats⟩
  intro l before ch
  have old := stack.extend l before ch
  exact fresh good plain (by rw [origin]; exact old.below) old

theorem Stack.single (good : c.code.Good f.point) (plain : f.point.memberOf = none)
    (act : f.act.1 = f.origin) (new : ¬ FirstOf ms f) : Stack ms c none [f] := by
  refine ⟨?_, fun g hg => (List.mem_singleton.mp hg).symm ▸ Tagged.body plain new, Homes.free plain True.intro,
    Seats.free plain act True.intro⟩
  intro l before ch
  rcases before with rfl | ⟨_, _, _, eq⟩
  · exact fresh good plain (by simp [BelowOrigin]) ch
  · cases eq

def Listed (ms : Ledger) (o : StrandId) (base len : Nat) : Prop :=
  ∀ j, base ≤ j → j < base + len → ∃ k, (o ++ [j], k) ∈ ms

theorem Listed.next {o : StrandId} {d len : Nat} (ls : Listed ms o d (len+1)) :
    Listed ms o (d+1) len := fun j lo hi => ls j (by omega) (by omega)

theorem Stack.children (stack : Stack ms c p (f :: fs)) (es : Launch.Entries SourcePt) (d : Nat)
    (roles : ∀ e ∈ es, c.code.Good e.1 ∧ Wraps f.readAct e.1)
    (saved : ∀ e ∈ es, SavedAt f e.1) (ls : Listed ms f.origin d es.length) :
    Stack ms c p (ReplayEffects.orderedFrames f.origin d es ++ f :: fs) := by
  refine ⟨?_, ?_, stack.homes.ordered es saved d, stack.seats.ordered es (fun e he => (roles e he).2) saved d⟩
  · intro l before ch
    rw [List.append_assoc]
    exact (ordered (stack.extend l before ch) _ rfl es roles d).1
  clear saved
  induction es generalizing d with
  | nil => exact stack.tags
  | cons e es ih =>
    obtain ⟨q,args⟩ := e
    rw [List.length_cons] at ls
    simp only [ReplayEffects.orderedFrames, List.cons_append]
    refine List.forall_mem_cons.mpr ⟨?_, ih (d+1) (fun e he => roles e (List.mem_cons_of_mem _ he)) ls.next⟩
    apply Tagged.member (a := f.readAct)
    · exact (roles (q,args) List.mem_cons_self).2
    · exact ⟨rfl, ls d (Nat.le_refl _) (by omega)⟩

theorem Stack.child (good : c.code.Good f.point) {g : Frame SourcePt} (role : Wraps g.readAct f.point)
    (saved : SavedAt g f.point) (pre : g.origin <+: f.origin) (seat : Seated g)
    (act : f.act.1 = f.origin) (first : FirstOf ms f) : Stack ms c (some g) [f] := by
  refine ⟨?_, fun v hv => (List.mem_singleton.mp hv).symm ▸ Tagged.member role first,
    ⟨fun _ inside _ _ mem => .inr ⟨g, rfl, saved.fromStarter inside mem⟩, True.intro⟩,
    seat.launched act role saved pre, .inr ⟨g, rfl, ?_⟩, True.intro⟩
  rotate_left
  · obtain ⟨_, _, entry⟩ := role
    exact (readAct_of_some entry).symm
  intro l before ch
  rcases before with rfl | ⟨h, rest, rfl, eq⟩
  · exact ⟨good, by simp [BelowOrigin], by simp, ch⟩
  · cases eq
    exact wrap good role pre ch

end Kernel.CalleeRows
