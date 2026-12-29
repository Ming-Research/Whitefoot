import Whitefoot.CalleeStack

/-! # Replacing a strand and installing a site's children -/

namespace Kernel.CalleeRows

open FrameStep StrandOrigins DescribeProof.MemberStacks

variable {c : Started SiteCode} {m n : Machine SourcePt} {x t : Strand SourcePt}
  {p : Option (Frame SourcePt)} {f : Frame SourcePt} {fs : Frames} {s : StrandId}

theorem found_id (look : m.strand? s = some x) : x.id = s :=
  by
    have found : m.strands.find? (·.id == s) = some x := look
    have eq := List.find?_some found
    simpa using eq

theorem Aligned.keep (ok : Aligned c m) (same : n.strands = m.strands) : Aligned c n := by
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

theorem Aligned.install {more : List (Strand SourcePt)} (ok : Aligned c m) (look : m.strand? x.id = some x)
    (free : Free m x) (live : t.completed = false → x.completed = false) (wait : Waiting m x p)
    (same : n.strands = m.strands ++ more)
    (id : t.id = x.id) (member : t.member = x.member) (starter : t.starter = x.starter)
    (fits : Fits c p t)
    (born : ∀ z ∈ more, z.id ≠ t.id → ∃ q, Waiting (n.setStrand t) z q ∧ Fits c q z) :
    Aligned c (n.setStrand t) := by
  have here := strand?_setStrand_self n id (append_lookup same look)
  intro i z found
  by_cases self : i = t.id
  · rw [self, id, here] at found
    cases found
    refine ⟨p, ?_, fits⟩
    intro mem active
    obtain ⟨ne, par, h, rest, ids, cells, q, parent, data⟩ := wait (member ▸ mem) (live active)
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
    refine ⟨q, ?_, ready⟩
    intro mem active
    obtain ⟨ne, par, h, rest, ids, cells, next, atParent, alive, empty, frames, head, joins, child⟩ :=
      parent mem active
    have apart : v.starter ≠ t.id := by
      intro eq
      rw [eq, id, look] at atParent
      cases atParent
      rw [zi] at child
      have done := waited (free empty _ _ _ joins) child old
      simp [active] at done
    exact ⟨ne, par, h, rest, ids, cells, next,
      (strand?_setStrand_other n apart).trans (append_lookup same atParent), alive, empty, frames, head, joins, child⟩

structure Moving (c : Started SiteCode) (m : Machine SourcePt) (x : Strand SourcePt)
    (p : Option (Frame SourcePt)) : Prop where
  ok : Aligned c m
  look : m.strand? x.id = some x
  free : Free m x
  live : x.completed = false
  wait : Waiting m x p
  fits : Fits c p x

theorem Moving.set (mv : Moving c m x p) (same : n.strands = m.strands)
    (id : t.id = x.id) (member : t.member = x.member) (starter : t.starter = x.starter) (fits : Fits c p t) :
    Aligned c (n.setStrand t) :=
  mv.ok.install (more := []) mv.look mv.free (fun _ => mv.live) mv.wait (by simpa using same)
    id member starter fits (by simp)

theorem Stack.onward (stack : Stack c p (f :: fs)) {g : Frame SourcePt}
    (act : g.act = f.act) (origin : g.origin = f.origin)
    (good : c.code.Good g.point) (same : g.point.memberOf = f.point.memberOf) :
    Stack c p (g :: fs) :=
  fun l before ch => (stack l before ch).resume good act origin same

theorem Stack.top (stack : Stack c p (f :: fs)) {g : Frame SourcePt}
    (good : c.code.Good g.point) (plain : g.point.memberOf = none) (origin : g.origin = f.origin) :
    Stack c p (g :: f :: fs) := by
  intro l before ch
  have old := stack l before ch
  exact fresh good plain (by rw [origin]; exact old.below) old

theorem Stack.single (good : c.code.Good f.point) (plain : f.point.memberOf = none) :
    Stack c none [f] := by
  intro l before ch
  rcases before with rfl | ⟨_, _, _, eq⟩
  · exact fresh good plain (by simp [BelowOrigin]) ch
  · cases eq

theorem Stack.children (stack : Stack c p (f :: fs)) (es : Launch.Entries SourcePt) (d : Nat)
    (roles : ∀ e ∈ es, c.code.Good e.1 ∧ Wraps f.readAct e.1) :
    Stack c p (ReplayEffects.orderedFrames f.origin d es ++ f :: fs) := by
  intro l before ch
  rw [List.append_assoc]
  exact (ordered (stack l before ch) _ rfl es roles d).1

theorem Stack.child (good : c.code.Good f.point) {g : Frame SourcePt} (role : Wraps g.readAct f.point)
    (pre : g.origin <+: f.origin) : Stack c (some g) [f] := by
  intro l before ch
  rcases before with rfl | ⟨h, rest, rfl, eq⟩
  · exact ⟨good, by simp [BelowOrigin], by simp, ch⟩
  · cases eq
    exact wrap good role pre ch

end Kernel.CalleeRows
