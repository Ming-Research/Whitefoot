import Fixtures.PendingRealizes
import Fixtures.PendingRun
import Whitefoot.DescribeProof.MemberFrames

/-! # The names of the pending case's frames

Each member reads the names its launching frame read, and what its function was
passed from the call that began the function. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming

/-- Whether the frame that launches a member hands it the names it reads. -/
def handsOn (e : Nat × ActId × ActId) : Bool :=
  !(e.1 == 0 || e.1 == 9 || e.1 == 11) || (head (ms e.1) (who e.1)).any fun (g : Frame SourcePt) =>
    g.point.callAct?.isNone && savedOf e.2.2 == Kernel.reaching g.point.inside g.act &&
      seenOf e.2.2 == seenNames g.point.inside g.act ((seenOf e.2.2).map (·.1)) &&
      match real.site g.point with
      | none => false
      | some (fn, i) => (prog.fn? fn).any fun f => f.body.any fun b => (b.node i).callSite?.isNone

theorem hands_on : ∀ e ∈ news, handsOn e = true := by decide +kernel

/-- What a launching frame gives the member it begins. -/
structure Hands (g : Frame SourcePt) (act : ActId) : Prop where
  uncalled : g.point.callAct? = none
  base : savedOf act = Kernel.reaching g.point.inside g.act
  seen : seenOf act = seenNames g.point.inside g.act ((seenOf act).map (·.1))
  node : ∃ fn i f b, AtNode prog real g.point fn i f b ∧ (b.node i).callSite? = none

theorem hands {j : Nat} {a act : ActId} {g : Frame SourcePt} (mem : (j, a, act) ∈ news) (which : j = 0 ∨ j = 9 ∨ j = 11)
    (at_ : head (ms j) (who j) = some g) : Hands g act := by
  have ok := hands_on _ mem
  unfold handsOn at ok
  have member : (j == 0 || j == 9 || j == 11) = true := by
    rcases which with rfl | rfl | rfl <;> rfl
  rw [Bool.or_eq_true, Bool.not_eq_true'] at ok
  rcases ok with no | ok
  · exact absurd (member.symm.trans no) (by decide)
  rw [at_] at ok
  have ok : (g.point.callAct?.isNone && savedOf act == Kernel.reaching g.point.inside g.act &&
      seenOf act == seenNames g.point.inside g.act ((seenOf act).map (·.1)) &&
      match real.site g.point with
      | none => false
      | some (fn, i) => (prog.fn? fn).any fun f => f.body.any fun b => (b.node i).callSite?.isNone) = true := ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨uncalled, base⟩, seen⟩, node⟩ := ok
  refine ⟨Option.isNone_iff_eq_none.mp uncalled, eq_of_beq base, eq_of_beq seen, ?_⟩
  cases site : real.site g.point with
  | none =>
    rw [site] at node
    cases node
  | some x =>
    obtain ⟨fn, i⟩ := x
    rw [site] at node
    obtain ⟨f, hf, node⟩ := (Option.any_eq_true _ _).mp node
    obtain ⟨b, hb, node⟩ := (Option.any_eq_true _ _).mp node
    exact ⟨fn, i, f, b, ⟨site, hf, hb⟩, Option.isNone_iff_eq_none.mp node⟩

/-- A name of a frame inside a member is its launching frame's, or its own. -/
theorem home_inside {g h : Frame SourcePt} {w : MemberAt} (H : Hands g h.act) (uncalled : h.point.callAct? = none)
    (inside : h.point.inside = some w) (base : w.base = savedOf h.act) (seen : w.seen = seenOf h.act) (x : String) :
    h.home x = g.home x ∨ h.home x = h.act := by
  let q : SourcePt := ⟨w.fn, w.region, 0, none⟩
  have adopts := (SourceNaming.Adopts.within (f := g) (w := w) (names := (seenOf h.act).map (·.1)) H.uncalled
    (base.trans H.base) (seen.trans H.seen) q h.act).2 x
  have same : SourceNaming.home h.point h.act x = SourceNaming.home (w.next q) h.act x := by
    have in_ : (w.next q).inside = some w := DescribeProof.MemberStacks.next_inside w q
    have saved : PointReading.act h.point h.act = PointReading.act (w.next q) h.act := by
      show h.point.callAct?.getD ((h.point.inside.map (·.base)).getD _) =
        (w.next q).callAct?.getD (((w.next q).inside.map (·.base)).getD _)
      rw [uncalled, inside, w.next_called q, in_]
    unfold SourceNaming.home
    rw [uncalled, inside, w.next_called q, in_, saved]
  show SourceNaming.home h.point h.act x = _ ∨ SourceNaming.home h.point h.act x = _
  rw [same]
  exact adopts

theorem homes : ∀ t, t ≤ 16 → ∀ y ∈ (ms t).strands, ∀ h ∈ y.frames, ∀ x,
    NameHome prog real termCode env ms t x (h.home x) h := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro le y hy h hh x
    have F := frame le hy hh
    cases inside : h.point.inside with
    | none => exact .localAt (SourceNaming.ordinary F.uncalled inside x) rfl
    | some w =>
      obtain ⟨base, seen, j, a, mem, before, which⟩ := F.inside w inside
      obtain ⟨st, g, begins, _⟩ := begun_at mem
      have le' : j < 16 := by omega
      have H := hands mem which (begins_at begins le').2.2
      obtain ⟨fn, i, f, b, node, none_⟩ := H.node
      have at_ : ∃ y ∈ (ms j).strands, g ∈ y.frames := by
        obtain ⟨_, _, look, _, _, rest, frames⟩ := begins.running
        exact ⟨st, List.mem_of_find?_eq_some look, by rw [frames]; exact List.mem_cons_self⟩
      obtain ⟨y', hy', hg⟩ := at_
      rcases home_inside H F.uncalled inside base seen x with eq | eq
      · rw [eq]
        exact .member ((ih j before (Nat.le_of_lt le') y' hy' g hg x).mono (Nat.le_of_lt before)) begins before node none_ eq
      · exact .localAt eq rfl

theorem names : NamesAlong prog real termCode env ms 16 where
  homes := homes
  steady t t' le le' y hy h hh y' hy' h' hh' same := by
    rw [(frame le hy hh).saved, (frame le' hy' hh').saved, same]

end MemberProbe.CopyCases.Pending
