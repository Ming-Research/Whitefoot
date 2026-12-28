import Whitefoot.DescribeProof.LedEdges
import Whitefoot.DescribeProof.RootTypes.Edges
import Whitefoot.DescribeProof.RootTypes.Fuel

/-!
# Sources of the payload steps of a match (#2191)

The arm can insert reads before the final consumption of the scrutinee.
All actions of the original evaluation remain on this transfer. Payload
steps use the scrutinee's offsets and introduce none of their own.
-/

namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting} {f : SourceFn} {as bs pre after steps : List (Act σ)}
  {m : Kernel.Matched σ} {opt : Option (Kernel.Matched σ)} {pos : SPos} {v : String} {s : Tree}

theorem PathSources.insert (old : PathSources f as) (kept : ∀ a ∈ as, a ∈ bs)
    (extra : ∀ a ∈ bs, a ∈ as ∨ UsesPath f as a) : PathSources f bs := by
  intro a mem r path place y param eq
  have src : (path ≠ [] → ∃ x, Points f x r) ∧
      ∀ i ∈ path.subscripts, Supplied as i ∧ OffsetName i := by
    rcases extra a mem with h | h
    · exact old a h r path place y param eq
    obtain ⟨root, offsets⟩ := h r path place
    exact ⟨fun _ => root y param eq, offsets⟩
  refine ⟨src.1, fun i hi => ?_⟩
  obtain ⟨⟨a, ha, out⟩, name⟩ := src.2 i hi
  exact ⟨⟨a, kept a ha, out⟩, name⟩

structure MatchSources (f : SourceFn) (as : List (Act σ)) (m : Kernel.Matched σ) : Prop where
  root : ∀ r, m.root = some r → FromPath f as r m.path
  hold : ∀ a ∈ m.hold, UsesPath f as a
  drop : ∀ a ∈ m.drop, UsesPath f as a

theorem value_sources (x : String) (p : SPos) (name : String) :
    MatchSources f as (.value (binderName x p) name) := by
  constructor
  · intro r eq
    cases eq
    exact ⟨fun y _ e => absurd e (RootTypes.binder_no_referent x y p), by simp [SPath.subscripts, Kernel.Matched.value]⟩
  all_goals
    intro a mem
    cases List.mem_singleton.1 mem
    intro _ _ h
    cases h

theorem MatchSources.payload (src : MatchSources f as m) {name tag field : String} {a : Act σ}
    (made : m.payload name tag field = some a) : UsesPath f as a := by
  have path : ∀ r, m.root = some r → FromPath f as r (m.path ++ [.payload tag field]) := by
    intro r eq
    obtain ⟨direct, subs⟩ := src.root r eq
    exact ⟨direct, by simpa [SPath.subscripts] using subs⟩
  unfold Kernel.Matched.payload at made
  split at made
  · next root _ eq =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 made
    intro _ _ h
    cases h
    exact path r (eq.trans hr)
  · next ref root _ eq =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
    intro _ _ h
    cases h
    exact path root eq
  · split at made
    · cases made
      intro _ _ h
      cases h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
      intro _ _ h
      cases h

theorem arm_sources (old : PathSources f (pre ++ after))
    (matched : ∀ m, opt = some m → MatchSources f (pre ++ after) m)
    (made : RootTypes.ArmStep s pos v after opt steps) : PathSources f (pre ++ steps) := by
  obtain ⟨_, _, _, _, _, rfl | ⟨m, _, _, takes, eq, _, rfl, each⟩⟩ := made
  · apply old.insert
    · intro a mem
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.imp_right Or.inr
    · intro a mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with h | rfl | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (fun _ _ h => by cases h)
      · exact .inl (List.mem_append_right _ h)
  have src := matched m eq
  apply old.insert
  · intro a mem
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right fun h => .inr (.inl (.inl (.inr h)))
  · intro a mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with h | rfl | (((h | h) | h) | h) | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr (fun _ _ h => by cases h)
    · exact .inr (src.hold a h)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, _, _, got, rfl⟩ := each l hl
      exact .inr (src.payload got)
    · exact .inl (List.mem_append_right _ h)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := each l hl
      exact .inr (fun _ _ h => by cases h)
    · exact .inr (src.drop a h)

end Kernel.LedAlike
