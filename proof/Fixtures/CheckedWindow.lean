import Whitefoot.TypeProof.Subscripts
import Fixtures.ComparedCalls
import Whitefoot.DescribeProof.EntryArguments

/-! # A direct comparison at the call, then at the installed arguments

Both references select the same window. Check each observation against a
single row entry and use the caller's comparison for the pairs. -/

namespace ComparedCalls.Grow.CheckedWindow

open Kernel Probe.Calls RelProbe StateProbe DescribeProof.EntryArguments

private def val := caller.val (machine filled) frame
private def target (x : String) : Option Sel :=
  if x = "a" ∨ x = "b" then some (.one (pl "w")) else none

private def steps (ss : List RStep) : List (StepR FTy) :=
  ss.map fun s => match s with
    | .index i => .index .record (symIx i)
    | .part p => .part .record p
    | .measure "len" => .measure Layout.len
    | s => stepOf s

private theorem paths : DirectPaths caller (machine filled) frame "main" 0 (site "w" "w") (callee row)
    atCall val (fun _ => loc "w") target where
  cells := rfl
  chosenArg := by
    intro x ps arg
    obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp arg
    have mem := List.mem_of_getElem? hit
    simp [site] at mem
    subst ps
    exact List.mem_cons_self
  operand := by
    intro x u eq
    unfold target at eq
    split at eq
    · rename_i h
      cases eq
      rcases h with rfl | rfl <;>
        exact ⟨[loc "w"], .path ⟨.binding "w", []⟩, .one (pl "w"), rfl, rfl, ⟨rfl, rfl, rfl⟩, .refl _⟩
    · cases eq
  rooted := by
    intro c x ts eq
    change some (Loc.path ⟨c.root, steps c.steps⟩) = _ at eq
    exact (RPlace.mk.inj (Loc.path.inj (Option.some.inj eq))).1
  suffix := by
    intro w c q x ts l sub _ res hl
    change some (Loc.path ⟨c.root, steps c.steps⟩) = _ at res
    obtain rfl : steps c.steps = ts := (RPlace.mk.inj (Loc.path.inj (Option.some.inj res))).2
    change some (Loc.path (Ty := FTy) ⟨.binding "w", []⟩) = some l at hl
    cases hl
    cases sub with
    | read rd own mem => cases mem
    | row e mem =>
      change e ∈ row at mem
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at mem
      refine ⟨steps e.steps, ?_, rfl, ?_, ?_⟩
      · rcases mem with rfl | rfl | rfl <;> exact ⟨.inl rfl, trivial⟩
      · rcases mem with rfl | rfl | rfl <;> rfl
      · intro k
        cases k with
        | zero => exact ⟨0, rfl⟩
        | succ n =>
          refine ⟨1, ?_⟩
          rcases mem with rfl | rfl | rfl <;>
            simp only [steps, ent, List.map_cons, List.map_nil, List.take_succ_cons, List.take_nil] <;> rfl

open RegionReads StateProof.EntryApart

private theorem lawful : LawfulCells atCall.tc := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, (fun _ h => nomatch h),
    fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro _ _ h c n le i k hi hk eq
    exact slotMapInjective (some h) c n (by omega) le i k hi hk eq
  · intro _ _ h c
    exact ⟨fun i hi => Nat.mod_lt (h + i) (by omega),
      fun i k hi hk => slotMapInjective (some h) c c (by omega) (Nat.le_refl _) i k hi hk⟩

private theorem formed : (signature reads).formed = true := by decide +kernel

private theorem known_cases {r : String} {d : FormalReads}
    (h : (r, d) ∈ (entryRoots (setting reads) (signature reads)).known) :
    d = aReads ∨ d = bReads := by
  obtain ⟨x, ty, _, mem, _, rfl⟩ := known_param formed h
  rcases reference_param x ty mem with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

private theorem positions : EntryPositionsRead (setting reads) (callee row) atCall val
    (signature reads) (roots reads) (store filled) where
  positions := by
    intro r d h w c p mem res i step t n s hs ht pair e he _
    rcases known_cases h with rfl | rfl
    · obtain rfl : e = Term.name "i" := List.mem_singleton.mp he
      change (w, c) ∈ [(false, ⟨.refParam "a", [.index "i"]⟩),
        (true, ⟨.refParam "b", [.part .next]⟩), (true, ⟨.refParam "b", [.measure "len"]⟩)] at mem
      change some (Loc.path ⟨c.root, steps c.steps⟩) = some (.path p) at res
      cases res
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        cases i <;> simp [steps] at hs ht <;> subst step <;> subst t <;> cases pair
      refine ⟨fun _ => rfl, fun k hk => ?_, fun _ _ => rfl⟩
      exact Int.ofNat_inj.mp (Option.some.inj (show some ((val (symIx "i") : Nat) : Int) = some (k : Int) from hk))
    · cases he
  counted := by
    intro r d h a ha n hn
    rcases known_cases h with rfl | rfl
    · obtain rfl : a = { path := [.index "i"] } := List.mem_singleton.mp ha
      obtain rfl : n = "i" := List.mem_singleton.mp hn
      exact ⟨0, rfl⟩
    · change a ∈ [({ path := [], selection := .window "next" } : RowRegion),
        { path := [], selection := .measure "len" }] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> cases hn
  known := by
    intro r d h _ mem
    rcases known_cases h with rfl | rfl <;> cases mem

private def refEntry (x : String) : RootEntry (setting reads).toRelSetting :=
  { name := x, root := rootOf x, held := .ref (pl "w"), ty := T.ref window }

private theorem captures : Captures (signature reads) (store filled) (roots reads) := by
  intro x ty mem t ref
  rcases reference_param x ty mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    change some window = some t at ref <;> cases ref
  · exact ⟨refEntry "a", .one (pl "w"), pl "w", rfl, rfl, by decide +kernel, rfl⟩
  · exact ⟨refEntry "b", .one (pl "w"), pl "w", rfl, rfl, by decide +kernel, rfl⟩

private def rt (_ : Root) := some FTy.record

private theorem fits : ∀ z ∈ (Sel.one (pl "w")).places, ∀ c b v, z.covers c = true →
    RowEdit.addressTy atCall.tc (store filled) rt c = some b → ownedAt (store filled) c = some v →
    ∃ n, fitsF atCall.tc n b v [] = true := by
  intro z hz
  obtain rfl : z = pl "w" := List.mem_singleton.mp hz
  rintro ⟨root, path⟩ b v cov addr got
  obtain rfl : root = rootOf "w" := (ov_covers_iff.mp cov).1
  cases path with
  | nil =>
    change some FTy.record = some b at addr
    cases addr
    cases got
    exact ⟨4, by decide +kernel⟩
  | cons i rest =>
    cases rest with
    | nil => cases addr
    | cons j tail =>
      change (if i == Layout.slots then RowEdit.route atCall.tc (store filled)
        ((pl "w").below [i, j]) .u64 tail else none) = some b at addr
      split at addr
      · rename_i eq
        obtain rfl := eq_of_beq eq
        cases tail with
        | cons => cases addr
        | nil =>
          change some FTy.u64 = some b at addr
          cases addr
          cases j with
          | zero => cases got
          | succ j =>
            cases j with
            | zero => cases got; exact ⟨1, by decide +kernel⟩
            | succ j => cases j <;> cases got
      · cases addr

private theorem operands : OperandTypes (signature reads) typeOf (callee row) atCall rt
    (store filled) (roots reads) := by
  intro x ty mem p hp name e y q found _ _ sel
  change p ∈ [refP "a", refP "b", valP "i", valP "j"] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases reference_param x ty mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change some (refEntry "a") = some e at found
    cases found
    change some (Sel.one (pl "w")) = some y at sel
    cases sel
    rcases hp with rfl | rfl | rfl | rfl <;> simp [refP, valP] at name
    exact ⟨.record, rfl, (fun _ _ _ h => nomatch h), fits,
      fun _ hz => by cases List.mem_singleton.mp hz; exact .inl rfl⟩
  · change some (refEntry "b") = some e at found
    cases found
    change some (Sel.one (pl "w")) = some y at sel
    cases sel
    rcases hp with rfl | rfl | rfl | rfl <;> simp [refP, valP] at name
    exact ⟨.record, rfl, (fun _ _ _ h => nomatch h), fits,
      fun _ hz => by cases List.mem_singleton.mp hz; exact .inl rfl⟩

private theorem typed : ArgumentsTyped (signature reads) (roots reads) (callee row) atCall rt val
    (store filled) (targetOf (σ := setting reads) (roots reads)) := by
  intro r d h e ty _ _ _ found ref _
  rcases known_cases h with rfl | rfl
  · change some (refEntry "a") = some e at found
    cases found
    change some window = some ty at ref
    cases ref
    decide +kernel
  · change some (refEntry "b") = some e at found
    cases found
    change some window = some ty at ref
    cases ref
    decide +kernel

private theorem targets : targetOf (σ := setting reads) (roots reads) = target := by
  funext x
  by_cases ha : x = "a"
  · subst x; rfl
  by_cases hb : x = "b"
  · subst x; rfl
  by_cases hi : x = "i"
  · subst x; rfl
  by_cases hj : x = "j"
  · subst x; rfl
  simp [targetOf, roots, passed, target, Ne.symm ha, Ne.symm hb, ha, hb, Ne.symm hi, Ne.symm hj]

/-- Keep the caller, actual declaration and store fixed when changing
just the read attributed to the parameter. -/
def occurrenceRead (rs : List RowRegion) : Prop :=
  SuppliedRegions (signature rs) typeOf (callee row) atCall ∧
  ReadAt caller (machine filled) frame "main" 0 (site "w" "w") (callee row) (callee row)
    (signature rs) typeOf atCall (roots rs)

theorem original_read : occurrenceRead reads := by
  refine ⟨listed, rt, val, fun _ => loc "w", positions, operands, ?_, .inl rfl⟩
  rw [targets]
  exact paths

theorem changed_read :
    ArgumentsApart caller (machine filled) frame "main" 0 (site "w" "w") (callee row) (args 0 1) ∧
    (setting reads).rowWrites "grow" = (setting lengthRead).rowWrites "grow" ∧
    (comparisonParts (setting lengthRead) (signature lengthRead) (store filled) (roots lengthRead)).isSome = true ∧
    comparedApart (setting lengthRead) (signature lengthRead) (store filled) (roots lengthRead) = false ∧
    ¬ occurrenceRead lengthRead :=
  ⟨apart, rfl, changed.2.1, changed.2.2, fun bad => length_not_listed bad.1⟩

private theorem at_caller :
    comparedApart (setting reads) (signature reads) (machine filled).store (roots reads) = true := by
  have parts := supplied_parts (σ := setting reads) (sig := signature reads) (params := roots reads)
    (rt := rt) typed lawful formed original_read.1 positions captures operands
  rw [targets] at parts
  exact direct_apart (σ := setting reads) (sig := signature reads) (params := roots reads)
    (m := machine filled) apart.toComparedPathsApart paths parts

theorem direct_entry : comparedApart (setting reads) (signature reads) arrival.entry
    (entryFrame (setting reads) (signature reads) arrival).roots = true := by
  have result := at_caller
  unfold comparedApart at result ⊢
  rw [← installed_comparison]
  exact result

end ComparedCalls.Grow.CheckedWindow
