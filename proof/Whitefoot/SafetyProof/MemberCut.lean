module

import all Init.Data.String.Defs
public import Whitefoot.SafetyProof.MemberJudgments
public import Whitefoot.ReadProgram.ScalarReading

/-! # One cut of a member under its own judgment [PAR-1]

The member's own code, transfers and states are used throughout. A page or a
segment needs no separate measure: an act past it already carries the object
read at the same arrival (`DescriptorView`). What stays with the caller is the
interpretation at the cut and the facts of the views the queries select. -/

@[expose] public section

namespace Kernel.SoloMember
open DescribeProof

/-- The views in which the final queries of an act are asked. -/
inductive Asked {σ : StateSetting} (s : State σ) : Act σ → State σ → Prop
  | row (name r : String) (args : List String) (ty : σ.Ty) :
      Asked s (.row name r args ty) (s.bindOperands args).1
  | index {act : Act σ} {base : PathBase} {i : String} {tl : SPath} {r : State σ × Term}
      (place : act.place? = some ⟨base, .index i :: tl⟩) (len : s.lengthAt ⟨base, []⟩ = some r) :
      Asked s act (r.1.bindOperand "the offset" "the offset's version" i).1
  | ends {act : Act σ} {lo hi : String} {parent : Option String}
      (run : act.interval? = some (lo, hi, parent)) :
      Asked s act ((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
        "the upper endpoint" "the upper endpoint's version" hi).1
  | upper {act : Act σ} {lo hi ref : String} {r : State σ × Term}
      (run : act.interval? = some (lo, hi, some ref)) (len : s.lengthAt ⟨.through ref, []⟩ = some r) :
      Asked s act (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).1
  | page {x y root i : String} {path : SPath} {ty : σ.Ty} {last : Term} {r : State σ × Term × σ.Ty}
      (read : s.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name = some r) :
      Asked s (.formRange x y root path ty (.page i) last)
        (r.1.bindOperand "the page" "the page's version" i).1
  | segment {x y root i : String} {path : SPath} {ty : σ.Ty} {last : Term} {r : State σ × Term}
      (len : s.lengthAt ⟨.root root, path⟩ = some r) :
      Asked s (.formRange x y root path ty (.segment i) last)
        (r.1.bindOperand "the segment" "the segment's version" i).1

/-- Both comparisons of an interval, the second where it is taken of a run. -/
theorem intervalParts {σ : StateSetting} {derives : State σ → Obligation → Bool} {s : State σ}
    {root : String} {path : SPath} {mode : RangeMode} {lo hi : String} {parent : Option String}
    (judged : judgeRange derives s root path (.interval mode lo hi parent) = []) :
    askRel derives ((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
        "the upper endpoint" "the upper endpoint's version" hi).1
      (.cmp .le (s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).2
        ((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
          "the upper endpoint" "the upper endpoint's version" hi).2) = [] ∧
    ∀ ref, parent = some ref → ∃ r, s.lengthAt ⟨.through ref, []⟩ = some r ∧
      askRel derives (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).1
        (.cmp .le (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).2 r.2) = [] := by
  have j : askRel derives ((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
          "the upper endpoint" "the upper endpoint's version" hi).1
        (.cmp .le (s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).2
          ((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
            "the upper endpoint" "the upper endpoint's version" hi).2) ++
      (match s.lengthAt (match (generalizing := false) parent with
          | some ref => ⟨.through ref, []⟩
          | none => ⟨.root root, path⟩) with
        | some (view, len) =>
          let (view, upper) := view.bindOperand "the upper endpoint" "the upper endpoint's version" hi
          askRel derives view (rLe upper len)
        | none => [.unread "the length a run is formed in"]) = [] := judged
  obtain ⟨j1, j2⟩ := List.append_eq_nil_iff.1 j
  refine ⟨j1, ?_⟩
  intro ref hp
  subst hp
  dsimp only at j2
  cases hr : s.lengthAt ⟨.through ref, []⟩ with
  | none => rw [hr] at j2; cases j2
  | some r =>
    rw [hr] at j2
    exact ⟨r, rfl, j2⟩

/-- A page or segment that passes the member's own query is not past its
owner. The interpreted object comes with the failing act, at this arrival. -/
theorem descriptorBelow {σ : StateSetting} (laws : StateLaws σ) {s : State σ} {a : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ s a v) (fold : StoresFold a) {x y root : String} {path : SPath} {ty : σ.Ty}
    {selector : Capture} {last : Term}
    (views : ∀ t, Asked s (.formRange x y root path ty selector last) t → Instances t)
    (judged : judgeRange rowDerives s root path selector = []) :
    ¬ PastDescriptor σ s v (.formRange x y root path ty selector last) := by
  intro past
  obtain ⟨_, _, _, _, _, i, z, _, _, _, _, _, _, view, kind⟩ := past
  obtain ⟨d, sound, same⟩ := atViews laws
  rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · refine descriptor_judged laws sound cover fold view (.inl rfl) ?_
    cases hr : s.lengthAt ⟨.root root, path⟩ with
    | none => simp [judgeRange, hr] at judged
    | some r =>
      simp only [judgeRange, hr, askRel, same _ (views _ (.segment hr))]
      simpa only [judgeRange, hr, askRel] using judged
  · refine descriptor_judged laws sound cover fold view (.inr rfl) ?_
    cases hr : s.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name with
    | none => simp [judgeRange, hr] at judged
    | some r =>
      simp only [judgeRange, hr, askRel, same _ (views _ (.page hr))]
      simpa only [judgeRange, hr, askRel] using judged

/-- The reading of a judged row is one of the operation table, or a total one. -/
theorem rowOccurrence {src : Source} {prm : RowParams} {s : SiteState src} {r : String} {args : List String}
    (judged : judgeRowAct (siteStateParams src prm) rowDerives s r args = []) :
    (siteStateParams src prm).rowReading s r args = some .always ∨
    ∃ raw, readOccurrence (σ := siteStateSetting src) MT.ownedTy? s r args = some raw ∧
      (siteStateParams src prm).rowReading s r args =
        some (.occurrence (Inventory.of []) [] (withIntervals s args raw)) := by
  cases reading : (siteStateParams src prm).rowReading s r args with
  | none => simp [judgeRowAct, reading] at judged
  | some rd =>
    cases rd with
    | always => exact .inl rfl
    | occurrence inv bounds occ =>
      right
      have here : siteRowReading src s r args = some (.occurrence inv bounds occ) := reading
      unfold siteRowReading at here
      split at here
      · exfalso
        repeat' split at here
        all_goals cases here
      · obtain ⟨raw, read, eq⟩ := Option.map_eq_some_iff.mp here
        exact ⟨raw, read, congrArg some eq.symm⟩

/-- `array_filled` has a reading of its own and no row of the table. -/
theorem filledName : OpFamily.ofSpelling? "array_filled" = none := by decide +kernel

theorem alwaysNamed {src : Source} {s : SiteState src} {r : String} {args : List String}
    (total : siteRowReading src s r args = some .always) : (rowKeyParts r).1 = "array_filled" := by
  unfold siteRowReading at total
  split at total
  · rename_i named
    exact eq_of_beq named
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp total
    cases eq

/-- The setting applies table rows only. A row read as total therefore has
no result there, and no premise may ask for one. -/
theorem alwaysOutside {src : Source} {s : SiteState src} {r : String} {args : List String}
    (total : siteRowReading src s r args = some .always) (ws : List Owned) :
    (siteStateSetting src).apply r ws = none := by
  have spelled : OpFamily.ofSpelling? (rowKeyParts r).1 = none :=
    (congrArg OpFamily.ofSpelling? (alwaysNamed total)).trans filledName
  change (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = none
  unfold tableOperation
  split
  · rename_i eq
    cases spelled.symm.trans eq
  · rename_i eq
    cases spelled.symm.trans eq
  · rfl

theorem siteLengths {src : Source} (n : Nat) (k : Int) (ty : (siteStateSetting src).Ty)
    (typed : (siteStateSetting src).typed (.int 64 false k) ty = true) (le : (n : Int) ≤ k) :
    typedHeld (siteStateSetting src) (.owned (.int 64 false n)) ((siteStateSetting src).int 64 false) = true :=
  ReadProgram.Laws.StateReading.lengths (siteInput src) n k ty typed le

variable {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
  {c : SrcCode (siteStateSetting src)} {p : SPt} {st : SiteState src}
  {pre rest post : List (Act (siteStateSetting src))} {act : Act (siteStateSetting src)}

/-- No act of a member that owes nothing is undefined at a cut of its own
transfer. The state is the member's after the acts before the cut. The
original program's recorded facts and the success of the row are not inputs.A row
at the cut must be one of the operation table, whose failure is of a domain. -/
theorem cutDefined (laws : StateLaws (siteStateSetting src))
    (table : ∀ name r args ty, act = .row name r args ty →
      ∃ o, OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, (pre ++ rest) ++ act :: post) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (wf : (siteActs st pre).WellFormed = true) (cover : CoversUnder _ (siteActs st pre) a v) (fold : StoresFold a)
    (views : ∀ t, Asked (siteActs st pre) act t → Instances t) :
    ¬ UndefinedBefore (siteStateSetting src) (siteActs st pre) v pre rest act := by
  refine cutExcluded ?_ ?_ ?_ ?_
  · rintro rfl name r args ty ws rfl len held _
    rw [List.append_nil] at edge
    have judged := rowAt ok here edge
    rcases rowOccurrence judged with total | ⟨raw, read, reading⟩
    · obtain ⟨o, spelled⟩ := table name r args ty rfl
      have here : siteRowReading src (siteActs st pre) r args = some .always := total
      rw [alwaysNamed here, filledName] at spelled
      cases spelled
    · obtain ⟨spelling, types, _⟩ := readOccurrence_spec read
      exact ⟨raw.op, raw.targs, spelling, types,
        siteOccurrence_domain laws (ReadProgram.Laws.queries (siteInput src)) wf cover fold read reading
          (views _ (.row name r args ty)) len held judged⟩
  · rintro rfl past
    rw [List.append_nil] at edge
    cases act <;> try exact past
    exact descriptorBelow laws cover fold views (rangeAt ok here edge) past
  · rintro rfl lo hi parent l h ends hlo hhi
    rw [List.append_nil] at edge
    obtain ⟨mode, root, path, judged⟩ : ∃ mode root path,
        judgeRange rowDerives (siteActs st pre) root path (.interval mode lo hi parent) = [] := by
      have ends := ends
      unfold Act.interval? at ends
      split at ends
      · cases ends
        exact ⟨_, _, _, rangeAt ok here edge⟩
      · cases ends
        exact ⟨_, _, _, sliceAt ok here edge⟩
      · cases ends
    obtain ⟨d, sound, same⟩ := atViews laws
    obtain ⟨j1, j2⟩ := intervalParts judged
    refine ⟨?_, ?_⟩
    · unfold askRel at j1
      rw [← same _ (views _ (.ends ends))] at j1
      have e := asked_two (op := .le) laws sound wf cover fold hlo hhi (madeName_of (by decide))
        (madeName_of (by decide)) (madeName_of (by decide)) (madeName_of (by decide)) j1
      simpa [Cmp.eval] using e
    · intro ref es hp hs hes
      obtain ⟨r, hr, ask⟩ := j2 ref hp
      subst hp
      unfold askRel at ask
      rw [← same _ (views _ (.upper ends hr))] at ask
      obtain ⟨ref', hcap, e⟩ := lengthAt_run hs hr
      cases hcap
      obtain ⟨b, ks, content⟩ := runElements_captured wf rfl hes
      by_cases hle : (es.length : Int) ≤ h
      · have e := asked_length (op := .le) laws sound siteLengths wf cover fold content hhi hle
          (madeName_of (by decide)) (madeName_of (by decide)) e ask
        simpa [Cmp.eval] using e
      · omega
  · intro base i tl es z place at_ starts elements offset
    obtain ⟨r, len, ask⟩ := indexAt (front := []) (base := base) (i := i) (tl := tl) ok here edge place
    have len : (siteActs st (evaluating ((⟨base, .index i :: tl⟩ : ActPath).namesTo 1) (pre ++ rest))).lengthAt
        ⟨base, []⟩ = some r := len
    rw [at_] at len
    exact runBound laws siteLengths wf cover fold starts elements offset len (views _ (.index place len)) ask

#print axioms cutDefined

end Kernel.SoloMember
