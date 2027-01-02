module

public import Whitefoot.MemberRowReading
public import Whitefoot.SafetyProof.MemberControls
public import Whitefoot.SafetyProof.NamedStacks
public import Whitefoot.SourceSites

/-!
# The rows a turn runs, in the machine's names and the source's

A point outside every launch and hand-back runs a row of the source
(`SiteCode.plainRow`): the construct table's, or, for a site, the header of a
counted loop, the step after its iterations, or the edge out of a run. Every such
row makes the same accesses in the two activations of a member, and in one
activation under a change of names that keeps it. The header alone goes on at a
point that holds values, the references its launch passes on, and those are the
ones read (`Led`).

`own_rows` says what a function's own row ends with (`Goes`), `member_rows` what a
member's does (`Crosses`).
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps OwedRows SourceJoins

variable {f g : Root → Root} {ok : Held → Prop} {act act' : ActId}

/-- A relation of the rows' ends may be replaced by one it gives. -/
theorem along_weaken {P : Type} {D : String → Control P → Prop} {C C' : Control P → Control P → Prop}
    (less : ∀ c c', C c c' → C' c c') {r r' : Row P} (along : RowAlong g ok D C r r') : RowAlong g ok D C' r r' := by
  induction along with
  | read p _ ih => exact .read p ih
  | consume p mark _ ih => exact .consume p mark ih
  | write p v hv _ ih => exact .write p v hv ih
  | claim p hu ho _ ih => exact .claim p hu ho ih
  | outside why => exact .outside why
  | refused h => exact .refused h
  | finish h => exact .finish (less _ _ h)

/-- Two controls of one row go on at the same points and enter the same code. -/
theorem same_points {d d' : Control SourcePt} (along : RowsAlong.ControlAlong f d d') :
    d'.continuations = d.continuations ∧ d'.entries = d.entries := by
  cases along <;> exact ⟨rfl, rfl⟩

/-- The points a control goes on at and enters, beside those of the control it
follows. -/
theorem onto_points {G : SourcePt → Prop} {d d' : Control SourcePt} (along : RowsAlong.ControlAlong f d d')
    (onto : d.Onto G) : (∀ q ∈ d.continuations, G q) ∧ ∀ e ∈ d.entries, G e := by
  have one : ∀ {x : SourcePt}, G x → ∀ q ∈ [x], G q := fun h q mem => by
    rw [List.mem_singleton.mp mem]
    exact h
  have none_ : ∀ q ∈ ([] : List SourcePt), G q := fun _ mem => absurd mem List.not_mem_nil
  cases along <;> first
    | exact ⟨none_, none_⟩
    | exact ⟨one onto, none_⟩
    | exact ⟨none_, one onto⟩
    | exact ⟨one onto.2, one onto.1⟩

/-! ## The rows of a site's own steps -/

/-- The ends of two such rows: each goes on at one point, which holds only
references the row read, or leaves scopes of the activation that runs it. -/
inductive Led (f : Root → Root) (ok : Held → Prop) (act : ActId) : Control SourcePt → Control SourcePt → Prop
  | goto {q : SourcePt} (own : OwnPoint q)
      (read : ∀ range refs inside, q.caller = some (.launch range refs inside) → ∀ x ∈ refs, ok x.2) :
      Led f ok act (.goto q) (.goto (q.atSite f))
  | leave (ends : List String) {rel : List (Place × (Owned → List ObjId))} {q : SourcePt} (plain : q.caller = none)
      (mine : ReleasesOf act rel) :
      Led f ok act (.scopeExit ends rel q) (.scopeExit ends (RowsAlong.releasesRenamed f rel) q)

theorem Led.plain {q : SourcePt} (plain : q.caller = none) : Led f ok act (.goto q) (.goto q) := by
  have led : Led f ok act (.goto q) (.goto (q.atSite f)) := .goto (.inl plain) fun _ _ _ is => by
    rw [plain] at is
    cases is
  rw [atSite_none plain] at led
  exact led

section Rows

variable (names : ∀ n, f (.binding act n) = .binding act' n) {D : String → Control SourcePt → Prop}
include names

private theorem place_named (n : String) : Place.binding act' n = (Place.binding act n).renamed f := by
  simp only [Place.binding, Place.renamed, names]

private theorem read_named {C : Control SourcePt → Control SourcePt → Prop} {n : String}
    {k l : Held → Row SourcePt} (h : ∀ v, ok v → RowAlong f ok D C (k v) (l (v.renamed f))) :
    RowAlong f ok D C (.read (Place.binding act n) k) (.read (Place.binding act' n) l) := by
  rw [place_named names n]
  exact .read _ h

private theorem refs_named {C : Control SourcePt → Control SourcePt → Prop} {k l : List (String × Held) → Row SourcePt}
    (h : ∀ refs, (∀ x ∈ refs, ok x.2) →
      RowAlong f ok D C (k refs) (l (refs.map fun x => (x.1, x.2.renamed f)))) (ns : List String) :
    ∀ read : List (String × Held), (∀ x ∈ read, ok x.2) →
      RowAlong f ok D C (readRefs (fun _ => act) ns read k)
        (readRefs (fun _ => act') ns (read.map fun x => (x.1, x.2.renamed f)) l) := by
  induction ns with
  | nil => exact fun read good => h read good
  | cons n ns ih =>
    intro read good
    simp only [readRefs]
    refine read_named names fun v hv => ?_
    have step := ih (read ++ [(n, v)]) fun x mem => by
      rcases List.mem_append.mp mem with old | new
      · exact good x old
      · rw [List.mem_singleton.mp new]
        exact hv
    rw [List.map_append] at step
    exact step

/-- The header of a counted loop that is a site. -/
theorem header_led (fn : SourceFn) {pt : SourcePt} (plain : pt.caller = none) :
    RowAlong f ok D (Led f ok act) (loopHeaderRow fn pt act) (loopHeaderRow fn pt act') := by
  unfold loopHeaderRow
  cases posInfo fn pt.pos with
  | none => exact .outside _
  | some pi =>
    dsimp only
    refine read_named names fun i _ => read_named names fun u _ => ?_
    have far : ∀ lower upper : Int, RowAlong f ok D (Led f ok act)
        (if lower < upper then
          readRefs (fun _ => act) (usedRefs fn [pt.pos]) [] fun refs => .finish (.goto { pt with
            phase := loopLaunchPhase, caller := some (.launch (some (lower, upper)) refs none) })
        else .finish (.goto { pt with phase := leavePhase 1 }))
        (if lower < upper then
          readRefs (fun _ => act') (usedRefs fn [pt.pos]) [] fun refs => .finish (.goto { pt with
            phase := loopLaunchPhase, caller := some (.launch (some (lower, upper)) refs none) })
        else .finish (.goto { pt with phase := leavePhase 1 })) := by
      intro lower upper
      by_cases some_ : lower < upper
      · rw [ite_eq_left some_, ite_eq_left some_]
        refine refs_named names (fun refs good => ?_) _ [] fun _ mem => absurd mem List.not_mem_nil
        exact .finish (.goto (.inr ⟨_, refs, rfl⟩) fun _ _ _ is => by cases is; exact good)
      · rw [ite_eq_right some_, ite_eq_right some_]
        exact .finish (Led.plain plain)
    cases i with
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
    | owned i =>
      cases u with
      | ref _ _ =>
        simp only [Held.renamed]
        repeat' first
          | exact .outside _
          | split
      | range _ _ _ =>
        simp only [Held.renamed]
        repeat' first
          | exact .outside _
          | split
      | owned u =>
        simp only [Held.renamed]
        repeat' first
          | exact .outside _
          | exact far _ _
          | split

/-- The step after the iterations of a counted loop that is a site. -/
theorem end_led (owned : ∀ v, ok (.owned v)) (fn : SourceFn) {pt : SourcePt} (plain : pt.caller = none) :
    RowAlong f ok D (Led f ok act) (loopEndRow fn pt act) (loopEndRow fn pt act') := by
  unfold loopEndRow
  cases posInfo fn pt.pos with
  | none => exact .outside _
  | some pi =>
    dsimp only
    refine read_named names fun u _ => ?_
    have back : ∀ upper : Int, RowAlong f ok D (Led f ok act)
        (.write (Place.binding act (loopBinder pi.stmt pt.pos)) (.owned (.int 64 false upper))
          (.finish (.goto { pt with phase := 2 })))
        (.write (Place.binding act' (loopBinder pi.stmt pt.pos)) (.owned (.int 64 false upper))
          (.finish (.goto { pt with phase := 2 }))) := by
      intro upper
      rw [place_named names]
      exact .write _ (.owned (.int 64 false upper)) (owned _) (.finish (Led.plain plain))
    cases u with
    | ref _ _ => exact .outside _
    | range _ _ _ => exact .outside _
    | owned u =>
      simp only [Held.renamed]
      repeat' first
        | exact .outside _
        | exact back _
        | split

/-- An edge out of a statement. -/
theorem edge_led {prm : RowParams} (rd : RowsAlong.ReaderFollows prm) (fn : SourceFn) (pos : SPos) (phase : Nat)
    (target : Option Arrival) :
    RowAlong f ok D (Led f ok act) (edge (fun q _ => q) prm posInfo fn act pos phase [] target)
      (edge (fun q _ => q) prm posInfo fn act' pos phase [] target) := by
  unfold edge
  generalize target.map (throughCompletion fn.body pos phase) = to
  cases to with
  | none => exact .outside _
  | some to =>
    obtain ⟨⟨q, ph⟩, passed⟩ := to
    dsimp only
    have mine : ReleasesOf act (prm.release { fn := fn.name, pos := pos, phase := phase } act
        (leavingRootsBy posInfo fn pos phase q ph [])) := release_own rd _ _
    rw [rd.release names, RowsAlong.releasesRenamed]
    revert mine
    generalize prm.release { fn := fn.name, pos := pos, phase := phase } act
      (leavingRootsBy posInfo fn pos phase q ph []) = rel
    generalize leavingRootsBy posInfo fn pos phase q ph [] = gone
    intro mine
    simp only [List.nil_append]
    cases gone <;> cases rel <;> first
      | exact .finish (Led.plain rfl)
      | exact .finish (.leave _ rfl mine)

/-- The row of a site's own step: the same accesses in either activation. -/
theorem plainRow_led {c : SiteCode} {pt : SourcePt} (rd : RowsAlong.ReaderFollows c.base.params)
    (owned : ∀ v, ok (.owned v)) (plain : pt.caller = none) (other : ¬ MemberSelections.Ordinary c pt) :
    RowAlong f ok D (Led f ok act) (c.plainRow pt act) (c.plainRow pt act') := by
  unfold SiteCode.plainRow
  cases fn : c.base.source.fn? pt.fn with
  | none =>
    simp only [sourceRowOf, sourceRowWith, fn, plain]
    exact .outside _
  | some f₀ =>
    dsimp only
    by_cases header : (pt.phase == 2 && c.isLoop pt.fn pt.pos) = true
    · rw [ite_eq_left header, ite_eq_left header]
      exact header_led names f₀ plain
    rw [ite_eq_right header, ite_eq_right header]
    by_cases ended : (pt.phase == loopLaunchPhase && c.isLoop pt.fn pt.pos) = true
    · rw [ite_eq_left ended, ite_eq_left ended]
      exact end_led names owned f₀ plain
    rw [ite_eq_right ended, ite_eq_right ended]
    by_cases leaves : (pt.phase == runLeavePhase && c.inRun pt.fn pt.pos) = true
    · rw [ite_eq_left leaves, ite_eq_left leaves]
      exact edge_led names rd f₀ pt.pos 0 _
    · exact absurd ⟨Bool.eq_false_iff.mpr header, Bool.eq_false_iff.mpr ended, Bool.eq_false_iff.mpr leaves⟩ other

end Rows

/-! ## A function's own row -/

/-- What a function's own row ends with, in its names and in the names `g`. -/
structure Goes (g : Root → Root) (d d' : Control SourcePt) : Prop where
  points : ∀ q ∈ d.continuations, OwnPoint q
  enters : ∀ e ∈ d.entries, e.caller = none
  beside : Beside g (SamePlain g) d d'

theorem beside_entries {P : Type} {L : P → P → Prop} {c c' : Control P} (beside : Beside g L c c') :
    c'.entries = c.entries := by
  cases beside <;> rfl

theorem beside_stays {P : Type} {L : P → P → Prop} {c c' : Control P} (beside : Beside g L c c') :
    staysInside c' = staysInside c := by
  cases beside <;> rfl

/-- The row at a point of a function's own code, under names that keep its
activation. -/
theorem own_rows {c : SiteCode} {ty : SourceTyping} {pt : SourcePt}
    (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source) (rd : RowsAlong.ReaderFollows c.base.params)
    (steady : Steady c.base.source pt) (map : RootMap g) (fixed : ∀ n, g (.binding act n) = .binding act n) :
    RowsAlong.Along g (Goes g) (c.plainRow pt act) (c.plainRow pt act) := by
  by_cases ord : MemberSelections.Ordinary c pt
  · rw [MemberSelections.ordinary ord]
    have onward : RowFinishes (Kernel.Onward c.base.source pt act)
        (sourceRowOf c.base.params c.base.source posInfo pt act) := sourceRow_onward accepts texts steady
    refine along_weaken ?_ (along_ends (RowsAlong.sourceRow_along fixed rd map pt) onward)
    rintro d d' ⟨along, _, onto⟩
    obtain ⟨goes, enters⟩ := onto_points along onto
    refine ⟨fun q at_ => .inl (goes q at_).1, fun e at_ => (enters e at_).1, beside_plain along fun q at_ => ?_⟩
    rw [(same_points along).1] at at_
    exact samePlain (goes q at_).1
  · refine along_weaken ?_ (plainRow_led fixed rd (fun _ => trivial) steady.1 ord)
    intro d d' led
    cases led with
    | goto own _ =>
      exact ⟨fun q at_ => by rw [List.mem_singleton.mp at_]; exact own, fun _ at_ => absurd at_ List.not_mem_nil,
        .goto ⟨rfl, own⟩⟩
    | leave ends plain mine =>
      exact ⟨fun q at_ => by rw [List.mem_singleton.mp at_]; exact .inl plain,
        fun _ at_ => absurd at_ List.not_mem_nil, .scopeExit ends _ (samePlain plain)⟩

/-! ## A member's row -/

/-- What the row of a member's statement ends with, in the member's activation
and in the one that reached its site: the member stays where it is, and the two
go on alike wherever the points they go on at are related. -/
structure Crosses (w : MemberAt) (own : ActId) (g : Root → Root) (d d' : Control SourcePt) : Prop where
  tail : d.isTail = false ∧ d'.isTail = false
  stays : staysInside d = true
  points : ∀ q ∈ d.continuations, OwnPoint q
  enters : ∀ e ∈ d.entries, e.caller = none
  beside : ∀ L : SourcePt → SourcePt → Prop, (∀ q ∈ d.continuations, L (w.next q) ((w.next q).atSite g)) →
    Beside g L (w.control own d) (w.atSite.control w.base d')

variable {w : MemberAt} {own : ActId}

private theorem crosses_plain (names : w.Reads own g f) (map : RootMap f)
    (to : ∀ x, f (.binding own x) = .binding w.base x) {d d' : Control SourcePt}
    (along : RowsAlong.ControlAlong f d d') (stays : staysInside d = true)
    (points : ∀ q ∈ d.continuations, q.caller = none) (enters : ∀ e ∈ d.entries, e.caller = none)
    (mine : ∀ ends rel q, d = .scopeExit ends rel q → ReleasesOf own rel) : Crosses w own g d d' where
  tail := by cases along <;> first | exact ⟨rfl, rfl⟩ | cases stays
  stays := stays
  points q at_ := .inl (points q at_)
  enters := enters
  beside L goes := by
    refine beside_member w own names map to along stays (fun q at_ => ?_) fun ends rel q eq e at_ x name root _ _ =>
      mine ends rel q eq e at_ x name root
    rw [(same_points along).1] at at_
    have on := goes q at_
    have plain := points q at_
    rw [(next_atSite (g := g) w (.inl plain)).1, atSite_none plain] at on
    exact on

/-- The references a point holds for a launch have one name where they are read
alike. -/
private theorem atSite_agree {q : SourcePt} (own : OwnPoint q)
    (read : ∀ range refs inside, q.caller = some (.launch range refs inside) → ∀ x ∈ refs, MemberAt.Sound g f x.2) :
    q.atSite f = q.atSite g := by
  obtain ⟨fn, pos, phase, caller⟩ := q
  rcases own with role | ⟨range, refs, role⟩
  · change caller = none at role
    subst role
    rfl
  · change caller = some (.launch range refs none) at role
    subst role
    have same : (refs.map fun x => (x.1, x.2.renamed f)) = refs.map fun x => (x.1, x.2.renamed g) :=
      List.map_congr_left fun x mem => congrArg (Prod.mk x.1) (read range refs none rfl x mem).symm
    exact congrArg (fun rs => ({ fn, pos, phase, caller := some (.launch range rs none) } : SourcePt)) same

/-- The row at a point of a member, as it is before its names are moved to the
activations they belong to. -/
theorem member_rows {c : SiteCode} {ty : SourceTyping} {pt : SourcePt}
    (accepts : sourceRejections c.base.params c.base.source ty = []) (follow : SitesFollow c)
    (texts : ReaderTexts c.base.params c.base.source) (rd : RowsAlong.ReaderFollows c.base.params)
    (stay : MembersStayInRegion c) (inside : c.InMember w pt)
    (steady : Steady c.base.source { pt with caller := none }) (names : w.Reads own g f) (map : RootMap f)
    (to : ∀ x, f (.binding own x) = .binding w.base x) :
    ∃ ok : Held → Prop, (∀ v, MemberAt.Sound g f v → ok v) ∧
      RowAlong f ok (fun _ _ => False) (Crosses w own g) (c.marking.plainRow { pt with caller := none } own)
        (c.marking.plainRow { pt with caller := none } w.base) := by
  by_cases ord : MemberSelections.Ordinary c.marking { pt with caller := none }
  · rw [MemberSelections.ordinary ord, MemberSelections.ordinary ord]
    refine ⟨fun _ => True, fun _ _ => trivial, along_weaken ?_ (along_ends
      (RowsAlong.sourceRow_along to (rd.marking (c := c)) map _)
      (member_ends accepts follow texts rd stay inside steady own))⟩
    rintro d d' ⟨along, stays, onto, mine⟩
    obtain ⟨goes, enters⟩ := onto_points along onto
    exact crosses_plain names map to along stays (fun q at_ => (goes q at_).1) (fun e at_ => (enters e at_).1) mine
  · refine ⟨MemberAt.Sound g f, fun _ h => h, along_weaken ?_
      (plainRow_led to (rd.marking (c := c)) (fun _ => rfl) rfl ord)⟩
    intro d d' led
    cases led with
    | goto here read =>
      refine ⟨⟨rfl, rfl⟩, rfl, fun q at_ => by rw [List.mem_singleton.mp at_]; exact here,
        fun _ at_ => absurd at_ List.not_mem_nil, fun L goes => ?_⟩
      have on := goes _ List.mem_cons_self
      rw [(next_atSite (g := g) w here).1, ← atSite_agree here read] at on
      exact .goto on
    | @leave ends rel q plain mine =>
      refine crosses_plain names map to (.scopeExit ends rel q) rfl
        (fun q at_ => by rw [List.mem_singleton.mp at_]; exact plain) (fun _ at_ => absurd at_ List.not_mem_nil) ?_
      intro _ _ _ is
      cases is
      exact mine

#print axioms plainRow_led
#print axioms own_rows
#print axioms member_rows

end Kernel.MemberEntry
