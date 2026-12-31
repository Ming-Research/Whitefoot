module

public import Whitefoot.ConcurrencyProof.OwedPoints
public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.SourceStarts
public import Whitefoot.SourceRowsProof

/-!
# What a source's rows change of the starts owed a join

A point of a source owes the binding statements' starting calls that `Owed`
says of its position and phase (`sourceOwing`). Each row of an accepted source
changes what is owed as its control changes the contexts the activation has
started and not joined, and goes on at points whose phase fits their statement
(`Onward`): a binding statement of a starting call by its start and its joins
(`binding_onward`), and every other statement by going on at points that owe
the same, or by a return where nothing is owed (`stmtRow_onward`) [WAIT-3].

Nothing here formalizes a sentence of the specification: it is proof
machinery over the construct table's rows.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed OwedJoins SourceStarts

/-- The binding statement at `k.1` binds a starting call to the name `k.2`. -/
def BindsStart (body : List Tree) (k : SPos × String) : Prop :=
  ∃ t ck, stmtAt body k.1 = some t ∧ spawnBinding? t = some (k.2, ck)

/-- Whether a statement holds a starting call, one it binds or one that stands
as a whole statement [WAIT-3]. -/
def StartsContext (t : Tree) : Prop := (spawnBinding? t).isSome = true ∨ (spawnStatement? t).isSome = true

/-- What the points of a source owe: each binding statement's starting call
started before the point and joined past it. A return joins the calls that
stand as whole statements at phase 14 or before phase 9, and a self-tail
transfer before phase 16, so no context of one is left at the phases 9 and 4
and at 16. A binding statement's start is made at its first phase, or past the
move of its part, and its context is joined at its phase 5; and the points of an
activation are of one function. -/
def sourceOwing (src : Source) : Owing SourcePt (SPos × String) where
  owes pt k := pt.caller = none ∧ pt.phase ≠ memberReturnPhase ∧ ∃ f, src.fn? pt.fn = some f ∧
    Owed f.body pt.pos pt.phase k.1 ∧ BindsStart f.body k
  whole pt := pt.caller = none ∧ pt.phase ≠ memberReturnPhase ∧ pt.phase ≠ 4 ∧ pt.phase ≠ 9 ∧
    pt.phase ≠ 16 ∧ ∃ f, src.fn? pt.fn = some f ∧ startsWhole f.body = true
  place act k := Place.binding act (binderName k.2 k.1)
  launches pt k := k.1 = pt.pos ∧ (pt.phase = 0 ∨ pt.phase = afterPartMove) ∧ ∃ f, src.fn? pt.fn = some f ∧
    BindsStart f.body k ∧ (followingWith f.body pt.pos).isSome = true ∧
    (pt.phase = 0 → ∀ t, stmtAt f.body pt.pos = some t → partMove? (scopeAt f pt.pos) t.stmt = none)
  joins pt k := k.1 = pt.pos ∧ pt.phase = 5
  starts pt := ∃ f t, src.fn? pt.fn = some f ∧ stmtAt f.body pt.pos = some t ∧ StartsContext t
  near p n := src.fn? n.fn = src.fn? p.fn

/-- A point of the source's own rows, whose phase fits its statement. -/
def Steady (src : Source) (pt : SourcePt) : Prop :=
  pt.caller = none ∧ pt.phase ≠ memberReturnPhase ∧ ∀ f, src.fn? pt.fn = some f → Fits f.body pt.pos pt.phase

/-- Each point a control goes on at satisfies `G`. -/
def Control.Onto {P : Type} (G : P → Prop) : Control P → Prop
  | .goto n => G n
  | .call e _ _ r => G e ∧ G r
  | .tail e _ _ => G e
  | .start e _ _ n _ => G e ∧ G n
  | .join n => G n
  | .joinOne _ n => G n
  | .overlap ms _ n => (∀ e ∈ ms, G e.1) ∧ G n
  | .create _ _ _ _ n => G n
  | .share _ _ n => G n
  | .scopeExit _ _ n => G n
  | .atomicBegin _ _ n => G n
  | .atomicEnd n => G n
  | .host _ _ _ _ _ n => G n
  | _ => True

/-- What a control of the row at `p` keeps. -/
abbrev Onward (src : Source) (p : SourcePt) (act : ActId) (ctl : Control SourcePt) : Prop :=
  (sourceOwing src).Keeps p act ctl ∧ ctl.Onto (Steady src)

/-- Point `n` is one of the source's own that owes what `p` does. -/
def Next (src : Source) (p n : SourcePt) : Prop := (sourceOwing src).Same p n ∧ Steady src n

namespace OwedRows

variable {prm : RowParams} {src : Source} {ty : SourceTyping} {info : PosLookup} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {pt0 pt n : SourcePt} {f g : SourceFn} {t s : Tree} {pi : PosInfo}

/-! ## The functions a row names -/

theorem fn_self {x : String} (h : src.fn? x = some g) : src.fn? g.name = some g := by
  have name : g.name = x := by simpa using List.find?_some h
  rw [name]
  exact h

theorem callOf_fn {e : Tree} {as : List (String × Tree)} (h : callOf prm src e = some (g, as)) :
    src.fn? g.name = some g := by
  unfold callOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
       cases eq
       exact fn_self found)

theorem spawnOf_fn {e : Tree} {as : List (String × Tree)} (h : spawnOf prm src e = some (g, as)) :
    src.fn? g.name = some g := by
  unfold spawnOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
       cases eq
       exact fn_self found)

theorem updateOf_fn {u : UpdateCall} (h : updateOf prm src s = some u) : src.fn? u.fn.name = some u.fn := by
  unfold updateOf at h
  split at h
  · rename_i found
    obtain ⟨e, _, call⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact callOf_fn call
    · cases h
  · cases h

/-! ## What a point owes -/

theorem owes_point {k : SPos × String} (fn : src.fn? n.fn = some f) (plain : n.caller = none)
    (ten : n.phase ≠ memberReturnPhase) :
    (sourceOwing src).owes n k ↔ Owed f.body n.pos n.phase k.1 ∧ BindsStart f.body k := by
  constructor
  · rintro ⟨_, _, f', fn', h⟩
    rw [fn] at fn'
    cases fn'
    exact h
  · exact fun h => ⟨plain, ten, f, fn, h⟩

theorem entry_plain {body : List Tree} {pos : SPos} {ph : Nat} {ps : List Passed} {x : SPos}
    (arr : resumeAtWith body 8 [] 0 = some ((pos, ph), ps)) : ¬ Owed body pos 0 x := by
  intro owed
  rcases resume_lands _ true [] 0 _ rfl arr with h | ⟨h, t, r, at', start⟩ | ⟨h, _⟩
  · have h : ph = 0 := h
    subst h
    exact entry_owed arr owed
  · have h : ph = 5 := h
    subst h
    exact entry_owed arr (own_owed at' start)
  · have h : ph = 1 ∨ ph = 3 ∨ ph = 7 := h
    exact entry_owed arr ((owed_plain (by omega) (by omega)).2 owed)

theorem first_plain {body : List Tree} {x : SPos} : ¬ Owed body [0] 0 x := by
  rintro (outer | ⟨j, _, level⟩)
  · exact outer_nil outer
  · obtain ⟨k, _, lt, _⟩ := (atLevel_plain (by decide) (by decide)).1 level
    simp at lt

theorem entry_shape {e : SourcePt} {ps : List Passed} (h : entryWith g = (e, ps)) :
    e.fn = g.name ∧ e.phase = 0 ∧ e.caller = none ∧ ∀ x, ¬ Owed g.body e.pos 0 x := by
  unfold entryWith at h
  split at h
  · rename_i arr
    cases h
    exact ⟨rfl, rfl, rfl, fun x => entry_plain arr⟩
  · cases h
    exact ⟨rfl, rfl, rfl, fun x => first_plain⟩

/-- A function's first point owes nothing. -/
theorem entry_clear {e : SourcePt} {ps : List Passed} (found : src.fn? g.name = some g) (h : entryWith g = (e, ps)) :
    (sourceOwing src).Clear e := by
  obtain ⟨name, phase, plain, none_⟩ := entry_shape h
  intro k owes
  have owes := (owes_point (by rw [name]; exact found) plain (by rw [phase]; decide)).1 owes
  rw [phase] at owes
  exact none_ _ owes.1

theorem entry_steady {e : SourcePt} {ps : List Passed} (h : entryWith g = (e, ps)) : Steady src e := by
  obtain ⟨_, phase, plain, _⟩ := entry_shape h
  exact ⟨plain, by rw [phase]; decide, fun _ _ => by rw [phase]; exact .begin (.inl rfl)⟩

/-- An instance whose definition is supplied enters it at the first point of a
function that is none of the source's. -/
abbrev Supplies (src : Source) (t : CallTarget) : Prop :=
  ∀ entry, t.kind = .supplied entry → entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none

/-- The only reader property needed to follow control through supplied
definitions. The remaining reader conditions concern diagnostics and hosts. -/
structure TargetEntries (prm : RowParams) (src : Source) : Prop where
  supplied : ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry →
    entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none

namespace TargetEntries

theorem instance_supplies (texts : TargetEntries prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : Supplies src t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact fun entry kind => texts.supplied _ _ _ _ given kind

theorem bound_supplies (texts : TargetEntries prm src) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : Supplies src t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 h
  exact instance_supplies texts found

theorem update_supplies (texts : TargetEntries prm src) {caller : String} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : Supplies src u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨e, _, found⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact instance_supplies texts found
    · cases h
  · cases h

end TargetEntries

theorem instance_supplies (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : Supplies src t :=
  TargetEntries.instance_supplies ⟨texts.supplied⟩ h

theorem bound_supplies (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : Supplies src t :=
  TargetEntries.bound_supplies ⟨texts.supplied⟩ h

theorem update_supplies (texts : ReaderTexts prm src) {caller : String} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : Supplies src u.target :=
  TargetEntries.update_supplies ⟨texts.supplied⟩ h

/-- A supplied definition's entry owes nothing. -/
theorem supplied_clear {t : CallTarget} (supplies : Supplies src t) {e : SourcePt} (kind : t.kind = .supplied e) :
    (sourceOwing src).Clear e := by
  rintro k ⟨_, _, f, found, _⟩
  rw [(supplies e kind).2.2] at found
  cases found

theorem supplied_steady {t : CallTarget} (supplies : Supplies src t) {e : SourcePt} (kind : t.kind = .supplied e) :
    Steady src e := by
  obtain ⟨plain, zero, none_⟩ := supplies e kind
  refine ⟨plain, by rw [zero]; decide, fun f found => ?_⟩
  rw [none_] at found
  cases found

/-! ## The statement of a row -/

/-- The row of statement `s` at `pt` is one of the statement `t` of the source
there: its own at the point `pt0`, or the second of a statement that moves a
part. -/
structure Stands (src : Source) (scope : List (String × String)) (pt0 pt : SourcePt) (f : SourceFn) (t s : Tree) :
    Prop where
  fn : src.fn? pt.fn = some f
  plain : pt.caller = none
  sameFn : pt0.fn = pt.fn
  samePos : pt0.pos = pt.pos
  samePlain : pt0.caller = none
  phase : pt0.phase = pt.phase ∨ pt.phase = 0 ∧ pt0.phase = afterPartMove
  ten : pt.phase ≠ memberReturnPhase
  at' : stmtAt f.body pt.pos = some t
  carried : SourceStarts.Carries scope t.stmt s
  fits : Fits f.body pt.pos pt.phase

namespace Stands

variable (C : Stands src scope pt0 pt f t s)
include C

theorem name : f.name = pt.fn := by simpa using List.find?_some C.fn

theorem fn0 : src.fn? pt0.fn = some f := by
  rw [C.sameFn]
  exact C.fn

theorem ten0 : pt0.phase ≠ memberReturnPhase := by
  rcases C.phase with eq | ⟨_, eq⟩ <;> rw [eq]
  · exact C.ten
  · decide

theorem prod : s.prod = t.stmt.prod := C.carried.prod

theorem starts_context (h : StartsContext t) : (sourceOwing src).starts pt0 :=
  ⟨f, t, C.fn0, by rw [C.samePos]; exact C.at', h⟩

/-- At a plain phase the row's point owes what its statement does. -/
theorem owes (five : pt.phase ≠ 5) (six : pt.phase ≠ 6) {k : SPos × String} :
    (sourceOwing src).owes pt0 k ↔ Owed f.body pt.pos 0 k.1 ∧ BindsStart f.body k := by
  rw [owes_point C.fn0 C.samePlain C.ten0, C.samePos]
  have plain : pt0.phase ≠ 5 ∧ pt0.phase ≠ 6 := by
    rcases C.phase with eq | ⟨_, eq⟩ <;> rw [eq]
    · exact ⟨five, six⟩
    · decide
  rw [owed_plain plain.1 plain.2]

theorem starts_whole (h : (sourceOwing src).whole pt0) : startsWhole f.body = true := by
  obtain ⟨_, _, _, _, _, f', fn', whole⟩ := h
  rw [C.fn0] at fn'
  cases fn'
  exact whole

theorem next (five : pt.phase ≠ 5) (six : pt.phase ≠ 6) (fn : src.fn? n.fn = some f) (plain : n.caller = none)
    (g : Goes f.body pt.pos (n.pos, n.phase)) : Next src pt0 n := by
  obtain ⟨owed, fits, runs⟩ := g
  refine ⟨⟨fun k => ?_, fun whole => ⟨plain, runs.2.2.1, runs.1, runs.2.1, runs.2.2.2, f, fn,
    C.starts_whole whole⟩, fn.trans C.fn0.symm⟩, plain, runs.2.2.1, fun f' fn' => ?_⟩
  · rw [C.owes five six, owes_point fn plain runs.2.2.1]
    exact and_congr_left fun _ => owed k.1
  · rw [fn] at fn'
    cases fn'
    exact fits

omit C in
theorem goes_whole (fn : src.fn? n.fn = some f) (plain : n.caller = none) (g : Goes f.body pt.pos (n.pos, n.phase))
    (whole : startsWhole f.body = true) : (sourceOwing src).whole n :=
  ⟨plain, g.runs.2.2.1, g.runs.1, g.runs.2.1, g.runs.2.2.2, f, fn, whole⟩

/-- A point past the joins of a return, at the same statement. -/
theorem ended (five : pt.phase ≠ 5) (six : pt.phase ≠ 6) (other : spawnBinding? t = none)
    (empty : ∀ x, ¬ Owed f.body pt.pos 0 x) {ph : Nat}
    (h : (ph = 4 ∨ ph = 9) ∧ (pt.phase = 4 ∨ pt.phase = 9 ∨ ¬ startsWhole f.body = true) ∨
      ph = 14 ∧ startsWhole f.body = true ∧ ReturnsAt t) : Next src pt0 { pt with phase := ph } := by
  have phases : ph = 4 ∨ ph = 9 ∨ ph = 14 := by
    rcases h with ⟨h | h, _⟩ | ⟨h, _⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have ten : ph ≠ memberReturnPhase := by
    show ph ≠ 10
    omega
  have fits : Fits f.body pt.pos ph := by
    refine ⟨fun t' r at' start => ?_, fun is => ?_, fun _ => empty, fun is => ?_, fun is => ?_⟩
    · rw [C.at'] at at'
      cases at'
      rw [other] at start
      cases start
    · omega
    · rcases h with ⟨h, _⟩ | h
      · omega
      · refine ⟨h.2.1, fun t' at' => ?_⟩
        rw [C.at'] at at'
        cases at'
        exact h.2.2
    · omega
  refine ⟨⟨fun k => ?_, fun whole => ?_, C.fn.trans C.fn0.symm⟩, C.plain, ten, fun f' fn' => ?_⟩
  · rw [C.owes five six, owes_point (n := { pt with phase := ph }) C.fn C.plain ten]
    refine and_congr_left fun _ => ?_
    exact owed_plain (phase := ph) (by omega) (by omega)
  · have starts := C.starts_whole whole
    obtain ⟨_, _, not4, not9, _⟩ := whole
    rcases h with ⟨_, four | nine | no⟩ | ⟨rfl, _⟩
    · refine absurd ?_ not4
      rcases C.phase with eq | ⟨zero, _⟩ <;> omega
    · refine absurd ?_ not9
      rcases C.phase with eq | ⟨zero, _⟩ <;> omega
    · exact absurd starts no
    · exact ⟨C.plain, ten, (by decide : (14 : Nat) ≠ 4), (by decide : (14 : Nat) ≠ 9),
        (by decide : (14 : Nat) ≠ 16), f, C.fn, starts⟩
  · have fn' : src.fn? pt.fn = some f' := fn'
    rw [C.fn] at fn'
    cases fn'
    exact fits

/-- A join of every context goes on at phase 9 of a return, or at phase 16 of
a self-tail transfer. -/
theorem joined (other : spawnBinding? t = none) (empty : ∀ x, ¬ Owed f.body pt.pos 0 x) {ph : Nat}
    (at_ : ph = 9 ∨ ph = 16) : Onward src pt0 act (.join { pt with phase := ph }) := by
  have ten : ph ≠ memberReturnPhase := by
    show ph ≠ 10
    omega
  refine ⟨⟨fun k owes => ?_, C.fn.trans C.fn0.symm⟩, C.plain, ten, fun f' fn' => ?_⟩
  · have owes := (owes_point (n := { pt with phase := ph }) C.fn C.plain ten).1 owes
    exact empty _ ((owed_plain (phase := ph) (by omega) (by omega)).1 owes.1)
  · have fn' : src.fn? pt.fn = some f' := fn'
    rw [C.fn] at fn'
    cases fn'
    refine ⟨fun t' r at' start => ?_, fun h => ?_, fun _ => empty, fun h => ?_, fun h => ?_⟩
    · have at' : stmtAt f.body pt.pos = some t' := at'
      rw [C.at'] at at'
      cases at'
      rw [other] at start
      cases start
    · have h : ph = 5 ∨ ph = 6 := h
      omega
    · have h : ph = 14 := h
      omega
    · have h : ph = 12 ∨ ph = 13 := h
      omega

/-- A return where nothing is owed. -/
theorem returns (five : pt.phase ≠ 5) (six : pt.phase ≠ 6) (empty : ∀ x, ¬ Owed f.body pt.pos 0 x)
    (no : pt.phase = 4 ∨ pt.phase = 9 ∨ ¬ startsWhole f.body = true) {vs : List Owned} :
    Onward src pt0 act (.ret vs) := by
  refine ⟨⟨fun k owes => empty _ ((C.owes five six).1 owes).1, fun whole => ?_⟩, trivial⟩
  have starts := C.starts_whole whole
  obtain ⟨_, _, not4, not9, _⟩ := whole
  rcases no with four | nine | no
  · refine not4 ?_
    rcases C.phase with eq | ⟨zero, _⟩ <;> omega
  · refine not9 ?_
    rcases C.phase with eq | ⟨zero, _⟩ <;> omega
  · exact no starts

/-- A self-tail transfer where nothing is owed, past the join of the contexts
whose results no binding receives. -/
theorem transfers (five : pt.phase ≠ 5) (six : pt.phase ≠ 6) (empty : ∀ x, ¬ Owed f.body pt.pos 0 x)
    (no : pt.phase = 16 ∨ ¬ startsWhole f.body = true) {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} : Onward src pt0 act (.tail (entryWith f).1 args rel) := by
  have self : src.fn? f.name = some f := fn_self C.fn
  refine ⟨⟨entry_clear (ps := (entryWith f).2) self rfl, fun k owes => empty _ ((C.owes five six).1 owes).1,
    fun whole => ?_⟩, entry_steady (g := f) (ps := (entryWith f).2) rfl⟩
  have starts := C.starts_whole whole
  rcases no with at_ | no
  · refine whole.2.2.2.2.1 ?_
    rcases C.phase with eq | ⟨zero, _⟩ <;> omega
  · exact no starts

end Stands

/-! ## The rows' parts -/

/-- A call's row enters the callee at its first point and resumes as given. -/
theorem callRow_ends_at {Q : Control SourcePt → Prop} {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt}
    (h : ∀ e ps args r, entryWith g = (e, ps) → resume = some r → Q (.call e args dests r)) :
    RowFinishes Q (callRow (fun q _ => q) prm src act scope fuel g as dests resume) := by
  cases entry : entryWith g with
  | mk e ps =>
    unfold callRow
    apply RowFinishes.of_withArgs
    intro args
    cases resume with
    | none => exact .outside _
    | some r =>
      simp only [entry]
      exact .finish _ (h e ps _ r entry rfl)

theorem of_callRow (found : src.fn? g.name = some g) {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next src pt0 r) :
    RowFinishes (Onward src pt0 act) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  callRow_ends_at fun _ _ _ r entry eq =>
    ⟨⟨entry_clear found entry, (hr r eq).1⟩, entry_steady entry, (hr r eq).2⟩

theorem of_updateRow {u : UpdateCall} (found : src.fn? u.fn.name = some u.fn) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → Next src pt0 r) :
    RowFinishes (Onward src pt0 act) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  cases entry : entryWith u.fn with
  | mk e ps =>
    unfold updateRow takeUpdated
    apply RowFinishes.of_withPlace
    intro q
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      have ends : ∀ args ps', RowFinishes (Onward src pt0 act) (.finish (.call e args ps' r)) := fun _ _ =>
        .finish _ ⟨⟨entry_clear found entry, (hr r rfl).1⟩, entry_steady entry, (hr r rfl).2⟩
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _

/-- A call of a function with no source body enters its supplied definition or
calls the host, and resumes as given. -/
theorem of_enterTarget {t : CallTarget} (supplies : Supplies src t) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next src pt0 r) :
    RowFinishes (Onward src pt0 act) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry =>
      exact .finish _ ⟨⟨supplied_clear supplies kind, back.1⟩, supplied_steady supplies kind, back.2⟩
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ back
        | exact .finish _ ⟨trivial, trivial⟩
        | split

theorem of_targetRow {t : CallTarget} (supplies : Supplies src t) {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next src pt0 r) :
    RowFinishes (Onward src pt0 act) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_targetUpdateRow {u : TargetUpdate} (supplies : Supplies src u.target) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → Next src pt0 r) :
    RowFinishes (Onward src pt0 act) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

/-- A start of a function with no source body enters its supplied definition;
one of a host function has no row. -/
theorem of_startTargetRow {t : CallTarget} {as : List Tree} {dest : Option Place} {resume : Option SourcePt}
    (h : ∀ e args r walk, t.kind = .supplied e → resume = some r → Onward src pt0 act (.start e args dest r walk)) :
    RowFinishes (Onward src pt0 act) (startTargetRow (fun q _ => q) prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ (h _ _ _ _ kind rfl)
    | host fn writes ends => cases resume <;> exact .outside _

theorem of_apply {op : ObjectOp} {h : Held} {dest : Place} (hn : Next src pt0 n) :
    RowFinishes (Onward src pt0 act) (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ hn
    | (apply RowFinishes.read; intro)
    | split

theorem of_edge {est own : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {pos : SPos} {ph : Nat}
    (h : ∀ a, target = some a → Next src pt0
      { fn := f.name, pos := (throughCompletion f.body pos ph a).1.1,
        phase := (throughCompletion f.body pos ph a).1.2 }) :
    RowFinishes (Onward src pt0 act) (edge (fun q _ => q) prm info f act pos ph est target first own) := by
  unfold edge
  cases target with
  | none => exact .outside _
  | some a =>
    have here := h a rfl
    simp only [Option.map_some]
    generalize throughCompletion f.body pos ph a = b at here
    obtain ⟨⟨q, p⟩, ps⟩ := b
    dsimp only at here ⊢
    split
    · exact .finish _ here
    · exact .finish _ here

theorem map_next {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → Next src pt0 (q a)) : Next src pt0 r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

theorem some_next {q r : SourcePt} (h : some q = some r) (hq : Next src pt0 q) : Next src pt0 r := by
  cases h
  exact hq

/-- A start of a supplied definition whose result no binding receives. -/
theorem started_supplied {t : CallTarget} (supplies : Supplies src t) {e : SourcePt} (kind : t.kind = .supplied e)
    (here : (sourceOwing src).starts pt0) (h : Next src pt0 n ∧ (sourceOwing src).whole n)
    {args : List (String × Held)} {walk : Option (Owned → List ObjId)} :
    Onward src pt0 act (.start e args none n walk) :=
  ⟨⟨supplied_clear supplies kind, here, h.1.1, h.2⟩, supplied_steady supplies kind, h.1.2⟩

/-- A start whose result no binding receives. -/
theorem started {e : SourcePt} {ps : List Passed} (found : src.fn? g.name = some g) (entry : entryWith g = (e, ps))
    (here : (sourceOwing src).starts pt0) (h : Next src pt0 n ∧ (sourceOwing src).whole n)
    {args : List (String × Held)} {walk : Option (Owned → List ObjId)} :
    Onward src pt0 act (.start e args none n walk) :=
  ⟨⟨entry_clear found entry, here, h.1.1, h.2⟩, entry_steady entry, h.1.2⟩

theorem map_whole {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → Next src pt0 (q a) ∧ (sourceOwing src).whole (q a)) :
    Next src pt0 r ∧ (sourceOwing src).whole r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

/-! ## The row of a statement that binds no starting call -/

/-- A statement whose rows evaluate no expression moves no part. -/
theorem still (h : SourceStarts.Carries scope t.stmt s) (none_ : rowExprs t.stmt = []) : s = t.stmt := by
  rcases h with rfl | ⟨m, moved, _⟩
  · rfl
  · exact absurd none_ (moved_rows moved)

theorem own_quiet {ph : Nat} (h : ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ ph = 8 ∨ ph = 15 ∨ ph = 17 ∨ 20 ≤ ph) : Quiet ph := by
  unfold Quiet
  omega

/-- Where a self-tail transfer makes no join first, it is past the join or its
function starts no call as a whole statement. -/
theorem tail_phase {phase ph : Nat} {starts : Bool} (at_ : (ph == 0 || ph == 16) = true)
    (no : ¬ (ph == 0 && starts) = true) (eq : phase = ph) : phase = 16 ∨ ¬ starts = true := by
  subst eq
  cases starts with
  | false => exact .inr (by simp)
  | true =>
    left
    simp only [Bool.or_eq_true, beq_iff_eq] at at_
    simp only [Bool.and_true, beq_iff_eq] at no
    omega

set_option maxHeartbeats 8000000 in
/-- The row of a statement other than a binding statement of a starting call
goes on at points that owe what the statement does, and returns only where it
owes nothing. -/
theorem stmtRow_onward (accepts : sourceRejections prm src ty = []) (texts : ReaderTexts prm src)
    (C : Stands src scope pt0 pt f t pi.stmt)
    (next_ : pi.next = followingWith f.body pt.pos) (other : spawnBinding? t = none) :
    RowFinishes (Onward src pt0 act) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have others : ∀ t', stmtAt f.body pt.pos = some t' → spawnBinding? t' = none := by
    intro t' at'
    rw [C.at'] at at'
    cases at'
    exact other
  have bound : ¬ (pt.phase = 5 ∨ pt.phase = 6) := by
    intro h
    obtain ⟨t', r, at', start⟩ := C.fits.joins h
    rw [others t' at'] at start
    cases start
  have five : pt.phase ≠ 5 := fun h => bound (.inl h)
  have six : pt.phase ≠ 6 := fun h => bound (.inr h)
  have fnName : src.fn? f.name = some f := by
    rw [C.name]
    exact C.fn
  -- The points the row goes on at.
  have own : ∀ {ph : Nat}, (ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ ph = 8 ∨ ph = 15 ∨ ph = 17 ∨ 20 ≤ ph) →
      Next src pt0 { pt with phase := ph } := fun h => C.next five six C.fn C.plain (goes_own others (own_quiet h))
  have after : ∀ {a}, pi.next = some a → Goes f.body pt.pos a.1 ∧ leavesAtomic f.body pt.pos a.1.1 a.1.2 = false := by
    intro a h
    rw [next_] at h
    exact ⟨goes_next C.at' other h, following_stays C.at' h⟩
  have continues : ∀ {a}, Goes f.body pt.pos a.1 → Goes f.body pt.pos (stmtContinuation info f pt.pos a).1 := by
    intro a h
    unfold stmtContinuation
    split
    · exact h
    · exact goes_own others (own_quiet (.inl rfl))
  have goes : ∀ {p : SPos × Nat}, Goes f.body pt.pos p → Next src pt0 { fn := pt.fn, pos := p.1, phase := p.2 } :=
    fun h => C.next five six C.fn rfl h
  have resumed : ∀ a, pi.next = some a → Next src pt0
      { fn := pt.fn, pos := (stmtContinuation info f pt.pos a).1.1,
        phase := (stmtContinuation info f pt.pos a).1.2 } := fun a h => goes (continues (after h).1)
  have given : pi.stmt.prod = "give_stmt" → ∀ {q : SPos} {x : String}, enclosingInit f.body pt.pos = some (q, x) →
      ∀ {a}, followingWith f.body q = some a → Goes f.body pt.pos a.1 := by
    intro prod q x init a h
    exact goes_give C.at' (C.prod.symm.trans prod) init h
  -- The edges.
  have edge_ : ∀ {est own first target}, (∀ a, target = some a → Goes f.body pt.pos a.1 ∧
      (leavesAtomic f.body pt.pos a.1.1 a.1.2 = false ∨ t.stmt.prod ≠ "return_stmt" ∧ t.stmt.prod ≠ "let_stmt")) →
      RowFinishes (Onward src pt0 act) (edge (fun q _ => q) prm info f act pt.pos pt.phase est target first own) :=
    fun h => of_edge fun a eq => C.next five six fnName rfl (goes_through C.at' other (h a eq).1 (h a eq).2)
  have jumpNext : ∀ {est own first},
      RowFinishes (Onward src pt0 act) (edge (fun q _ => q) prm info f act pt.pos pt.phase est pi.next first own) :=
    edge_ fun a h => ⟨(after h).1, .inl (after h).2⟩
  have jumpResume : pi.stmt.prod = "expr_stmt" → ∀ {est own first}, RowFinishes (Onward src pt0 act)
      (edge (fun q _ => q) prm info f act pt.pos pt.phase est (pi.next.map (stmtContinuation info f pt.pos)) first own) := by
    intro prod est own first
    refine edge_ fun a h => ?_
    obtain ⟨b, found, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    exact ⟨continues (after found).1, .inr (by rw [← C.prod, prod]; decide)⟩
  have tests : ∀ {k a}, testEdge f.body pt.pos pi.stmt pi.next k = some a →
      Goes f.body pt.pos a.1 ∧ leavesAtomic f.body pt.pos a.1.1 a.1.2 = false := by
    intro k a h
    unfold testEdge at h
    split at h
    · exact ⟨goes_enter C.at' h, enter_stays C.at' h⟩
    · exact after h
  have jumpTest : ∀ {est own first k}, RowFinishes (Onward src pt0 act)
      (edge (fun q _ => q) prm info f act pt.pos pt.phase est (testEdge f.body pt.pos pi.stmt pi.next k) first own) :=
    edge_ fun a h => ⟨(tests h).1, .inl (tests h).2⟩
  have jumpEnter : ∀ {est own first k}, RowFinishes (Onward src pt0 act)
      (edge (fun q _ => q) prm info f act pt.pos pt.phase est (enterWith f.body pt.pos k) first own) :=
    edge_ fun a h => ⟨goes_enter C.at' h, .inl (enter_stays C.at' h)⟩
  have jumpGive : pi.stmt.prod = "give_stmt" → ∀ {q x}, enclosingInit f.body pt.pos = some (q, x) → ∀ {est own first},
      RowFinishes (Onward src pt0 act)
        (edge (fun q _ => q) prm info f act pt.pos pt.phase est (followingWith f.body q) first own) := by
    intro prod q x init est own first
    exact edge_ fun a h => ⟨given prod init h, .inr (by rw [← C.prod, prod]; decide)⟩
  have jumpBreak : pi.stmt.prod = "break_stmt" →
      ∀ {q}, enclosingLoop f.body pt.pos (labelOf pi.stmt.kids) = some q → ∀ {est own first},
      RowFinishes (Onward src pt0 act)
        (edge (fun q _ => q) prm info f act pt.pos pt.phase est (followingWith f.body q) first own) := by
    intro prod q loop est own first
    have prod : t.stmt.prod = "break_stmt" := C.prod.symm.trans prod
    rw [still C.carried (by simp [rowExprs, prod])] at loop
    exact edge_ fun a h => ⟨goes_break C.at' (.inl prod) loop h, .inr (by rw [prod]; decide)⟩
  have jumpContinue : pi.stmt.prod = "continue_stmt" →
      ∀ {q}, enclosingLoop f.body pt.pos (labelOf pi.stmt.kids) = some q → ∀ {est own first target},
      (∀ a, target = some a → enterWith f.body q 0 = some a ∨ a.1 = (q, 3)) → RowFinishes (Onward src pt0 act)
        (edge (fun q _ => q) prm info f act pt.pos pt.phase est target first own) := by
    intro prod q loop est own first target h
    have prod : t.stmt.prod = "continue_stmt" := C.prod.symm.trans prod
    rw [still C.carried (by simp [rowExprs, prod])] at loop
    exact edge_ fun a eq => ⟨goes_continue C.at' (.inr prod) loop (h a eq), .inr (by rw [prod]; decide)⟩
  have chosen : ∀ {est k q}, testTarget info f pt.pos pt.phase est pi.stmt k
      (testEdge f.body pt.pos pi.stmt pi.next k) = some q →
        Next src pt0 { fn := pt.fn, pos := q.1.1, phase := q.1.2 } := by
    intro est k q h
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    dsimp only at eq
    split at eq
    · rw [← eq]
      exact goes (p := (throughCompletion f.body pt.pos pt.phase a).1)
        (goes_through C.at' other (tests found).1 (.inl (tests found).2))
    · rw [← eq]
      exact goes (p := (pt.pos, leavePhase k)) (goes_own others (own_quiet (by unfold leavePhase; omega)))
  -- What a return leaves.
  let returning := pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt" ∧
    ∃ rhs, pi.stmt.kids.find? (·.prod == "propagate_let_rhs") = some rhs
  have origin : returning → ReturnsAt t := by
    rintro (prod | ⟨prod, rhs, right⟩)
    · exact .inl (C.prod.symm.trans prod)
    · have prod : t.stmt.prod = "let_stmt" := C.prod.symm.trans prod
      have kind : rhs.prod = "propagate_let_rhs" := by simpa using List.find?_some right
      have some_ := C.carried.right prod (List.mem_of_find?_eq_some right)
      rw [kind] at some_
      exact .inr ⟨prod, some_⟩
  have leaves : returning → ∀ x, ¬ Owed f.body pt.pos 0 x := by
    intro h x
    rcases origin h with prod | ⟨prod, rhs⟩
    · exact returns_owed C.at' prod
    · exact propagates_owed C.at' prod rhs
  have completing : returning → Goes f.body pt.pos (pt.pos, 12) := fun h =>
    goes_leaving others (.inl rfl) fun t' at'' _ => by
      rw [C.at'] at at''
      cases at''
      exact ⟨origin h, leaves h⟩
  have toTwelve : returning → ∀ {est own first}, RowFinishes (Onward src pt0 act)
      (edge (fun q _ => q) prm info f act pt.pos pt.phase est (some ((pt.pos, 12), [])) first own) := by
    intro empty est own first
    refine of_edge fun a eq => ?_
    cases eq
    have same : (throughCompletion f.body pt.pos pt.phase ((pt.pos, 12), [])).1 = (pt.pos, 12) := by
      unfold throughCompletion
      split <;> rfl
    rw [same]
    exact C.next five six fnName rfl (completing empty)
  have afterEnd : pt.phase = 12 → Next src pt0 { pt with phase := 13 } := fun twelve =>
    C.next five six C.fn C.plain (goes_leaving others (.inr rfl) (C.fits.leaves (.inl twelve)))
  have ended : (∀ x, ¬ Owed f.body pt.pos 0 x) → ∀ {ph : Nat},
      ((ph = 4 ∨ ph = 9) ∧ (pt.phase = 4 ∨ pt.phase = 9 ∨ ¬ startsWhole f.body = true) ∨
        ph = 14 ∧ startsWhole f.body = true ∧ ReturnsAt t) → Next src pt0 { pt with phase := ph } :=
    fun empty => C.ended five six other empty
  have toJoin (h : returning) (starts : startsWhole f.body = true) :
      Next src pt0 { pt with phase := 14 } :=
    ended (leaves h) (.inr ⟨rfl, starts, origin h⟩)
  have fromThirteen : pt.phase = 13 → (pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt") →
      ∀ {est own first ph}, (ph = 14 ∧ startsWhole f.body = true ∨ ph = 9 ∧ ¬ startsWhole f.body = true) →
      RowFinishes (Onward src pt0 act)
        (edge (fun q _ => q) prm info f act pt.pos pt.phase est (some ((pt.pos, ph), [])) first own) := by
    intro thirteen prod est own first ph h
    have empty := C.fits.leaves (.inr thirteen) t C.at' (prod.imp C.prod.symm.trans C.prod.symm.trans)
    refine of_edge fun a eq => ?_
    cases eq
    have same : throughCompletion f.body pt.pos pt.phase ((pt.pos, ph), []) = ((pt.pos, ph), []) := by
      simp [throughCompletion, thirteen]
    rw [same, C.name]
    show Next src pt0 { fn := pt.fn, pos := pt.pos, phase := ph }
    have point : ({ fn := pt.fn, pos := pt.pos, phase := ph } : SourcePt) = { pt with phase := ph } := by
      rw [C.plain]
    rw [point]
    exact ended empty.2 (h.elim (fun h => .inr ⟨h.1, h.2, empty.1⟩) fun h => .inl ⟨.inr h.1, .inr (.inr h.2)⟩)
  have atEnd : (pt.phase = 4 ∨ pt.phase = 9 ∨ pt.phase = 14) → ∀ x, ¬ Owed f.body pt.pos 0 x := C.fits.ends
  -- The starts.
  have noStart : pi.stmt.prod = "let_stmt" → ∀ {rhs e}, pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs →
      rhs.kids.find? (·.prod == "expr") = some e → (∃ ck, spawnCall? e = some ck) → False := by
    rintro prod rhs e right expr ⟨ck, call⟩
    have := (let_start accepts (List.mem_of_find?_eq_some C.fn) C.at' C.carried prod right expr call).1
    rw [other] at this
    cases this
  have wholeStart : pi.stmt.prod = "expr_stmt" → ∀ {c rest}, pi.stmt.kids = c :: rest →
      (∃ ck, spawnCall? (.node "expr" [c]) = some ck) → ∀ a, pi.next = some a →
        Next src pt0
          { fn := pt.fn, pos := (stmtContinuation info f pt.pos a).1.1,
            phase := (stmtContinuation info f pt.pos a).1.2 } ∧
        (sourceOwing src).whole
          { fn := pt.fn, pos := (stmtContinuation info f pt.pos a).1.1,
            phase := (stmtContinuation info f pt.pos a).1.2 } := by
    rintro prod c rest kids ⟨ck, call⟩ a h
    exact ⟨resumed a h, Stands.goes_whole C.fn rfl (continues (after h).1) (whole_start C.at' C.carried prod kids call)⟩
  have standing : pi.stmt.prod = "expr_stmt" → ∀ {c rest}, pi.stmt.kids = c :: rest →
      (∃ ck, spawnCall? (.node "expr" [c]) = some ck) → (sourceOwing src).starts pt0 := by
    rintro prod c rest kids ⟨ck, call⟩
    exact C.starts_context (.inr (whole_here C.carried prod kids call))
  clear edge_ tests completing next_
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => jumpTest) (fun _ => ?_)
  -- Each goal is a row, whose head says which of the facts above can close it.
  repeat' first
    | with_reducible exact .outside _
    | exact absurd (by assumption) five
    | exact absurd (by assumption) six
    | exact (noStart (by assumption) (by assumption) (by assumption) (spawnOf_marked (by assumption))).elim
    | exact (noStart (by assumption) (by assumption) (by assumption) (instance_call (by assumption))).elim
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (edge _ _ _ _ _ _ _ _ _ _ _)
       first
         | exact jumpNext
         | exact jumpResume (by assumption)
         | exact jumpEnter
         | exact jumpGive (by assumption) (by assumption)
         | exact jumpBreak (by assumption) (by assumption)
         | exact jumpContinue (by assumption) (by assumption) fun _ eq => .inl eq
         | exact jumpContinue (by assumption) (by assumption) fun _ eq => .inr (by cases eq; rfl)
         | exact toTwelve (.inl (by assumption))
         | exact toTwelve (.inr ⟨by assumption, _, by assumption⟩)
         | (refine fromThirteen (by assumption) (by first | exact .inl (by assumption) | exact .inr (by assumption)) ?_
            by_cases starts : startsWhole f.body = true
            · exact .inl ⟨ite_eq_left starts, starts⟩
            · exact .inr ⟨ite_eq_right starts, starts⟩))
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow (callOf_fn (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (by omega))
         | exact map_next eq resumed
         | exact map_next eq fun _ _ => own (ph := 3) (by omega)
         | exact map_next eq fun _ h => goes (continues (given (by assumption) (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow (by first
         | exact instance_supplies texts (by assumption)
         | exact bound_supplies texts (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (by omega))
         | exact map_next eq resumed
         | exact map_next eq fun _ h => goes (continues (given (by assumption) (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow (update_supplies texts (by assumption)) fun _ eq => map_next eq resumed)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact of_startTargetRow fun _ _ _ _ kind eq => started_supplied (instance_supplies texts (by assumption)) kind
         (standing (by assumption) (by assumption) (instance_call (by assumption)))
         (map_whole eq (wholeStart (by assumption) (by assumption) (instance_call (by assumption)))))
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => C.transfers five six (leaves (.inl (by assumption)))
         (tail_phase (by assumption) (by assumption) (by first | rfl | assumption)))
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow (updateOf_fn (by assumption)) fun _ eq => map_next eq resumed)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       first
         | exact of_apply (own (by omega))
         | exact of_apply (some_next (by assumption) (own (by omega)))
         | exact of_apply (map_next (by assumption) resumed)
         | exact of_apply (map_next (by assumption) fun _ h =>
             goes (continues (given (by assumption) (by assumption) h))))
    | (with_reducible refine .finish _ ?_
       first
         | exact own (by omega)
         | exact chosen (by assumption)
         | exact goes (goes_enter C.at' (by assumption))
         | exact afterEnd (by assumption)
         | exact C.returns five six (atEnd (.inl (by assumption))) (.inl (by assumption))
         | exact C.returns five six (atEnd (.inr (.inl (by assumption)))) (.inr (.inl (by assumption)))
         | exact C.returns five six (leaves (.inl (by assumption))) (.inr (.inr (by assumption)))
         | exact C.returns five six (leaves (.inr ⟨by assumption, _, by assumption⟩)) (.inr (.inr (by assumption)))
         | exact C.joined other (atEnd (.inr (.inr (by assumption)))) (.inl rfl)
         | exact C.joined other (leaves (.inl (by assumption))) (.inr rfl)
         | exact toJoin (.inl (by assumption)) (by assumption)
         | exact toJoin (.inr ⟨by assumption, _, by assumption⟩) (by assumption)
         | exact ended (atEnd (.inr (.inl (by assumption)))) (.inl ⟨.inl rfl, .inr (.inl (by assumption))⟩)
         | exact ended (leaves (.inl (by assumption))) (.inl ⟨.inl rfl, .inr (.inr (by assumption))⟩)
         | exact ended (leaves (.inr ⟨by assumption, _, by assumption⟩)) (.inl ⟨.inl rfl, .inr (.inr (by assumption))⟩)
         | exact started (spawnOf_fn (by assumption)) (by first | assumption | rfl)
             (standing (by assumption) (by assumption) (spawnOf_marked (by assumption)))
             (map_whole (by assumption) (wholeStart (by assumption) (by assumption) (spawnOf_marked (by assumption)))))
    | dsimp only
    | split

/-! ## The rows of a binding statement of a starting call -/

/-- A binding statement's row starts the call the statement binds. -/
theorem carried_binding {x : String} {ck0 : List Tree} (h : SourceStarts.Carries scope t.stmt s)
    (start : spawnBinding? t = some (x, ck0)) : ∃ a y b c ck, s = letCall a y b ck c ∧ y.text = x ∧ formOf s = none ∧
      SameCall ck ck0 ∧ hasLeaf ck "spawn" = true := by
  rcases h with rfl | ⟨m, moved, rfl⟩
  · obtain ⟨a, y, b, c, shape, name, form, marked⟩ := binding_shape start
    exact ⟨a, y, b, c, ck0, shape, name, form, ⟨rfl, rfl⟩, marked⟩
  · obtain ⟨a, y, b, c, ck, shape, name, form, same, marked⟩ := moved_binding start moved
    exact ⟨a, y, b, c, ck, shape, name, form, same, marked⟩

/-- In an accepted source the callee of a binding statement's starting call is
one such a call may have. -/
theorem binding_callee (accepts : sourceRejections prm src ty = []) (hf : f ∈ src.fns) {pos : SPos} {x : String}
    {ck : List Tree} (at' : stmtAt f.body pos = some t) (start : spawnBinding? t = some (x, ck)) :
    Startable prm src f.name (.node "call" ck) := by
  obtain ⟨a, y, b, c, shape, _, _, marked⟩ := binding_shape start
  have rhs : Below 1 t.stmt (.node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]) :=
    (Below.refl _).kid (by rw [shape]; simp [letCall, Tree.kids]) (by simp [Tree.prod])
      (.inl (by rw [shape]; simp [letCall, Tree.prod]))
  have expr : Below 2 t.stmt (.node "expr" [.node "call" ck]) :=
    rhs.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
  have call : Below 3 t.stmt (.node "call" ck) :=
    expr.kid (by simp [Tree.kids]) (by simp [Tree.prod]) (.inl (by simp [Tree.prod]))
  exact (placed accepts hf at' (call.own (by omega)) (by simp [isSpawnCall, Tree.prod, Tree.kids, marked])).2

/-- A binding's name is that of its statement. -/
theorem binds_iff {x : String} {ck : List Tree} {pos : SPos} {k : SPos × String} (at' : stmtAt f.body pos = some t)
    (start : spawnBinding? t = some (x, ck)) (binds : BindsStart f.body k) : k = (pos, x) ↔ k.1 = pos := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  obtain ⟨t', ck', there, start'⟩ := binds
  rw [h, at'] at there
  cases there
  rw [start] at start'
  cases start'
  exact Prod.ext h rfl

/-- The control of a binding statement's start: the call is owed a join from
here on. -/
theorem starts_binding {x : String} {ck : List Tree} (C : Stands src scope pt0 pt f t s)
    (zero : pt.phase = 0 ∨ pt.phase = 11)
    (unmoved : pt0.phase = 0 → partMove? (scopeAt f pt.pos) t.stmt = none)
    (start : spawnBinding? t = some (x, ck)) {e r : SourcePt} (clear : (sourceOwing src).Clear e)
    (steady : Steady src e) (resume : (followingWith f.body pt.pos).map (fun q : Arrival =>
      ({ fn := pt.fn, pos := q.1.1, phase := q.1.2 } : SourcePt)) = some r) {args : List (String × Held)}
    {walk : Option (Owned → List ObjId)} :
    Onward src pt0 act (.start e args (some (Place.binding act (binderName x pt.pos))) r walk) := by
  obtain ⟨a, next, rfl⟩ := Option.map_eq_some_iff.1 resume
  have lands := (following_lands C.at' next).fits
  have binds : BindsStart f.body (pt.pos, x) := ⟨t, ck, C.at', start⟩
  have begins : pt0.phase = 0 ∨ pt0.phase = afterPartMove := by
    rcases C.phase with eq | ⟨_, eq⟩ <;> rw [eq]
    · exact zero
    · exact .inr rfl
  have still : (followingWith f.body pt0.pos).isSome = true ∧
      (pt0.phase = 0 → ∀ t', stmtAt f.body pt0.pos = some t' → partMove? (scopeAt f pt0.pos) t'.stmt = none) := by
    rw [C.samePos]
    refine ⟨by rw [next]; rfl, fun zero0 t' there => ?_⟩
    rw [C.at'] at there
    cases there
    exact unmoved zero0
  refine ⟨⟨clear, C.starts_context (.inl (by rw [start]; rfl)), (pt.pos, x), rfl, ?_, fun k => ?_, fun whole =>
    ⟨rfl, lands.2.2.2.1, lands.2.1, lands.2.2.1, lands.2.2.2.2, f, C.fn, C.starts_whole whole⟩,
    ⟨C.samePos.symm, begins, f, C.fn0, binds, still⟩, C.fn.trans C.fn0.symm⟩, steady, rfl,
      lands.2.2.2.1, fun f' fn' => ?_⟩
  · rw [C.owes (by omega) (by omega)]
    exact fun h => not_own C.at' h.1
  · rw [C.owes (by omega) (by omega),
      owes_point (n := { fn := pt.fn, pos := a.1.1, phase := a.1.2 }) C.fn rfl lands.2.2.2.1]
    have owed : Owed f.body a.1.1 a.1.2 k.1 ↔ Owed f.body pt.pos 0 k.1 ∨ k.1 = pt.pos :=
      (following_owed C.at' next).trans (after_start C.at' start)
    constructor
    · rintro ⟨owes, binds'⟩
      exact (owed.1 owes).imp (⟨·, binds'⟩) (binds_iff C.at' start binds').2
    · rintro (⟨owes, binds'⟩ | rfl)
      · exact ⟨owed.2 (.inl owes), binds'⟩
      · exact ⟨owed.2 (.inr rfl), binds⟩
  · have fn' : src.fn? pt.fn = some f' := fn'
    rw [C.fn] at fn'
    cases fn'
    exact lands.1

/-- The control of a join point of a binding statement's starting call. -/
theorem joins_binding {x : String} {ck : List Tree} (C : Stands src scope pt0 pt f t s) (five : pt.phase = 5)
    (start : spawnBinding? t = some (x, ck)) (fn : n.fn = pt.fn) (plain : n.caller = none)
    (phase : n.phase = 5 ∨ n.phase = 6) (binding : ∃ t r, stmtAt f.body n.pos = some t ∧ spawnBinding? t = some r)
    (owed : ∀ x, Owed f.body n.pos n.phase x ↔ Owed f.body pt.pos 5 x ∧ x ≠ pt.pos) :
    Onward src pt0 act (.joinOne (Place.binding act (binderName x pt.pos)) n) := by
  have ten : n.phase ≠ memberReturnPhase := by
    show n.phase ≠ 10
    omega
  have fn : src.fn? n.fn = some f := by
    rw [fn]
    exact C.fn
  have five0 : pt0.phase = 5 := by
    rcases C.phase with eq | ⟨zero, _⟩ <;> omega
  have owes0 : ∀ k, (sourceOwing src).owes pt0 k ↔ Owed f.body pt.pos 5 k.1 ∧ BindsStart f.body k := fun k => by
    rw [owes_point C.fn0 C.samePlain C.ten0, C.samePos, five0]
  refine ⟨⟨C.starts_context (.inl (by rw [start]; rfl)), (pt.pos, x), rfl, (owes0 _).2 ⟨own_owed C.at' start, t, ck, C.at', start⟩, fun k => ?_, fun whole =>
    ⟨plain, ten, by omega, by omega, by omega, f, fn, C.starts_whole whole⟩, fn.trans C.fn0.symm, C.samePos.symm, five0⟩,
    plain, ten, fun f' fn' => ?_⟩
  · rw [owes0, owes_point fn plain ten, owed]
    constructor
    · rintro ⟨⟨owes, ne⟩, binds⟩
      exact ⟨⟨owes, binds⟩, fun eq => ne ((binds_iff C.at' start binds).1 eq)⟩
    · rintro ⟨⟨owes, binds⟩, ne⟩
      exact ⟨⟨owes, fun eq => ne ((binds_iff C.at' start binds).2 eq)⟩, binds⟩
  · rw [fn] at fn'
    cases fn'
    obtain ⟨t', r, there, start'⟩ := binding
    exact .join there start' phase

set_option maxHeartbeats 2000000 in
/-- The rows of a binding statement of a starting call. -/
theorem binding_onward (accepts : sourceRejections prm src ty = []) (texts : ReaderTexts prm src)
    (C : Stands src scope pt0 pt f t pi.stmt)
    (next_ : pi.next = followingWith f.body pt.pos)
    (unmoved : pt0.phase = 0 → partMove? (scopeAt f pt.pos) t.stmt = none) {x : String} {ck0 : List Tree}
    (start : spawnBinding? t = some (x, ck0)) :
    RowFinishes (Onward src pt0 act) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  obtain ⟨a, y, b, c, ck, shape, name, form, same, marked⟩ := carried_binding C.carried start
  have own : spawnBinding? pi.stmt = some (x, ck) := by
    rw [shape, ← name]
    exact letCall_binding (by rw [← shape]; exact form) marked
  have kind : pi.stmt.prod = "let_stmt" := by rw [shape]; rfl
  have noValue : valueForm? pi.stmt = none := by
    rw [shape]
    simp [valueForm?, letCall, Tree.prod, Tree.kids]
  have parts : ∃ k rest rhs e, pi.stmt.kids = k :: .leaf y :: rest ∧
      (k :: .leaf y :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs ∧
        rhs.kids.find? (·.prod == "expr") = some e ∧ e.kids = [.node "call" ck] := by
    refine ⟨.leaf a, [.leaf b, .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c]],
      .node "ordinary_let_rhs" [.node "expr" [.node "call" ck], .leaf c], .node "expr" [.node "call" ck], ?_, ?_, ?_,
      rfl⟩
    · rw [shape]
      rfl
    · simp [Tree.prod]
    · simp [Tree.prod, Tree.kids]
  obtain ⟨k, rest, rhs, e, kids, right, expr, inner⟩ := parts
  have call := spawnCall_of inner marked
  have even := statement_even C.at'
  have block : ∃ ss, blockAt f.body pt.pos.dropLast = some ss := by
    have there := stmtAt_snoc pt.pos.dropLast f.body (pt.pos.getLast?.getD 0) even
    rw [← (snoc_of_statement C.at').1, C.at'] at there
    obtain ⟨ss, block, _⟩ := Option.bind_eq_some_iff.1 there.symm
    exact ⟨ss, block⟩
  obtain ⟨ss, block⟩ := block
  have phases : pt.phase = 0 ∨ pt.phase = 11 ∨ pt.phase = 5 ∨ pt.phase = 6 := C.fits.starts t _ C.at' start
  have early0 : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  have early11 : (leavePhase 0 ≤ 11) = False := eq_false (by decide)
  have early5 : (leavePhase 0 ≤ 5) = False := eq_false (by decide)
  have early6 : (leavePhase 0 ≤ 6) = False := eq_false (by decide)
  have no0 : ((0 : Nat) == 1) = false := rfl
  have no11 : ((11 : Nat) == 1) = false := rfl
  have plainCall : callOf prm src e = none := callOf_none call
  have noObject : objectOf prm src e = none := objectOf_none call
  have phases : (pt.phase = 0 ∨ pt.phase = 11) ∨ pt.phase = 5 ∨ pt.phase = 6 := by omega
  have unmarked : instanceOf? prm src pt.fn none e = none := instanceOf_unmarked call
  have callee : Startable prm src pt.fn (.node "call" ck) := by
    have callee := binding_callee accepts (List.mem_of_find?_eq_some C.fn) C.at' start
    rw [C.name] at callee
    exact same.startable callee
  rcases phases with begins | five | six
  · -- The start, at phase 0 or in the second row.
    cases spawn : spawnOf prm src e with
    | some r =>
      obtain ⟨g, as⟩ := r
      have starts : ∀ args r, (followingWith f.body pt.pos).map (fun q : Arrival =>
          ({ fn := pt.fn, pos := q.1.1, phase := q.1.2 } : SourcePt)) = some r →
          RowFinishes (Onward src pt0 act)
            (.finish (.start (entryWith g).1 args (some (Place.binding act (binderName x pt.pos))) r none)) :=
        fun _ _ resume =>
          .finish _ (starts_binding C begins unmoved start (entry_clear (ps := (entryWith g).2) (spawnOf_fn spawn) rfl)
            (entry_steady (g := g) (ps := (entryWith g).2) rfl) resume)
      rcases begins with h | h <;>
        simp only [stmtRow, h, early0, early11, kind, form, noValue, kids, right, expr, plainCall, spawn,
          no0, no11, name, next_, Bool.false_eq_true, Option.isNone_some, ↓reduceIte] <;>
        (apply RowFinishes.of_withArgs
         intro args
         split
         · exact .outside _
         · split
           · exact starts _ _ (by assumption)
           · exact .outside _)
    | none =>
      cases given : instanceOf? prm src pt.fn (some "spawn") e with
      | some r =>
        obtain ⟨target, as⟩ := r
        have supplies := instance_supplies texts given
        have starts : RowFinishes (Onward src pt0 act) (startTargetRow (fun q _ => q) prm src act pi.scope pi.fuel
            target as (some (Place.binding act (binderName x pt.pos))) ((followingWith f.body pt.pos).map
              (fun q : Arrival => ({ fn := pt.fn, pos := q.1.1, phase := q.1.2 } : SourcePt)))) :=
          of_startTargetRow fun _ _ _ _ entry resume =>
            starts_binding C begins unmoved start (supplied_clear supplies entry) (supplied_steady supplies entry) resume
        rcases begins with h | h <;>
          (simp only [stmtRow, h, early0, early11, kind, form, noValue, kids, right, expr, plainCall, spawn, noObject,
            unmarked, given, no0, no11, name, next_, Bool.false_eq_true, ↓reduceIte]
           exact starts)
      | none =>
        obtain ⟨why, refused⟩ := no_start (act := act) (scope := pi.scope) (fuel := pi.fuel) call callee spawn
        have row : stmtRow (fun q _ => q) prm src info pt act f pi = .outside why := by
          rcases begins with h | h <;>
            simp only [stmtRow, h, early0, early11, kind, form, noValue, kids, right, expr, plainCall, spawn, noObject,
              unmarked, given, refused, no0, no11, Bool.false_eq_true, ↓reduceIte]
        rw [row]
        exact .outside _
  · -- A join point.
    have owed := fun j x' => joined_owed (j := j) (x := x') C.at' start block
    simp only [stmtRow, five, early5, own, block, kind, ↓reduceIte]
    split
    · rename_i n j more chain
      refine .finish _ (joins_binding C five start rfl C.plain (.inl rfl) ?_ fun x' => (owed j x').1 n more chain)
      have mem : j ∈ joinsAt f.body pt.pos.dropLast ss
          (siteKey ss (joinSiteOf f.body pt.pos.dropLast ss (pt.pos.getLast?.getD 0) x)) := by
        refine (List.dropWhile_sublist (fun i => i != pt.pos.getLast?.getD 0)).subset ?_
        rw [chain]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨t', y', ck', there, start', _⟩ := mem_joinsAt mem
      refine ⟨t', _, ?_, start'⟩
      show stmtAt f.body (pt.pos.dropLast ++ [j]) = some t'
      rw [stmtAt_snoc pt.pos.dropLast f.body j even, block, Option.bind_some, there]
    · rename_i last
      exact .finish _ (joins_binding C five start rfl C.plain (.inr rfl) ⟨t, _, C.at', start⟩ fun x' =>
        (owed 0 x').2 fun n j more chain => last n j more chain)
  · -- Past the last join.
    simp only [stmtRow, six, early6, own, block, kind, ↓reduceIte]
    refine of_edge fun a target => ?_
    have lands := (resume_lands _ false _ _ _ even target).fits
    rw [through_stays (target_stays C.at' target)]
    have fnName : src.fn? f.name = some f := by
      rw [C.name]
      exact C.fn
    have six0 : pt0.phase = 6 := by
      rcases C.phase with eq | ⟨zero, _⟩ <;> omega
    refine ⟨⟨fun k => ?_, fun whole =>
      ⟨rfl, lands.2.2.2.1, lands.2.1, lands.2.2.1, lands.2.2.2.2, f, fnName, C.starts_whole whole⟩,
      fnName.trans C.fn0.symm⟩, rfl,
        lands.2.2.2.1, fun f' fn' => ?_⟩
    · rw [owes_point C.fn0 C.samePlain C.ten0, C.samePos, six0,
        owes_point (n := { fn := f.name, pos := a.1.1, phase := a.1.2 }) fnName rfl lands.2.2.2.1]
      exact and_congr_left fun _ => target_owed C.at' start block target
    · have fn' : src.fn? f.name = some f' := fn'
      rw [fnName] at fn'
      cases fn'
      exact lands.1

/-! ## The row at a point of the source -/

theorem of_holdRow {m : PartMove} {second : Nat} (h : Next src pt0 { pt with phase := second }) :
    RowFinishes (Onward src pt0 act) (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ h
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

theorem of_listRow (texts : ReaderTexts prm src) {es : List Tree} {i : Nat} {second : Bool}
    (h : ∀ ph, ph = 17 ∨ 20 ≤ ph → Next src pt0 { pt with phase := ph }) :
    RowFinishes (Onward src pt0 act) (listRow (fun q _ => q) prm src pt act pi es i second) := by
  have after : Next src pt0 { pt with phase := afterListed es.length i } := h _ (by unfold afterListed; split <;> omega)
  unfold listRow
  repeat' first
    | exact .outside _
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact of_callRow (callOf_fn (by assumption)) fun _ eq => some_next eq after)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact of_targetRow (instance_supplies texts (by assumption)) fun _ eq => some_next eq after)
    | exact of_holdRow (h _ (.inr (by omega)))
    | exact of_apply after
    | exact .write _ _ _ (.finish _ after)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

theorem listStage_return {caller : String} {ph : Nat} {r : List Tree × Nat × Bool}
    (h : listStage? prm src caller s ph = some r) :
    s.prod = "return_stmt" ∧ (ph = 0 ∨ 20 ≤ ph) := by
  unfold listStage? at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact ⟨eq_of_beq (by assumption), .inl (by assumption)⟩
    | exact ⟨eq_of_beq (by assumption), .inr (by assumption)⟩

/-- Every row of an accepted source, at a point whose phase fits its
statement, changes what is owed as its control says, and goes on at such
points. -/
theorem sourceRow_onward (accepts : sourceRejections prm src ty = []) (texts : ReaderTexts prm src)
    (steady : Steady src pt) :
    RowFinishes (Onward src pt act) (sourceRowWith (fun q _ => q) prm src posInfo pt act) := by
  obtain ⟨plain, ten, fits⟩ := steady
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    exact .outside _
  | some f =>
    cases at' : stmtAt f.body pt.pos with
    | none =>
      have hi : posInfo f pt.pos = none := by simp [posInfo, at']
      simp only [sourceRowWith, plain, hf, hi]
      exact .outside _
    | some t =>
      obtain ⟨pi, hi, stmt, next_, scopes⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧
          pi.next = followingWith f.body pt.pos ∧ pi.scope = scopeAt f pt.pos := by
        simp only [posInfo, at', Option.map_some]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      have fits := fits f hf
      have here : Stands src pi.scope pt pt f t pi.stmt :=
        ⟨hf, plain, rfl, rfl, plain, .inl rfl, ten, at', .inl stmt, fits⟩
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | some found =>
        obtain ⟨es, i, second⟩ := found
        simp only [sourceRowWith, plain, hf, hi, stage]
        obtain ⟨prod, phase⟩ := listStage_return stage
        have other : spawnBinding? t = none := not_start (by rw [← stmt, prod]; decide)
        refine of_listRow texts fun ph h =>
          here.next (by omega) (by omega) hf plain (goes_own (fun t' at'' => ?_) (own_quiet ?_))
        · rw [at'] at at''
          cases at''
          exact other
        · exact h.elim (fun h => .inr (.inr (.inr (.inr (.inr (.inl h))))))
            fun h => .inr (.inr (.inr (.inr (.inr (.inr h)))))
      | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, hf, hi, stage, moves]
        cases start : spawnBinding? t with
        | none => exact stmtRow_onward accepts texts here next_ start
        | some r => exact binding_onward accepts texts here next_ (fun _ => by rw [← scopes, ← stmt]; exact moves) start
      | some m =>
        by_cases zero : pt.phase = 0
        · simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_left zero]
          refine of_holdRow (here.next (by omega) (by omega) hf plain ⟨fun x => ?_, .begin (.inr rfl), ?_⟩)
          · exact owed_plain (phase := afterPartMove) (by decide) (by decide)
          · show afterPartMove ≠ 4 ∧ afterPartMove ≠ 9 ∧ afterPartMove ≠ 10 ∧ afterPartMove ≠ 16
            decide
        · have moved : SourceStarts.Carries pi.scope t.stmt m.stmt := .inr ⟨m, by rw [← stmt]; exact moves, rfl⟩
          have there : Stands src pi.scope pt { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase } f t
              m.stmt := by
            refine ⟨hf, plain, rfl, rfl, plain, ?_, ?_, at', moved, ?_⟩
            · by_cases second : pt.phase = afterPartMove
              · exact .inr ⟨ite_eq_left second, second⟩
              · exact .inl (ite_eq_right second).symm
            · show (if pt.phase = afterPartMove then 0 else pt.phase) ≠ memberReturnPhase
              split
              · decide
              · exact ten
            · show Fits f.body pt.pos (if pt.phase = afterPartMove then 0 else pt.phase)
              split
              · exact .begin (.inl rfl)
              · exact fits
          have row : RowFinishes (Onward src pt act) (stmtRow (fun q _ => q) prm src posInfo
              { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase } act f
              { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) := by
            cases start : spawnBinding? t with
            | none => exact stmtRow_onward accepts texts there next_ start
            | some r => exact binding_onward accepts texts there next_ (fun none_ => absurd none_ zero) start
          simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_right zero]
          simpa only [plain] using row

end OwedRows

end Kernel
