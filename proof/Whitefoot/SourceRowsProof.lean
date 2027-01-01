module

public import Whitefoot.SourceSites
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.MemberRowsProof
public import Whitefoot.Determinism
public import Whitefoot.OwnProofs.Store

/-!
# Controls of source rows and overlap sites

The premises of part L12 and of `InputsDetermineContexts` that concern the
whole code quantify over stores a walk from the entry need never see. We prove
them on the rows.
Every argument a starting row passes is a value [WAIT-3]. The only rows
that give overlap sites are the rows of `siteRow`, which list the cells the
site's members accumulate (`SourceSite.cells`).
An atomic statement's guard names no one-word cell [SHARE-2].

An ordinary call or an overlap member can still take a reference. Only the
starting row checks the result of `withArgs` for references.
-/

@[expose] public section


namespace Kernel

variable {P P' : Type}

/-! ## The construct table and the site rows -/

/-- What a source row guarantees at a start. -/
def Control.Plain : Control P → Prop
  | .start _ args _ _ _ => ∀ a ∈ args, ∃ v, a.2 = .owned v
  | _ => True

/-- A whole-statement start accounts for a `join`. A `joinOne` is at an
ordinary statement's phase 5 and is the first control of that row in every
activation. -/
def Control.SourceJoins (mk : SourcePt → List Passed → P) (prm : RowParams)
    (src : Source) (info : PosLookup) (pt : SourcePt) : Control P → Prop
  | .join _ => ∃ f, src.fn? pt.fn = some f ∧ startsWhole f.body = true
  | .joinOne _ _ => ∃ f pi, src.fn? pt.fn = some f ∧ info f pt.pos = some pi ∧
      pt.phase = 5 ∧ pt.caller = none ∧
      ∀ act, ∃ dest next, sourceRowWith mk prm src info pt act = .finish (.joinOne dest next)
  | _ => True

private theorem ownedAll_some {args : List (String × Held)} {vs : List Owned}
    (ok : ownedAll (args.map (·.2)) = some vs) : ∀ a ∈ args, ∃ v, a.2 = .owned v := by
  induction args generalizing vs with
  | nil => simp
  | cons a args ih =>
    obtain ⟨name, h⟩ := a
    cases h with
    | ref _ | range _ _ => cases ok
    | owned v =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨v, rfl⟩
      · cases ht : ownedAll (args.map (·.2)) with
        | none => simp [ownedAll, ht] at ok
        | some vs' => exact ih ht a ha

/-- A release the parameters owe an activation: of a binding an edge leaves, of
the value an assignment displaces, of a call statement's result, of what is
left of a binding a part moves out of, of the unused result of a function with
no source body, by the walk its instance gives, of a handle no binding takes,
or of a field that a pattern leaves to `..` [PROV-7]. -/
def RowParams.Owes (prm : RowParams) (src : Source) (act : ActId) (e : Place × (Owned → List ObjId)) : Prop :=
  (∃ q gone, e ∈ prm.release q act gone) ∨ (∃ q, prm.displaced src q act = some (.held e.2)) ∨
    (∃ q g ws, prm.discarded q g = some ws ∧ e.2 ∈ ws) ∨
    (∃ q ended rest, prm.remaining q act ended = some rest ∧ e ∈ rest) ∨
    (∃ caller at_ t, prm.target caller at_ = some t ∧ e.2 = t.release) ∨ e.2 = prm.handleWalk ∨
    ∃ q p, prm.parts q act = some p ∧ e ∈ p.covered.map (·.2)

/-- Besides the start and overlap properties, record where each function
carried by a control came from, before considering any particular program.
A self-tail transfer goes to the entry of the function that holds it and owes
the releases of a return there [FN-10]. A start of a supplied function takes
the walk of the instance its call names. No row of the construct table
launches a site. An atomic statement's header is read at a statement of that
form. -/
def Control.FromSource (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) : Control P → Prop
  | .start entry args dest _ walk =>
    (∀ a ∈ args, ∃ v, a.2 = .owned v) ∧
      ((∃ q f, entry = mk (entryWith f).1 (entryWith f).2 ∧
          walk = if dest.isNone then prm.resultRelease q f else none) ∨
        ∃ caller at_ t e, prm.target caller at_ = some t ∧ entry = mk e [] ∧
          walk = if dest.isNone then some t.release else none)
  | .atomicBegin _ h _ => h = { atomicHeaderBy info prm src pt act with beside := h.beside } ∧
      ∃ f pi, src.fn? pt.fn = some f ∧ info f pt.pos = some pi ∧ pi.stmt.prod = "atomic_stmt"
  | .create k w _ _ _ => ∃ path, prm.callee src path = .object (.create k w)
  | .scopeExit _ rel _ => ∀ e ∈ rel, prm.Owes src act e
  | .tail entry _ rel => ∃ f, src.fn? pt.fn = some f ∧ entry = mk (entryWith f).1 (entryWith f).2 ∧
      ∃ q gone, rel = prm.release q act gone
  | .overlap _ _ _ => False
  | ctl => ctl.Plain

/-- The same of the row of one statement, whose atomic header is read from
that statement. -/
def Control.FromStmt (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) : Control P → Prop
  | .start entry args dest _ walk =>
    (∀ a ∈ args, ∃ v, a.2 = .owned v) ∧
      ((∃ f, entry = mk (entryWith f).1 (entryWith f).2 ∧
          walk = if dest.isNone then prm.resultRelease pt f else none) ∨
        ∃ caller at_ t e, prm.target caller at_ = some t ∧ entry = mk e [] ∧
          walk = if dest.isNone then some t.release else none)
  | .atomicBegin _ h _ => ∃ k ro, pi.stmt.prod = "atomic_stmt" ∧
      atomicChoice prm src pt (atomicTargets pi.stmt).length = .ok (k, ro) ∧
        h = { atomicHeader prm src pt act pi ro with beside := h.beside }
  | .create k w _ _ _ => ∃ path, prm.callee src path = .object (.create k w)
  | .scopeExit _ rel _ => ∀ e ∈ rel, prm.Owes src act e
  | .tail entry _ rel => entry = mk (entryWith f).1 (entryWith f).2 ∧ ∃ q gone, rel = prm.release q act gone
  | .overlap _ _ _ => False
  | ctl => ctl.Plain

/-- When the row of one statement can join. -/
def Control.StmtJoins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (f : SourceFn) (pi : PosInfo) : Control P → Prop
  | .join _ => startsWhole f.body = true
  | .joinOne _ _ => pt.phase = 5 ∧
      ∀ act, ∃ dest next, stmtRow mk prm src info pt act f pi = .finish (.joinOne dest next)
  | _ => True

private theorem begins {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {pt : SourcePt}
    {f : SourceFn} {pi : PosInfo} {k : Nat} {ro : Bool} {act : ActId} {o : ObjId} {beside : List ObjId} {next : P}
    (kind : pi.stmt.prod = "atomic_stmt")
    (choice : atomicChoice prm src pt (atomicTargets pi.stmt).length = .ok (k, ro)) :
    Control.FromStmt mk prm src pt act f pi
      (.atomicBegin o { atomicHeader prm src pt act pi ro with beside } next) :=
  ⟨k, ro, kind, choice, rfl⟩

/-- A row's controls come from the source where its statement's do and its
atomic header, if it begins an atomic statement, is the source's. -/
theorem Control.FromStmt.fromSource {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source}
    {info : PosLookup} {pt at_ : SourcePt} {act : ActId} {f : SourceFn} {pi : PosInfo} {c : Control P}
    (fn : src.fn? pt.fn = some f)
    (header : ∀ k ro, pi.stmt.prod = "atomic_stmt" →
      atomicChoice prm src at_ (atomicTargets pi.stmt).length = .ok (k, ro) →
      atomicHeader prm src at_ act pi ro = atomicHeaderBy info prm src pt act ∧
        ∃ f pi, src.fn? pt.fn = some f ∧ info f pt.pos = some pi ∧ pi.stmt.prod = "atomic_stmt")
    (h : Control.FromStmt mk prm src at_ act f pi c) : Control.FromSource mk prm src info pt act c := by
  cases c
  case start =>
    obtain ⟨owned, ⟨g, from_⟩ | supplied⟩ := h
    · exact ⟨owned, Or.inl ⟨at_, g, from_⟩⟩
    · exact ⟨owned, Or.inr supplied⟩
  case atomicBegin =>
    obtain ⟨k, ro, kind, choice, eq⟩ := h
    obtain ⟨same, stands⟩ := header k ro kind choice
    rw [same] at eq
    exact ⟨eq, stands⟩
  case tail => exact ⟨f, fn, h⟩
  all_goals exact h

/-- The statement a part move leaves for its second row is of the same form,
and an atomic statement moves no part. -/
theorem partMove_not_atomic {scope : List (String × String)} {s : Tree} {m : PartMove}
    (h : partMove? scope s = some m) : m.stmt.prod ≠ "atomic_stmt" := by
  by_cases atomic : s.prod = "atomic_stmt"
  · have none_ended : endedOwners scope s = [] := by simp [endedOwners, rowExprs, atomic] <;> rfl
    simp only [partMove?, none_ended] at h
    cases h
  · unfold partMove? at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      exact atomic

private theorem header_eq {info : PosLookup} {prm : RowParams} {src : Source} {pt : SourcePt}
    {f : SourceFn} {pi : PosInfo} {k : Nat} {ro : Bool} {act : ActId}
    (fn : src.fn? pt.fn = some f) (pos : info f pt.pos = some pi)
    (choice : atomicChoice prm src pt (atomicTargets pi.stmt).length = .ok (k, ro)) :
    atomicHeader prm src pt act pi ro = atomicHeaderBy info prm src pt act := by
  simp only [atomicHeaderBy, fn, pos, choice]

private theorem creation_source {prm : RowParams} {src : Source} {e : Tree} {k : ObjKind}
    {w : Owned → List ObjId} {args : List Tree}
    (ho : objectOf prm src e = some (.create k w, args)) :
    ∃ path, prm.callee src path = .object (.create k w) := by
  unfold objectOf resolveCall at ho
  repeat' split at ho
  all_goals first
    | (cases ho; done)
    | (cases ho
       rename_i he
       split at he
       · exact ⟨_, he⟩
       · cases he)

private theorem startsTarget {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {info : PosLookup}
    {pt : SourcePt} {act : ActId} {f : SourceFn} {pi : PosInfo} {scope : List (String × String)} {fuel : Nat}
    {caller : String} {marked : Option String} {e : Tree} {t : CallTarget} {as : List Tree} {dest : Option Place}
    {resume : Option P} (h : instanceOf? prm src caller marked e = some (t, as)) :
    RowFinishes (fun c => Control.FromStmt mk prm src pt act f pi c ∧ Control.StmtJoins mk prm src info pt f pi c)
      (startTargetRow mk prm src act scope fuel t as dest resume) := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact RowFinishes.of_startTargetRow fun e args vs r owned =>
    ⟨⟨ownedAll_some owned, Or.inr ⟨caller, at_, t, e, given, rfl, rfl⟩⟩, True.intro⟩

set_option maxHeartbeats 4000000 in
private theorem stmtRow_origin_and_joins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) :
    RowFinishes (fun c => Control.FromStmt mk prm src pt act f pi c ∧ Control.StmtJoins mk prm src info pt f pi c)
      (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, takeParts, withCovered, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  -- Follow the row constructors. At a start, splitting the ownedAll
  -- test gives its success equation. Reduce a value initializer's
  -- selected continuation at the value read before splitting its match.
  repeat' first
    | exact .outside _
    | exact .finish _ ⟨True.intro, True.intro⟩
    | (apply RowFinishes.finish
       refine ⟨?_, True.intro⟩
       first
         | exact ⟨ownedAll_some (by assumption), Or.inl ⟨_, rfl, rfl⟩⟩
         | exact fun _ he => Or.inl ⟨_, _, he⟩
         | exact fun _ he => by
             obtain rfl := List.mem_singleton.mp he
             exact Or.inr (Or.inl ⟨_, by assumption⟩)
         | exact fun _ he => by
             obtain rfl := List.mem_singleton.mp he
             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
         | (rename_i found
            obtain ⟨c, _, found⟩ := Option.bind_eq_some_iff.mp found
            obtain ⟨at_, given⟩ := instanceOf?_target found
            refine fun _ he => ?_
            obtain rfl := List.mem_singleton.mp he
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, at_, _, given, rfl⟩)))))
         | (apply begins <;> assumption)
         | (apply creation_source <;> assumption))
    | (refine .finish _ ⟨True.intro, show startsWhole f.body = true from ?_⟩
       first
         | assumption
         | exact (Bool.and_eq_true_iff.mp (by assumption)).2)
    | exact RowFinishes.of_tailRow fun _ gone => ⟨⟨rfl, pt, gone, rfl⟩, True.intro⟩
    | (apply RowFinishes.of_edge (fun _ => ⟨True.intro, True.intro⟩)
       intro _ _ _ owed
       refine ⟨fun e he => ?_, True.intro⟩
       rcases owed e he with own | gone
       · first
         | (cases own; done)
         | (obtain rfl := List.mem_singleton.mp own
            exact Or.inr (Or.inl ⟨_, by assumption⟩))
         | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, by assumption, (List.of_mem_zip own).2⟩))
         | (obtain ⟨p, given, _, rfl⟩ := TakenParts.covering_some (by assumption)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, p, given, own⟩))))))
       · exact Or.inl gone)
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
        (fun _ _ _ _ _ _ => ⟨True.intro, True.intro⟩) (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
    | exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
        (fun _ _ _ _ _ _ => ⟨True.intro, True.intro⟩) (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
    | exact startsTarget (by assumption)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split
  all_goals
    have phase : pt.phase = 5 := by assumption
    refine .finish _ ⟨True.intro, phase, ?_⟩
    intro other
    simp_all only [stmtRow, show ¬ leavePhase 0 ≤ 5 from by decide, ↓reduceIte]
    exact ⟨_, _, rfl⟩

private theorem holdRow_origin_and_joins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes (fun c => Control.FromSource mk prm src info pt act c ∧ Control.SourceJoins mk prm src info pt c)
      (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ ⟨fun _ he => Or.inr (Or.inr (Or.inr (Or.inl ⟨pt, m.ended, rest, left, he⟩))), True.intro⟩
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

private theorem listRow_origin_and_joins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowFinishes (fun c => Control.FromSource mk prm src info pt act c ∧ Control.SourceJoins mk prm src info pt c)
      (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  repeat' first
    | exact .outside _
    | exact .finish _ ⟨True.intro, True.intro⟩
    | exact holdRow_origin_and_joins mk prm src info pt act pi _ _
    | (refine .finish _ ⟨?_, True.intro⟩
       apply creation_source <;> assumption)
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
        (fun _ _ _ _ _ _ => ⟨True.intro, True.intro⟩) (fun _ _ _ _ => ⟨True.intro, True.intro⟩)
    | apply RowFinishes.write
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

private theorem sourceRowWith_origin_and_joins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun c => Control.FromSource mk prm src info pt act c ∧ Control.SourceJoins mk prm src info pt c)
      (sourceRowWith mk prm src info pt act) := by
  cases ordinary : pt.caller
  case some =>
    simp only [sourceRowWith, ordinary]
    exact .outside _
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, ordinary, hf]
    exact .outside _
  | some f =>
    cases hi : info f pt.pos with
    | none =>
      simp only [sourceRowWith, ordinary, hf, hi]
      exact .outside _
    | some pi =>
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | some found =>
        obtain ⟨es, i, second⟩ := found
        have row : sourceRowWith mk prm src info pt act = listRow mk prm src pt act pi es i second := by
          simp only [sourceRowWith, ordinary, hf, hi, stage]
        rw [row]
        exact listRow_origin_and_joins mk prm src info pt act pi es i second
      | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        have row : ∀ act, sourceRowWith mk prm src info pt act = stmtRow mk prm src info pt act f pi := by
          intro act
          simp only [sourceRowWith, ordinary, hf, hi, stage, moves]
        rw [row]
        apply (stmtRow_origin_and_joins mk prm src info pt act f pi).mono
        rintro c ⟨origin, joins⟩
        refine ⟨origin.fromSource hf fun _ _ kind choice =>
          ⟨header_eq hf hi choice, f, pi, hf, hi, kind⟩, ?_⟩
        cases c
        case join => exact ⟨f, hf, joins⟩
        case joinOne =>
          obtain ⟨phase, same⟩ := joins
          refine ⟨f, pi, hf, hi, phase, ordinary, ?_⟩
          intro act
          rw [row]
          exact same act
        all_goals exact True.intro
      | some m =>
        by_cases start : pt.phase = 0
        · have row : sourceRowWith mk prm src info pt act = holdRow mk prm src pt act pi m := by
            simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_left start]
          rw [row]
          exact holdRow_origin_and_joins mk prm src info pt act pi m _
        · have row : ∀ act, sourceRowWith mk prm src info pt act =
              stmtRow mk prm src info { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase } act f
                { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } := by
            intro act
            simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_right start]
          rw [row]
          apply (stmtRow_origin_and_joins mk prm src info _ act f _).mono
          rintro c ⟨origin, joins⟩
          refine ⟨origin.fromSource hf fun _ _ kind _ => absurd kind (partMove_not_atomic moves), ?_⟩
          cases c
          case join => exact ⟨f, hf, joins⟩
          case joinOne =>
            obtain ⟨phase, same⟩ := joins
            have phase : pt.phase = 5 := by
              by_cases second : pt.phase = afterPartMove
              · simp [second] at phase
              · simpa [second] using phase
            refine ⟨f, pi, hf, hi, phase, ordinary, ?_⟩
            intro act
            rw [row]
            exact same act
          all_goals exact True.intro

theorem sourceRowWith_fromSource (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes (Control.FromSource mk prm src info pt act) (sourceRowWith mk prm src info pt act) :=
  (sourceRowWith_origin_and_joins mk prm src info pt act).mono fun _ h => h.1

/-- At a point whose statement is atomic, the row begins it only if the
source selected a target. This rules out the default header of
`atomicHeaderBy` at a waiting frame. -/
theorem atomicRow_choice {prm : RowParams} {src : Source} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (fn : src.fn? pt.fn = some f) (info : posInfo f pt.pos = some pi) (kind : pi.stmt.prod = "atomic_stmt")
    (act : ActId) :
    RowFinishes (fun c => ∀ o header next, c = .atomicBegin o header next →
      ∃ k ro, atomicChoice prm src pt (atomicTargets pi.stmt).length = .ok (k, ro))
      (sourceRowOf prm src posInfo pt act) := by
  cases caller : pt.caller with
  | some _ =>
    simp only [sourceRowOf, sourceRowWith, caller]
    exact .outside _
  | none =>
    have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by rw [listStage?, kind] <;> rfl
    have noMoves : partMove? pi.scope pi.stmt = none := by
      have ended : endedOwners pi.scope pi.stmt = [] := by simp [endedOwners, rowExprs, kind] <;> rfl
      rw [partMove?, ended]
    have same : sourceRowOf prm src posInfo pt act =
        stmtRow (fun q _ => q) prm src posInfo pt act f pi := by
      simp only [sourceRowOf, sourceRowWith, caller, fn, info, stage, noMoves]
    rw [same]
    apply (stmtRow_origin_and_joins (fun q _ => q) prm src posInfo pt act f pi).mono
    rintro _ ⟨origin, _⟩ o header next rfl
    obtain ⟨k, ro, _, choice, _⟩ := origin
    exact ⟨k, ro, choice⟩

/-- The construct rows can start a call only through the check in
`startTo`. They produce no overlap control. This holds for any choice of
point representation and position lookup. -/
theorem sourceRowWith_finishes (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Plain (sourceRowWith mk prm src info pt act) := by
  apply (sourceRowWith_fromSource mk prm src info pt act).mono
  intro ctl h
  cases ctl <;> first | exact h | exact h.1 | exact True.intro | exact h.elim

/-- The join controls of a construct row, including those in its read and
consumption continuations, satisfy the source's join conditions. -/
theorem sourceRowWith_joins (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes (Control.SourceJoins mk prm src info pt) (sourceRowWith mk prm src info pt act) :=
  (sourceRowWith_origin_and_joins mk prm src info pt act).mono fun _ h => h.2

/-- What a row guarantees at the start of an atomic statement: its guard names
no one-word cell. -/
def Control.NamesNoWord : Control P → Prop
  | .atomicBegin _ h _ => h.words = []
  | _ => True

theorem sourceRowWith_namesNoWord (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.NamesNoWord (sourceRowWith mk prm src info pt act) := by
  apply (sourceRowWith_fromSource mk prm src info pt act).mono
  intro ctl h
  cases ctl
  case atomicBegin o hd next =>
    have eq : hd = { atomicHeaderBy info prm src pt act with beside := hd.beside } := h.1
    exact (congrArg Atomic.words eq).trans (atomicHeaderBy_words info prm src pt act)
  all_goals exact True.intro

/-- The header of a counted loop that is a site only goes on. -/
theorem loopHeaderRow_finishes {Q : Control SourcePt → Prop} (goes : ∀ q, Q (.goto q)) (f : SourceFn)
    (pt : SourcePt) (act : ActId) : RowFinishes Q (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · exact readRefs_finishes _ (fun _ => .finish _ (goes _)) _ _
      · exact .finish _ (goes _)
    · exact .outside _

/-- The step after a loop's iterations only goes on. -/
theorem loopEndRow_finishes {Q : Control SourcePt → Prop} (goes : ∀ q, Q (.goto q)) (f : SourceFn)
    (pt : SourcePt) (act : ActId) : RowFinishes Q (loopEndRow f pt act) := by
  unfold loopEndRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => ?_
    split
    · exact .write _ _ _ (.finish _ (goes _))
    · exact .outside _

/-- An edge that owes nothing of its own goes on, or ends scopes with the
releases the reader gives. -/
theorem edge_finishes {Q : Control SourcePt → Prop} {prm : RowParams} {f : SourceFn} {act : ActId} {pos : SPos}
    {phase : Nat} {target : Option Arrival} (goes : ∀ q, Q (.goto q))
    (exits : ∀ ends rel q, (∀ e ∈ rel, ∃ pt gone, e ∈ prm.release pt act gone) → Q (.scopeExit ends rel q)) :
    RowFinishes Q (edge (fun q _ => q) prm posInfo f act pos phase [] target) := by
  unfold edge
  split
  · exact .outside _
  · dsimp only
    split
    · exact .finish _ (goes _)
    · refine .finish _ (exits _ _ _ fun e he => ?_)
      first
        | exact ⟨_, _, he⟩
        | (subst_vars; exact ⟨_, _, he⟩)

theorem SiteCode.plainRow_finishes {Q : Control SourcePt → Prop} (c : SiteCode) (pt : SourcePt) (act : ActId)
    (source : RowFinishes Q (sourceRowOf c.base.params c.base.source posInfo pt act)) (goes : ∀ q, Q (.goto q))
    (exits : ∀ ends rel q, (∀ e ∈ rel, ∃ pt gone, e ∈ c.base.params.release pt act gone) →
      Q (.scopeExit ends rel q)) : RowFinishes Q (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  split
  · exact source
  · split
    · exact loopHeaderRow_finishes goes _ _ _
    · split
      · exact loopEndRow_finishes goes _ _ _
      · split
        · exact edge_finishes goes exits
        · exact source

theorem siteRow_finishes (prm : RowParams) (src : Source) (s : SourceSite) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Plain (siteRow prm src s pt act) := by
  unfold siteRow
  dsimp only
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
    | split

theorem memberCallRow_finishes {Q : Control SourcePt → Prop} (prm : RowParams) (src : Source) (pt : SourcePt)
    (caller : ActId) (calls : ∀ e as dests q, q.caller = some (.call caller) → Q (.call e as dests q)) :
    RowFinishes Q (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · split
    · split
      · exact .outside _
      · split
        · unfold callRow
          apply RowFinishes.of_withArgs
          intro args
          split
          · rename_i resumed
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
            exact .finish _ (calls _ _ _ _ rfl)
          · exact .outside _
        · exact .outside _
    · exact .outside _

theorem MemberAt.control_plainEnds (w : MemberAt) (own : ActId) {c : Control SourcePt} (h : c.Plain) :
    (w.control own c).Plain := by
  cases c with
  | start e as dest q walk =>
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, eq⟩ := h b hb
    refine ⟨v, ?_⟩
    show w.held own b.2 = _
    rw [eq]
    rfl
  | _ => exact True.intro

theorem SiteCode.rowAt_finishes (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Plain (Code.rowAt c pt act) := by
  have source : ∀ q, RowFinishes Control.Plain (sourceRowOf c.base.params c.base.source posInfo q act) :=
    fun _ => sourceRowWith_finishes _ _ _ _ _ _
  have plain : ∀ q, RowFinishes Control.Plain (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  have marked : ∀ q, RowFinishes Control.Plain (c.marking.plainRow q act) := fun q =>
    c.marking.plainRow_finishes q act (sourceRowWith_finishes _ _ _ _ _ _) (fun _ => True.intro)
      fun _ _ _ _ => True.intro
  exact c.rowAt_cases pt act (fun _ _ => siteRow_finishes _ _ _ _ _) (source pt) (fun _ => plain pt)
    (.finish _ True.intro) (fun w => w.handBack_finishes act True.intro)
    (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
    fun w _ _ => w.row_finishes act (fun _ => w.control_plainEnds act) (marked _)

theorem MemberAt.control_namesNoWord (w : MemberAt) (own : ActId) {c : Control SourcePt} (h : c.NamesNoWord) :
    (w.control own c).NamesNoWord := by
  cases c with
  | atomicBegin o header q =>
    have none : header.words = [] := h
    show header.words.map _ = []
    rw [none]
    rfl
  | _ => exact True.intro

theorem SiteCode.rowAt_namesNoWord (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.NamesNoWord (Code.rowAt c pt act) := by
  have source : ∀ q, RowFinishes Control.NamesNoWord (sourceRowOf c.base.params c.base.source posInfo q act) :=
    fun _ => sourceRowWith_namesNoWord _ _ _ _ _ _
  have plain : ∀ q, RowFinishes Control.NamesNoWord (c.plainRow q act) := fun q =>
    c.plainRow_finishes q act (source q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  have marked : ∀ q, RowFinishes Control.NamesNoWord (c.marking.plainRow q act) := fun q =>
    c.marking.plainRow_finishes q act (sourceRowWith_namesNoWord _ _ _ _ _ _) (fun _ => True.intro)
      fun _ _ _ _ => True.intro
  refine c.rowAt_cases pt act (fun s _ => ?_) (source pt) (fun _ => plain pt)
    (.finish _ True.intro) (fun w => w.handBack_finishes act True.intro)
    (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
    fun w _ _ => w.row_finishes act (fun _ => w.control_namesNoWord act) (marked _)
  unfold siteRow
  dsimp only
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
    | split

/-! ## The premises about the code: of part L12, and of `InputsDetermineContexts` -/

theorem siteCode_guardsNameNoWord (c : SiteCode) : GuardsNameNoWord c := by
  intro pt act r s s' accs o h next run
  exact own_execRow_finishes r (c.rowAt_namesNoWord pt act) run

theorem siteCode_startArgsAreValues (c : SiteCode) : StartArgsAreValues c := by
  intro pt act r s s' accs entry args dest next walk h
  exact own_execRow_finishes r (c.rowAt_finishes pt act) h

end Kernel
