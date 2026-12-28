import Whitefoot.DescribeProof.LedMatches

/-!
# Length observations across a cut of the acts (part L8, #2191)

A bound may have been checked before the rest of a place's offsets
were evaluated. Use the observation named there on the two contents
now being compared. Only the nodes of the offsets on the path to the
base have to agree between the two states.
-/

namespace Kernel.LedAlike

open StateProof

variable {σ : StateSetting}

/-- Extend the actual offsets on the path to an interpretation for all
the position comparisons of the earlier state. -/
theorem path_indices {st check : State σ} {v : SValuation} {path : SPath}
    (well : st.WellFormed = true) (entry : Store) (d : FormalReads)
    (nodes : ∀ i ∈ path.subscripts, check.node? (check.canon i) = st.node? (st.canon i))
    (offsets : ∀ i ∈ path.subscripts, ∃ z, offsetAt st v i = some z) :
    ∃ idx, IndexAgrees check (frozenIndex st entry (evalAll σ v st) d) idx ∧
      ∀ i ∈ path.subscripts, idx i = offsetAt st v i := by
  refine ⟨fun i => if i ∈ path.subscripts then offsetAt st v i else matchIndex check (evalAll σ v st) i,
    ?_, fun i mem => ite_eq_left mem⟩
  intro i t matches_ z value
  dsimp only
  split
  · next mem =>
    obtain ⟨k, offset⟩ := offsets i mem
    exact direct_index well entry d (nodes i mem) offset matches_ z value
  · exact matchIndex_agrees check st entry (evalAll σ v st) d _ _ matches_ z value

/-- A whole observation identifies the child itself. A measure
observation identifies just the measure, even below a run element. -/
theorem known_at_walk (laws : StateLaws σ) {st check : State σ} {v : SValuation} {a : ArrivalAt σ}
    {d : FormalReads} {root ver m : String} {ty el u : σ.Ty} {V W X x y : Owned} {q : Path}
    {first front : SPath} {n : Int}
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v) (formal : st.formal? root = some d)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (start : WalkStart st v a d ty V first el W X)
    (walkX : walkPath σ (offsetAt st v) X el front = some (q, u))
    (atX : X.at? q = some x) (atW : W.at? q = some y)
    (before : check.formal? root = some d)
    (nodes : ∀ i ∈ (first ++ front).subscripts, check.node? (check.canon i) = st.node? (st.canon i)) :
    (check.versionRead root (first ++ front) = true → y = x) ∧
    (check.measureKnown root (first ++ front) m = true → σ.measure u m x = some n →
      σ.measure u m y = some n) := by
  obtain ⟨_, _, agrees⟩ := covers.2.2.2.1 (root, ver) (mem_of_lookup _ at_)
  dsimp only at agrees
  unfold RootAgreement at agrees
  rw [formal] at agrees
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agrees
  cases typed.symm.trans parts.verTy
  have held := capture.trans parts.capture
  have offsets := walk_indexed _ X el _ walkX
  obtain ⟨idx, index, same⟩ := path_indices (v := v) well a.entry d nodes (by
    cases start with
    | plain _ _ _ => exact offsets
    | @run _ _ _ name _ _ _ _ _ _ _ offset _ _ _ _ _ =>
      intro i mem
      change i ∈ name :: front.subscripts at mem
      rcases List.mem_cons.1 mem with rfl | rest
      · exact ⟨_, offset⟩
      · exact offsets i rest)
  have tail : ∀ i ∈ front.subscripts, offsetAt st v i = idx i := by
    intro i mem
    apply Eq.symm
    apply same
    unfold SPath.subscripts at mem ⊢
    rw [List.filterMap_append, List.mem_append]
    exact Or.inr mem
  rw [walkPath_congr X el front tail] at walkX
  constructor
  · intro read
    obtain ⟨o, member, follows⟩ := versionRead_follows index before read
    obtain ⟨equal, each⟩ := region_agrees member parts.agree parts.typed
    rw [value] at equal
    cases start with
    | plain mode cap actual =>
      cases held.symm.trans cap
      rw [captureContents, actual, mode] at equal each
      obtain ⟨_, present, _, found⟩ := follows_walk follows [] _ _ _ _ _ _ equal each walkX atX
      cases present
      exact Option.some.inj (atW.symm.trans found)
    | @run b es ks name z place el W X mode cap offset low picked element child actual =>
      cases held.symm.trans cap
      rw [captureContents, mode] at equal each
      have inside : z.toNat < (projectRange a.store es).partCount := by
        rw [projectRange_count]
        exact (List.getElem?_eq_some_iff.1 picked).1
      have first_ : (projectRange a.store es).at? [z.toNat] = some X := by
        rw [projectRange_get, picked, Option.bind_some, actual]
      obtain ⟨_, _, present, found, _, part⟩ := follows_slot follows
        ((same name List.mem_cons_self).trans offset) low element inside first_ equal each walkX atX
      cases present
      cases child.symm.trans found
      exact Option.some.inj (atW.symm.trans part)
  · intro known measured
    obtain ⟨o, member, along⟩ := measureKnown_along index before known
    obtain ⟨equal, each⟩ := region_agrees member parts.agree parts.typed
    rw [value] at equal
    cases start with
    | plain mode cap actual =>
      cases held.symm.trans cap
      rw [captureContents, actual, mode] at equal each
      obtain ⟨_, _, present, _, found, result⟩ := measure_walk along equal each walkX atX measured
      cases present
      cases atW.symm.trans found
      exact result
    | @run b es ks name z place el W X mode cap offset low picked element child actual =>
      cases held.symm.trans cap
      rw [captureContents, mode] at equal each
      have inside : z.toNat < (projectRange a.store es).partCount := by
        rw [projectRange_count]
        exact (List.getElem?_eq_some_iff.1 picked).1
      have first_ : (projectRange a.store es).at? [z.toNat] = some X := by
        rw [projectRange_get, picked, Option.bind_some, actual]
      cases along with
      | @cons s _ o _ step down =>
        rw [List.cons_append] at equal each
        cases s <;> simp only [SameStep] at step
        · cases ((same name List.mem_cons_self).trans offset).symm.trans step
          rw [observe_slot _ z _ [] ty el _ element, ite_eq_left ⟨low, inside⟩] at equal each
          rw [observe_slot _ z _ [] ty el V element] at equal
          by_cases room : 0 ≤ z ∧ z.toNat < V.partCount
          · rw [ite_eq_left room] at equal
            dsimp only at equal each
            rw [first_] at equal each
            rw [child] at equal
            obtain ⟨_, _, present, _, found, result⟩ := measure_walk down (List.cons.inj equal).2
              (fun p h => each p (List.mem_cons_of_mem _ h)) walkX atX measured
            cases present
            cases atW.symm.trans found
            exact result
          · rw [ite_eq_right room] at equal
            exact nomatch congrArg ObservedPart.number (List.cons.inj equal).1
        · rw [observe_missing] at each
          exact nomatch each _ List.mem_cons_self

/-- Apply the checked bound to this pair of typed children. The earlier
valuation supplies the offset. The current one identifies any observed
length or whole value. -/
theorem slot_at_walk (laws : StateLaws σ) {st check : State σ} {v : SValuation} {a : ArrivalAt σ}
    {d : FormalReads} {root ver i : String} {ty el u : σ.Ty} {V W X x y : Owned} {q : Path}
    {first front : SPath} {z : Int} {b : Nat} {g : Bool} {t : σ.Ty}
    {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v) (formal : st.formal? root = some d)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (start : WalkStart st v a d ty V first el W X)
    (walkX : walkPath σ (offsetAt st v) X el front = some (q, u))
    (atX : X.at? q = some x) (atW : W.at? q = some y)
    (before : check.formal? root = some d)
    (nodes : ∀ i ∈ (first ++ front).subscripts, check.node? (check.canon i) = st.node? (st.canon i))
    {a₀ : ArrivalAt σ} {v₀ : SValuation} {ver₀ : String}
    (formed : check.WellFormed = true) (covered : CoversUnder σ check a₀ v₀) (folds : StoresFold a₀)
    (whole : first ++ front ≠ [] ∨ check.projectionOf root = none)
    (subs : (first ++ front).subscripts.all check.readsVal = true)
    (offset : OperandHolds σ check v₀ i (.owned (.int b g z)))
    (rooted : check.rootVer root = some ver₀) (type₀ : check.tyOf ver₀ = some ty)
    (element : σ.element u = some t) (plain : slotIsOffset σ u = true) (single : σ.selectsElement u = true)
    (typedW : σ.typed y u = true) (typedX : σ.typed x u = true)
    (bounded : Bounded derives check root (first ++ front) i) : σ.slot u y z = σ.slot u x z := by
  have leads : pathTy σ ty (first ++ front) = some u := by
    have rest := Writes.walk_type walkX
    cases start with
    | plain _ _ _ => exact rest
    | run _ _ _ _ _ elTy _ _ => simp only [List.singleton_append, pathTy, elTy, Option.bind_some, rest]
  obtain ⟨n, len, _⟩ := laws.measure_present u "len" x typedX (laws.element_len u t element)
  obtain ⟨read, known⟩ := known_at_walk (m := "len") (n := n) laws well covers formal at_ typed value
    capture start walkX atX atW before nodes
  exact slot_bounded laws sound formed covered folds whole subs offset rooted type₀ leads element plain single
    typedW typedX read (fun h => (known h len).trans len.symm) bounded

/-- The facts about the checking state used at one step. The version
names at the two cuts need not agree. -/
structure CheckedAt (derives : State σ → Obligation → Bool) (st : State σ) (v : SValuation)
    (a : ArrivalAt σ) (root : String) (d : FormalReads) (ty : σ.Ty) (path : SPath) (step : SStep)
    (check : State σ) (u : SValuation) (b : ArrivalAt σ) : Prop where
  well : check.WellFormed = true
  covers : CoversUnder σ check b u
  folds : StoresFold b
  formal : check.formal? root = some d
  version : ∃ ver, check.rootVer root = some ver ∧ check.tyOf ver = some ty
  nodes : ∀ i ∈ path.subscripts, check.node? (check.canon i) = st.node? (st.canon i)
  subs : path.subscripts.all check.readsVal = true
  operand : ∀ i, step = .index i → ∀ z, offsetAt st v i = some z →
    ∃ bits sign, OperandHolds σ check u i (.owned (.int bits sign z))
  listed : check.partListed derives root path step = true
  bound : ∀ i, step = .index i → Bounded derives check root path i
  positions : ∀ s ∈ path ++ [step],
    Positions (offsetAt st v) (frozenIndex st a.entry (evalAll σ v st) d) (check.isPosition derives d) s

/-- Once the offsets up to a step are available, either its type and
bound settle the part or the listed observation settles it. -/
theorem part_at_walk (laws : StateLaws σ) {st check : State σ} {v v₀ : SValuation} {a a₀ : ArrivalAt σ}
    {d : FormalReads} {root ver : String} {ty el u : σ.Ty} {V W X x y : Owned} {q : Path}
    {first front : SPath} {s : SStep} {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v) (formal : st.formal? root = some d)
    (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (start : WalkStart st v a d ty V first el W X)
    (walkX : walkPath σ (offsetAt st v) X el front = some (q, u))
    (walkW : walkPath σ (offsetAt st v) W el front = some (q, u))
    (atX : X.at? q = some x) (atW : W.at? q = some y)
    (typedW : σ.typed y u = true) (typedX : σ.typed x u = true)
    (checked : CheckedAt derives st v a root d ty (first ++ front) s check v₀ a₀) :
    PartAlike σ (offsetAt st v) u y x s := by
  obtain ⟨_, rooted, type₀⟩ := checked.version
  have leads : pathTy σ ty (first ++ front) = some u := by
    have rest := Writes.walk_type walkX
    cases start with
    | plain _ _ _ => exact rest
    | run _ _ _ _ _ elTy _ _ => simp only [List.singleton_append, pathTy, elTy, Option.bind_some, rest]
  have whole : first ++ front ≠ [] ∨ check.projectionOf root = none := by
    cases start with
    | plain mode _ _ => right; rw [projection_of_formal checked.formal, mode]; rfl
    | run => left; simp
  refine checked_part laws checked.formal rooted type₀ leads whole checked.listed typedW typedX ?_ ?_
  · intro i is_ t element plain single z offset
    obtain ⟨_, _, operand⟩ := checked.operand i is_ z offset
    exact slot_at_walk laws sound well covers formal at_ typed value capture start walkX atX atW
      checked.formal checked.nodes checked.well checked.covers checked.folds whole checked.subs operand
      rooted type₀ element plain single typedW typedX (checked.bound i is_)
  · intro n mem names
    exact part_from_region laws covers formal at_ typed value capture start walkX walkW atX atW mem names
      (fun step inside => checked.positions step (List.mem_append_left _ inside))
      (checked.positions s (List.mem_append_right _ List.mem_cons_self))

/-- The portion of the path up to and including this step has values
for its offsets. Later offsets need not have been evaluated. -/
def Indexed (st : State σ) (v : SValuation) (path : SPath) : Prop :=
  ∀ i ∈ path.subscripts, ∃ z, offsetAt st v i = some z

/-- Only steps of the selected prefix require a check. In particular
the later steps of this same act can still have unevaluated offsets. -/
theorem path_checked (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} {later : List (Act σ)}
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v)
    (held : ReferentsHeld σ st v a later) (projected : ProjectedElementsHeld σ st v a later)
    (live : ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true)
    {act : Act σ} (mem : act ∈ later) {root : String} {path tail : SPath} {d : FormalReads}
    (place : act.place? = some ⟨.root root, path ++ tail⟩) (steps : path ≠ []) (formal : st.formal? root = some d)
    (captureAt : ∀ ver ty, st.rootVer root = some ver → st.tyOf ver = some ty →
      formalValid st a root = true → a.capture d = contentIn (evalAll σ v st) d.capture ∧
        ∀ h, a.capture d = some h → ReferentThere σ a.store ty h)
    (checkAt : ∀ front s back, path = front ++ s :: back → Indexed st v (front ++ [s]) →
      ∀ ver ty, st.rootVer root = some ver → st.tyOf ver = some ty →
      ∃ check u b, CheckedAt derives st v a root d ty front s check u b) :
    placeUnder σ st v root path = (formalPlace σ st v a root path).filter a.store.placeExists := by
  have nonempty : path ++ tail ≠ [] := by simp [steps]
  obtain ⟨valid, ver, ty, V, at_, typed, value, based⟩ :=
    held act mem root _ place nonempty (by rw [formal]; rfl)
  obtain ⟨capture, there⟩ := captureAt ver ty at_ typed valid
  apply path_of_walks laws well covers projected live mem place steps formal valid at_ typed value based capture there
  intro first rest el W X splitPath _ start fitsW fitsX
  rw [walk_canonical, walk_canonical]
  apply walk_alike laws fitsW fitsX
  intro front s back splitRest q u y x walkW walkX atW atX typedW typedX
  by_cases indexed : Indexed st v (first ++ front ++ [s])
  · obtain ⟨_, _, _, checked⟩ := checkAt (first ++ front) s back
      (by rw [splitPath, splitRest, List.append_assoc]) indexed ver ty at_ typed
    exact part_at_walk laws sound well covers formal at_ typed value capture start walkX walkW atX atW
      typedW typedX checked
  · have earlier : Indexed st v (first ++ front) := by
      have offsets := walk_indexed _ X el _ walkX
      cases start with
      | plain _ _ _ => exact offsets
      | @run _ _ _ name _ _ _ _ _ _ _ offset _ _ _ _ _ =>
        intro i inside
        change i ∈ name :: front.subscripts at inside
        rcases List.mem_cons.1 inside with rfl | member
        · exact ⟨_, offset⟩
        · exact offsets i member
    have missing : ∀ i, s = .index i → offsetAt st v i = none := by
      rintro i rfl
      cases h : offsetAt st v i with
      | none => rfl
      | some z =>
        exfalso
        apply indexed
        intro j inside
        unfold SPath.subscripts at inside
        rw [List.filterMap_append, List.mem_append] at inside
        rcases inside with prev | last
        · exact earlier j prev
        · have eq : j = i := by simpa using last
          exact ⟨z, eq.symm ▸ h⟩
    cases s with
    | index i => exact PartAlike.index fun z h => nomatch (missing i rfl).symm.trans h
    | field f | payload _ f =>
      exfalso
      apply indexed
      intro j inside
      apply earlier
      simpa [SPath.subscripts, List.filterMap_append] using inside

/-- Common path argument for both starts. Only ask for the checking
state of a step if its offsets have values at the current cut. -/
theorem paths (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} {later : List (Act σ)}
    (well : st.WellFormed = true) (covers : CoversUnder σ st a v)
    (held : ReferentsHeld σ st v a later) (projected : ProjectedElementsHeld σ st v a later)
    (live : ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true)
    (captures : ∀ act ∈ later, ∀ root path, act.place? = some ⟨.root root, path⟩ → path ≠ [] →
      ∀ d ver ty, st.formal? root = some d → st.rootVer root = some ver → st.tyOf ver = some ty →
      formalValid st a root = true → a.capture d = contentIn (evalAll σ v st) d.capture ∧
        ∀ h, a.capture d = some h → ReferentThere σ a.store ty h)
    (checks : ∀ act ∈ later, ∀ root front s back, act.place? = some ⟨.root root, front ++ s :: back⟩ →
      Indexed st v (front ++ [s]) → ∀ d ver ty, st.formal? root = some d → st.rootVer root = some ver →
      st.tyOf ver = some ty → ∃ check u b, CheckedAt derives st v a root d ty front s check u b) :
    ledAlike σ st v a later = true := by
  apply of_prefixes
  intro act mem root path tail place steps d formal
  apply path_checked laws sound well covers held projected live mem place steps formal
  · intro ver ty
    exact captures act mem root _ place (by simp [steps]) d ver ty formal
  intro front s back split indexed ver ty at_ typed
  exact checks act mem root front s (back ++ tail) (by
    simp only [place, split, List.append_assoc, List.cons_append]) indexed d ver ty formal at_ typed

end Kernel.LedAlike
