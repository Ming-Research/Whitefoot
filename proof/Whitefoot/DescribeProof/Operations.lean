module

public import Whitefoot.SafetyProof.MemberIntervals
public import Whitefoot.DescribeProof.MeasureBound
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.DescribeStatements.Operations

/-!
# Acceptance excludes every undefined operation, subscript and run

`acceptedOperationsDefined` proves `AcceptedOperationsDefined`. The state after
the acts before a site covers the arrival there (`transfer_covers`), and that
is the state the judgment of the site asks in: the state before the act, and
for a subscript of a run the state after the last act that gives its base or
its offset. Acceptance refused nothing there, so what it asked holds of the
operands' values (`JudgedViews.lean`), and an undefined site contradicts it.

The proof takes no reading of a guard or an invariant to hold beside what
`StepStaysCovered` gives, so it uses `ProvesHolds` at no step.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

variable {σ : StateSetting}

/-! ## The judgment of one site -/

theorem walkActs_mem {act : Act σ} {post : List (Act σ)} : ∀ (pre : List (Act σ)) (st : State σ),
    (st.applyAll pre, act) ∈ st.walkActs (pre ++ act :: post)
  | [], _ => List.mem_cons_self
  | b :: pre, st => List.mem_cons_of_mem _ (walkActs_mem pre (st.perform b))

theorem refusedAt_nil {p : SPt} {faults : List SiteFault} (h : refusedAt p faults = []) : faults = [] :=
  List.map_eq_nil_iff.1 h

/-- A judgment of single acts that refuses nothing refuses nothing at an act of
a transfer, in the state before it. -/
theorem act_judged {c : SrcCode σ} {derives : State σ → Obligation → Bool} {owes : Act σ → Bool}
    {judge : State σ → Act σ → List SiteFault} (h : actRejections c derives owes judge = []) {p : SPt}
    {st : State σ} {pre post : List (Act σ)} {act : Act σ}
    (transfer : (p, some st, pre ++ act :: post) ∈ c.transfers derives) (ow : owes act = true) :
    judge (st.applyAll pre) act = [] := by
  unfold actRejections at h
  have h1 := List.flatMap_eq_nil_iff.1 h _ transfer
  dsimp only at h1
  have h2 := List.flatMap_eq_nil_iff.1 h1 _ (walkActs_mem pre st)
  dsimp only at h2
  rw [ow] at h2
  exact refusedAt_nil h2

/-- Where the first of two lists ends in an act that gives one of the names and
no act of the second does, the acts up to the last that does are the first. -/
theorem evaluating_append {names : List String} {init rest : List (Act σ)} {last : Act σ}
    (hl : names.any last.gives = true) (hr : ∀ b ∈ rest, ∀ n ∈ names, b.gives n = false) :
    evaluating names (init ++ [last] ++ rest) = init ++ [last] := by
  have none' : ∀ b ∈ rest.reverse, (!names.any b.gives) = true := by
    intro b hb
    have h1 : names.any b.gives = false := by
      rw [List.any_eq_false]
      intro n hn
      rw [hr b (List.mem_reverse.1 hb) n hn]
      exact Bool.false_ne_true
    rw [h1]
    rfl
  unfold evaluating
  rw [List.reverse_append, List.dropWhile_append_of_pos none', List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.dropWhile_cons, hl]
  simp

/-- The judgment at a single path yields each bound at its own prefix. -/
theorem index_judged {advance : State σ → List (Act σ) → State σ} {derives : State σ → Obligation → Bool} {st : State σ} {pre : List (Act σ)}
    {base : PathBase} {i : String} {front tl : SPath}
    (h3 : judgeSubscriptsWith derives advance st pre ⟨base, front ++ .index i :: tl⟩ = []) :
    ∃ r, (advance st (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  unfold judgeSubscriptsWith at h3
  have atStep : (SStep.index i, front.length) ∈ (front ++ .index i :: tl).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have h4 := List.flatMap_eq_nil_iff.1 h3 _ atStep
  dsimp only at h4
  rw [List.take_left] at h4
  cases hr : (advance st (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
      ⟨base, front⟩ with
  | none => rw [hr] at h4; cases h4
  | some r =>
    rw [hr] at h4
    exact ⟨r, rfl, h4⟩

/-- Each payload step of a place is judged in the enum before it. -/
theorem payload_judged {advance : State σ → List (Act σ) → State σ} {derives : State σ → Obligation → Bool}
    {st : State σ} {pre : List (Act σ)} {base : PathBase} {variant f : String} {front tail : SPath}
    (judged : judgePayloadsWith derives advance st pre ⟨base, front ++ .payload variant f :: tail⟩ = []) :
    ∃ view enum ty, (advance st ((⟨base, front ++ .payload variant f :: tail⟩ : ActPath).settled front.length pre)).bindPlace
        ⟨base, front⟩ = some (view, enum, ty) ∧ askRel derives view (.isV enum false variant) = [] := by
  unfold judgePayloadsWith at judged
  have atStep : (SStep.payload variant f, front.length) ∈ (front ++ .payload variant f :: tail).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have step := List.flatMap_eq_nil_iff.1 judged _ atStep
  dsimp only at step
  rw [List.take_left] at step
  cases bound : (advance st ((⟨base, front ++ .payload variant f :: tail⟩ : ActPath).settled front.length pre)).bindPlace
      ⟨base, front⟩ with
  | none => rw [bound] at step; cases step
  | some r =>
    obtain ⟨view, enum, ty⟩ := r
    rw [bound] at step
    exact ⟨view, enum, ty, rfl, step⟩

/-- Each subscript of an act's place is judged at its own offset, including
one below other subscripts. -/
theorem subscript_at {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (h : subscriptRejections c derives = []) {p : SPt} {st : State σ} {pre post : List (Act σ)}
    {act : Act σ} (transfer : (p, some st, pre ++ act :: post) ∈ c.transfers derives)
    {base : PathBase} {i : String} {front tl : SPath} (place : act.place? = some ⟨base, front ++ .index i :: tl⟩) :
    ∃ r, (st.applyAll (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  unfold subscriptRejections at h
  have h1 := List.flatMap_eq_nil_iff.1 h _ transfer
  dsimp only at h1
  have at_ : (act, pre.length) ∈ (pre ++ act :: post).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have h2 := refusedAt_nil (List.flatMap_eq_nil_iff.1 h1 _ at_)
  dsimp only at h2
  rw [place, List.take_left] at h2
  have h3 : judgeSubscripts derives st pre ⟨base, front ++ .index i :: tl⟩ = [] := by
    simpa only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h2
  exact index_judged (advance := State.applyAll) (front := front) (tl := tl) h3


/-- The bound of a subscript of a run a transfer's act steps through is asked
after the last act that gives its base or its offset. -/
theorem subscript_judged {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (h : subscriptRejections c derives = []) {p : SPt} {st : State σ} {init rest post : List (Act σ)}
    {last act : Act σ} (transfer : (p, some st, init ++ [last] ++ rest ++ act :: post) ∈ c.transfers derives)
    {base : PathBase} {i : String} {tl : SPath} (place : act.place? = some ⟨base, .index i :: tl⟩)
    (hl : ((⟨base, .index i :: tl⟩ : ActPath).namesTo 1).any last.gives = true)
    (hr : ∀ b ∈ rest, ∀ n ∈ (⟨base, .index i :: tl⟩ : ActPath).namesTo 1, b.gives n = false) :
    ∃ r, (st.applyAll (init ++ [last])).lengthAt ⟨base, []⟩ = some r ∧
      askRel derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  obtain ⟨r, len, asked⟩ := subscript_at (base := base) (front := []) (i := i) (tl := tl) h transfer place
  refine ⟨r, ?_, asked⟩
  rw [← evaluating_append hl hr]
  exact len

/-- A run whose endpoints are not refused has its lower endpoint at most its
upper one, and where it is taken of a run, its upper one at most the length of
that run. -/
theorem range_judged (hl : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    (lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v)
    (folds : StoresFold a) {root : String} {path : SPath} {mode : RangeMode} {lo hi : String}
    {parent : Option String} {l h : Int}
    (judged : judgeRange derives st root path (.interval mode lo hi parent) = [])
    (hlo : OperandHolds σ st v lo (.owned (.int 64 false l)))
    (hhi : OperandHolds σ st v hi (.owned (.int 64 false h))) :
    l ≤ h ∧ ∀ ref es, parent = some ref → st.startsInRun (.through ref) = true →
      runElements st (evalAll σ v st) (.through ref) = some es → h ≤ es.length := by
  have j : askRel derives ((st.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
          "the upper endpoint" "the upper endpoint's version" hi).1
        (.cmp .le (st.bindOperand "the lower endpoint" "the lower endpoint's version" lo).2
          ((st.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
            "the upper endpoint" "the upper endpoint's version" hi).2) ++
      (match st.lengthAt (match (generalizing := false) parent with
          | some ref => ⟨.through ref, []⟩
          | none => ⟨.root root, path⟩) with
        | some (view, len) =>
          let (view, upper) := view.bindOperand "the upper endpoint" "the upper endpoint's version" hi
          askRel derives view (rLe upper len)
        | none => [.unread "the length a run is formed in"]) = [] := judged
  obtain ⟨j1, j2⟩ := List.append_eq_nil_iff.1 j
  refine ⟨?_, ?_⟩
  · have e := asked_two hl sound hw hc folds hlo hhi (madeName_of (by decide)) (madeName_of (by decide))
      (madeName_of (by decide)) (madeName_of (by decide)) j1
    simpa [Cmp.eval] using e
  · intro ref es hp hs hes
    subst hp
    dsimp only at j2
    cases hr : st.lengthAt ⟨.through ref, []⟩ with
    | none => rw [hr] at j2; cases j2
    | some r =>
      rw [hr] at j2
      obtain ⟨ref', hcap, e⟩ := lengthAt_run hs hr
      cases hcap
      obtain ⟨b, ks, hcont⟩ := runElements_captured hw rfl hes
      by_cases hle : (es.length : Int) ≤ h
      · have e := asked_length (op := .le) hl sound lengths hw hc folds hcont hhi hle (madeName_of (by decide))
          (madeName_of (by decide)) e j2
        simpa [Cmp.eval] using e
      · omega

/-- The two strict comparisons asked by judgeRange rule out the
corresponding past-the-end selector at the formation cut. -/
theorem descriptor_judged (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) (folds : StoresFold a)
    {root i : String} {path : SPath} {z : Nat} {capture : Capture}
    (view : DescriptorView σ st v root path i z capture)
    (kind : capture = .segment i ∨ capture = .page i)
    (judged : judgeRange derives st root path capture = []) : False := by
  obtain ⟨S,w,name,u,ty,n,well,cov,content,type,typed,notInt,offset,past,read⟩ := view a covers
  dsimp only at read
  rcases kind with rfl | rfl
  · obtain ⟨measure,len,base,term⟩ := read
    rw [judgeRange, base] at judged
    have less := FormsProof.asked_measure_bound laws sound well cov folds (op := .lt)
      content type typed notInt offset measure (root := "the segment") (ver := "the segment's version")
      (madeName_of (by decide)) (madeName_of (by decide)) (term.imp_left fun h => ⟨rfl,h⟩) judged
    exact (Int.not_lt.mpr past) (by simpa [Cmp.eval] using less)
  · obtain ⟨measure,base⟩ := read
    rw [judgeRange, base] at judged
    dsimp only at judged
    split at judged
    · have less := FormsProof.asked_measure_bound laws sound well cov folds (op := .lt)
        content type typed notInt offset measure (root := "the page") (ver := "the page's version")
        (madeName_of (by decide)) (madeName_of (by decide)) (.inr rfl) judged
      exact (Int.not_lt.mpr past) (by simpa [Cmp.eval] using less)
    · cases judged

/-- What excludes an undefined act at a cut, for any state there. The state
is not computed here, so code whose transfers add facts of their own can be
judged too. Only the subscript case inspects acts beyond the cut, to
determine which earlier act supplied the base or the offset. -/
theorem cutExcluded {s : State σ} {pre rest : List (Act σ)} {act : Act σ} {v : SValuation}
    (row : rest = [] → ∀ name r args ty (ws : List Owned), act = .row name r args ty → args.length = ws.length →
      (∀ x w, (x,w) ∈ args.zip ws → OperandHolds σ s v x (.owned w)) →
      σ.apply r ws = none → ∃ o ts, OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o) ∧
        (rowKeyParts r).2.mapM numTyNamed? = some ts ∧ o.domainAt ts ws ≠ some false)
    (descriptor : rest = [] → ¬ PastDescriptor σ s v act)
    (range : rest = [] → ∀ lo hi parent (l h : Int), act.interval? = some (lo, hi, parent) →
      OperandHolds σ s v lo (.owned (.int 64 false l)) → OperandHolds σ s v hi (.owned (.int 64 false h)) →
      l ≤ h ∧ ∀ ref es, parent = some ref → s.startsInRun (.through ref) = true →
        runElements s (evalAll σ v s) (.through ref) = some es → h ≤ es.length)
    (index : ∀ base i tl (es : List Place) (z : Int), act.place? = some ⟨base, .index i :: tl⟩ →
      evaluating ((⟨base, .index i :: tl⟩ : ActPath).namesTo 1) (pre ++ rest) = pre →
      s.startsInRun base = true → runElements s (evalAll σ v s) base = some es →
      OperandHolds σ s v i (.owned (.int 64 false z)) → z < es.length) :
    ¬ UndefinedBefore σ s v pre rest act := by
  rintro (⟨done, site⟩ | ⟨names, past, ⟨init, last, rfl, gives⟩, apart⟩)
  · rcases site with ⟨name, r, args, ty, ws, eq, len, holds, failed, domain⟩ | past |
      ⟨lo, hi, parent, l, h, ends, hlo, hhi, bad⟩
    · obtain ⟨o, ts, spelling, types, valid⟩ := row done name r args ty ws eq len holds failed
      exact valid (domain o ts spelling types)
    · exact descriptor done past
    · obtain ⟨h1, h2⟩ := range done lo hi parent l h ends hlo hhi
      rcases bad with bad | ⟨ref, es, hp, hs, hes, bad⟩
      · omega
      · have := h2 ref es hp hs hes
        omega
  · obtain ⟨⟨base, path⟩, i, tl, es, z, place, hpath, rfl, starts, elements, offset, past⟩ := past
    cases hpath
    have := index base i tl es z place (evaluating_append gives apart) starts elements offset
    omega

/-- A single transfer cut suffices. The valuation and the coverage are
local to the code being judged. A member can use its own code here.
Only the subscript case inspects actions beyond the cut, to determine
which earlier action supplied the offset. -/
theorem cutDefined (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives)
    (lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    {st : State σ} {pre rest : List (Act σ)} {act : Act σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : (st.applyAll pre).WellFormed = true) (hc : CoversUnder σ (st.applyAll pre) a v)
    (folds : StoresFold a)
    (row : rest = [] → ∀ name r args ty (ws : List Owned), act = .row name r args ty → args.length = ws.length →
      (∀ x w, (x,w) ∈ args.zip ws → OperandHolds σ (st.applyAll pre) v x (.owned w)) →
      σ.apply r ws = none → ∃ o ts, OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o) ∧
        (rowKeyParts r).2.mapM numTyNamed? = some ts ∧ o.domainAt ts ws ≠ some false)
    (descriptor : rest = [] → ∀ x y root path ty selector last,
      act = .formRange x y root path ty selector last →
      judgeRange derives (st.applyAll pre) root path selector = [])
    (range : rest = [] → ∀ lo hi parent, act.interval? = some (lo, hi, parent) →
      ∃ mode root path, judgeRange derives (st.applyAll pre) root path (.interval mode lo hi parent) = [])
    (index : ∀ base i tl, act.place? = some ⟨base, .index i :: tl⟩ →
      ∃ r, (st.applyAll (evaluating ((⟨base, .index i :: tl⟩ : ActPath).namesTo 1) (pre ++ rest))).lengthAt
        ⟨base, []⟩ = some r ∧
        askRel derives (r.1.bindOperand "the offset" "the offset's version" i).1
          (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = []) :
    ¬ UndefinedBefore σ (st.applyAll pre) v pre rest act := by
  refine cutExcluded row ?_ ?_ ?_
  · intro done past
    cases act <;> try exact past
    obtain ⟨_, _, _, _, _, i, z, _, _, _, _, _, _, view, kind⟩ := past
    exact descriptor_judged laws sound hc folds view (kind.imp And.left And.left)
      (descriptor done _ _ _ _ _ _ _ rfl)
  · intro done lo hi parent l h ends hlo hhi
    obtain ⟨_, _, _, judged⟩ := range done lo hi parent ends
    exact range_judged laws sound lengths hw hc folds judged hlo hhi
  · intro base i tl es z place at_ starts elements offset
    obtain ⟨r, hr, asked⟩ := index base i tl place
    rw [at_] at hr
    obtain ⟨ref, captured, e⟩ := lengthAt_run starts hr
    obtain ⟨b, ks, held⟩ := runElements_captured hw captured elements
    by_cases past : (es.length : Int) ≤ z
    · have h := asked_length (op := .lt) laws sound lengths hw hc folds held offset past (madeName_of (by decide))
        (madeName_of (by decide)) e asked
      simpa [Cmp.eval] using h
    · omega

end DescribeProof

open DescribeProof in
/-- **#2002.** No run of an accepted program reaches a site that is
undefined. -/
theorem acceptedOperationsDefined : AcceptedOperationsDefined := by
  intro covered _ R src accepts reads laws sound
  rintro ⟨p, st, acts, pre, rest, post, act, a, a', prior, out, transfer, state, run, rfl, taken, undefined⟩
  obtain ⟨hw, folds, v, hv, hc⟩ := transfer_covers covered R src accepts reads laws sound
    (post := rest ++ act :: post) (by simpa only [List.append_assoc] using transfer) state run taken
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rows, subscripts⟩, _⟩, ranges⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := judged
  refine cutDefined (st := st) (pre := pre) (rest := rest) (act := act) laws sound reads.lengths
    hw hc folds ?_ ?_ ?_ ?_ (undefined v hv hc)
  · rintro rfl name r args ty ws rfl len holds undefined
    rw [List.append_nil] at transfer
    have j : judgeRowAct (R.stateParams src) (R.derives src) (st.applyAll pre) r args = [] :=
      act_judged rows transfer rfl
    obtain ⟨ownTy, ints, queries, occurrence⟩ := reads.occurrence
    cases reading : (R.stateParams src).rowReading (st.applyAll pre) r args with
    | none =>
      unfold judgeRowAct at j
      rw [reading] at j
      cases j
    | some rd =>
      cases rd with
      | always =>
        have h := reads.always (st.applyAll pre) r args reading ws len.symm fun x w hx =>
          (holds x w hx).2.elim fun t ht => ⟨t, ht.1, typedHeld_owned ht.2⟩
        rw [undefined] at h
        cases h
      | occurrence inv bounds occ =>
        obtain ⟨raw, read, form⟩ := occurrence _ r args inv bounds occ reading
        obtain ⟨h1, h2, _⟩ := readOccurrence_spec read
        refine ⟨raw.op, raw.targs, h1, h2, fun bad => ?_⟩
        rcases form with rfl | rfl
        · exact judged_occurrence laws sound ints queries hw hc folds reading read len holds j bad
        · exact intervalOccurrence_domain laws ints queries hw hc folds read reading len holds sound j bad
  · rintro rfl x y root path ty selector last rfl
    rw [List.append_nil] at transfer
    exact act_judged ranges transfer rfl
  · rintro rfl lo hi parent ends
    rw [List.append_nil] at transfer
    unfold Act.interval? at ends
    split at ends
    · cases ends
      exact ⟨_, _, _, act_judged ranges transfer rfl⟩
    · cases ends
      exact ⟨_, _, _, act_judged ranges transfer rfl⟩
    · cases ends
  · intro base i tl place
    exact subscript_at (front := []) (i := i) (tl := tl) subscripts transfer place

end Kernel
