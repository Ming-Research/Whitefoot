module

public import Whitefoot.DescribeProof.Forms.StartScope
public import Whitefoot.DescribeProof.KnownReferents.Scopes
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The bindings a point's state can keep (part L8, #2350)

A state has a binding's root only while the binding is in scope: an edge
releases every binding in scope at its source that is not in scope where it
goes. `Kept` says which roots a point can have so, and `keeps_to` that an edge
from there with the releases `leavingRootsBy` gives arrives with roots its
target keeps. The proof compares only the two scopes and needs no path
between their positions.

A statement at its first row has not bound its own names. One whose value a
block delivers binds its name only after the block, and the delivering
statement has the receiver once its own row has run. The phases that finish a
return from a `let` go to no other statement, so nothing is claimed there.
-/

@[expose] public section


namespace Kernel.DescribeProof.ScopeRoots

open FormsProof RootTypes

variable {f : SourceFn} {pos d : SPos} {phase ph : Nat} {r : String} {t : Tree} {est : List String}

/-- A name the statement at a position binds after itself. -/
def Own (f : SourceFn) (pos : SPos) (r : String) : Prop :=
  ∃ t, stmtAt f.body pos = some t ∧ r ∈ (bindsAfter t.stmt).map (binderName · pos)

/-- The statement takes its value from a block of its own. -/
def Valued (f : SourceFn) (pos : SPos) : Prop :=
  ∃ t, stmtAt f.body pos = some t ∧ (valueForm? t.stmt).isSome = true

/-- The binding a delivery at the position gives its value to. -/
def Receives (f : SourceFn) (pos : SPos) (r : String) : Prop :=
  ∃ t q x, stmtAt f.body pos = some t ∧ t.stmt.prod = "give_stmt" ∧ enclosingInit f.body pos = some (q, x) ∧
    r = binderName x q

/-- A binding in scope at a point that its statement may have bound by then. -/
def Here (f : SourceFn) (pos : SPos) (phase : Nat) (r : String) : Prop :=
  r ∈ pointScopeBy posInfo f pos phase ∧ (Valued f pos → ¬Own f pos r)

/-- The bindings whose roots a state at a point can have. -/
def Kept (f : SourceFn) (pos : SPos) (phase : Nat) (r : String) : Prop :=
  if phase = 0 ∨ phase = afterPartMove then r ∈ leavingScope f pos 0
  else (Finishing phase ∧ Formed.prodAt f.body pos = some "let_stmt") ∨ (phase < 20 ∧ Receives f pos r) ∨
    Here f pos phase r

/-- What `leavingRootsBy` can release of a point's scope; `twelve` says that the
edge goes to the statement's own completion. -/
def outgoing (f : SourceFn) (pos : SPos) (phase : Nat) (twelve : Bool) : List String :=
  let here := pointScopeBy posInfo f pos phase
  match posInfo f pos with
  | some i =>
    if leavePhase 0 ≤ phase then here
    else if twelve || (valueForm? i.stmt).isSome then here.drop (bindsAfter i.stmt).length
    else if i.stmt.prod == "give_stmt" then
      match enclosingInit f.body pos with
      | some (init, name) =>
        let outer := rootsBefore f init
        let inner := here.takeWhile fun root => !outer.contains root
        inner ++ (binderName name init :: here.drop inner.length)
      | none => here
    else here
  | none => here

/-- A candidate either leaves on the edge or is in scope where it goes. -/
theorem leaves (has : r ∈ (if (d == pos && (phase == 0 && ph == 1 || phase == 12)) = true then est
      else est ++ outgoing f pos phase (d == pos && ph == 12))) :
    r ∈ leavingRootsBy posInfo f pos phase d ph est ∨ r ∈ leavingScope f d ph := by
  by_cases there : r ∈ leavingScope f d ph
  · exact .inr there
  refine .inl ?_
  unfold leavingRootsBy
  refine List.mem_filter.mpr ⟨has, ?_⟩
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun h => there (List.contains_iff_mem.mp h)

/-! ## The scopes at a statement -/

theorem point_info (stands : stmtAt f.body pos = some t) : ∃ i, posInfo f pos = some i ∧ i.stmt = t.stmt ∧
    i.here = scopeOfPoint f pos 0 ∧ i.header = scopeOfPoint f pos 2 ∧
    i.site = match spawnBinding? t.stmt with
      | some (x, _) => siteScope f pos x
      | none => [] := by
  unfold posInfo
  rw [stands]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem value_let (value : (valueForm? t).isSome = true) : t.prod = "let_stmt" := by
  unfold valueForm? at value
  split at value
  · rename_i kind
    exact beq_iff_eq.mp kind
  · cases value

/-- A binding that starts a call has the call as its value, not a block. -/
theorem spawn_plain {x : String} {ck : List Tree} (spawn : spawnBinding? t = some (x, ck)) :
    valueForm? t.stmt = none := by
  obtain ⟨a, y, b, c, shape, _⟩ := SourceStarts.binding_shape spawn
  simp [shape, SourceStarts.letCall, valueForm?, Tree.prod, Tree.kids]

theorem let_scope (stands : stmtAt f.body pos = some t) (kind : t.stmt.prod = "let_stmt") (k : Nat) :
    scopeOfPoint f pos k = (bindsAfter t).reverse.map (binderName · pos) ++ rootsBefore f pos := by
  unfold scopeOfPoint
  rw [stands]
  simp [kind]

theorem before_point {k : Nat} (h : r ∈ rootsBefore f pos) : r ∈ scopeOfPoint f pos k :=
  List.mem_append_right _ h

theorem no_after (kind : t.stmt.prod ≠ "let_stmt") : bindsAfter t = [] := by
  unfold bindsAfter
  simp [kind]

section Source

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem same_after (stands : stmtAt f.body pos = some t) : t.stmt.stmt = t.stmt ∧ bindsAfter t.stmt = bindsAfter t := by
  have same := stmt_same (stmt_bare_at reads hf stands)
  refine ⟨same, ?_⟩
  unfold bindsAfter
  rw [same]

theorem own_iff (stands : stmtAt f.body pos = some t) :
    Own f pos r ↔ r ∈ (bindsAfter t).reverse.map (binderName · pos) := by
  have same := (same_after reads hf stands).2
  constructor
  · rintro ⟨t', at_, mem⟩
    cases stands.symm.trans at_
    rw [same] at mem
    simpa using mem
  · intro mem
    exact ⟨t, stands, by rw [same]; simpa using mem⟩

/-- Before a statement's first row its own names are not yet bound. -/
theorem first_before (stands : stmtAt f.body pos = some t) (h : r ∈ leavingScope f pos 0) :
    r ∈ rootsBefore f pos ∧ ¬Own f pos r := by
  obtain ⟨i, info, stmt, here, _⟩ := point_info stands
  unfold leavingScope at h
  rw [ite_eq_left (by decide), info] at h
  obtain ⟨mem, out⟩ := List.mem_filter.mp h
  rw [stmt, Bool.not_eq_true'] at out
  have off : ¬Own f pos r := by
    rintro ⟨t', at_, own⟩
    cases stands.symm.trans at_
    exact Bool.noConfusion (out.symm.trans (List.contains_iff_mem.mpr own))
  refine ⟨?_, off⟩
  rw [here] at mem
  unfold scopeOfPoint at mem
  rw [stands] at mem
  have small : decide ((0 : Nat) ≥ 2) = false := by decide
  simp only [small, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at mem
  rcases List.mem_append.mp mem with own | before
  · exact absurd ((own_iff reads hf stands).mpr own) off
  · exact before

theorem first_here (stands : stmtAt f.body pos = some t) (first : phase = 0 ∨ phase = afterPartMove)
    (h : r ∈ leavingScope f pos 0) : Here f pos phase r := by
  obtain ⟨before, off⟩ := first_before reads hf stands h
  obtain ⟨i, info, _, here, header, _⟩ := point_info stands
  refine ⟨?_, fun _ => off⟩
  rcases first with rfl | rfl
  · have scope : pointScopeBy posInfo f pos 0 = i.here := by simp [pointScopeBy, info, leavePhase]
    rw [scope, here]
    exact before_point before
  · have scope : pointScopeBy posInfo f pos afterPartMove = i.header := by
      simp [pointScopeBy, info, leavePhase, afterPartMove]
    rw [scope, header]
    exact before_point before

/-- What is in scope at a point, its own late name aside, can be released there. -/
theorem here_out {twelve : Bool} (stands : stmtAt f.body pos = some t) (h : Here f pos phase r)
    (ends : t.stmt.prod = "let_stmt" → ¬Finishing phase ∧ twelve = false) : r ∈ outgoing f pos phase twelve := by
  obtain ⟨mem, late⟩ := h
  obtain ⟨i, info, stmt, here, header, site⟩ := point_info stands
  obtain ⟨bare, same⟩ := same_after reads hf stands
  unfold outgoing
  rw [info]
  dsimp only
  rw [stmt]
  split
  · exact mem
  rename_i small
  split
  · rename_i cut
    rw [same]
    by_cases kind : t.stmt.prod = "let_stmt"
    · obtain ⟨on, no⟩ := ends kind
      rw [no, Bool.false_or] at cut
      have off := late ⟨t, stands, cut⟩
      have away : [4, 9, 12, 13, 14].contains phase = false := by
        unfold Finishing at on
        simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not]
        exact on
      have either : pointScopeBy posInfo f pos phase = [] ∨
          ∃ k, pointScopeBy posInfo f pos phase = scopeOfPoint f pos k := by
        unfold pointScopeBy
        rw [ite_eq_right small, away]
        simp only [Bool.false_eq_true, ↓reduceIte, info]
        split
        · left
          rw [site]
          cases spawn : spawnBinding? t.stmt with
          | none => rfl
          | some x =>
            have plain := spawn_plain (t := t.stmt) (x := x.1) (ck := x.2) spawn
            rw [bare] at plain
            rw [plain] at cut
            cases cut
        split
        · exact .inr ⟨2, header⟩
        · exact .inr ⟨0, here⟩
      rcases either with none_ | ⟨k, scope⟩
      · rw [none_] at mem
        cases mem
      rw [scope, let_scope stands kind k] at mem ⊢
      rw [List.drop_left' (by simp)]
      rcases List.mem_append.mp mem with own | before
      · exact absurd ((own_iff reads hf stands).mpr own) off
      · exact before
    · rw [no_after kind]
      exact mem
  split
  · split
    · rename_i init name _
      have cut : ∀ p : String → Bool, r ∈ (pointScopeBy posInfo f pos phase).takeWhile p ++
          (binderName name init :: (pointScopeBy posInfo f pos phase).drop
            ((pointScopeBy posInfo f pos phase).takeWhile p).length) := by
        intro p
        have front := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (l := pointScopeBy posInfo f pos phase) p)
        have mem := mem
        rw [← List.take_append_drop ((pointScopeBy posInfo f pos phase).takeWhile p).length
          (pointScopeBy posInfo f pos phase), ← front] at mem
        rcases List.mem_append.mp mem with inner | rest
        · exact List.mem_append_left _ inner
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ rest)
      exact cut _
    · exact mem
  · exact mem

omit reads hf in
theorem receiver_out (small : phase < 20) (h : Receives f pos r) : r ∈ outgoing f pos phase false := by
  obtain ⟨t, q, x, stands, kind, init, rfl⟩ := h
  obtain ⟨i, info, stmt, _⟩ := point_info stands
  have value : valueForm? t.stmt = none := by simp [valueForm?, kind]
  have low : ¬leavePhase 0 ≤ phase := by
    unfold leavePhase
    omega
  unfold outgoing
  rw [info]
  dsimp only
  rw [stmt, ite_eq_right low, value, kind, init]
  exact List.mem_append_right _ List.mem_cons_self

omit reads hf in
/-- A root in scope where an edge arrives is one that point keeps, unless it is
the late name of a statement with a block for its value. -/
theorem there_kept (h : r ∈ leavingScope f d ph) (part : ph ≠ afterPartMove)
    (late : ph ≠ 0 → Valued f d → ¬Own f d r) : Kept f d ph r := by
  unfold Kept
  by_cases first : ph = 0
  · subst first
    exact h
  rw [ite_eq_right (fun either => either.elim first part)]
  refine .inr (.inr ⟨?_, late first⟩)
  unfold leavingScope at h
  rwa [ite_eq_right (by simpa using first)] at h

/-- What an edge may give its target: a root its source keeps, one it
establishes, or one in scope at its source. -/
theorem keeps_to (stands : stmtAt f.body pos = some t)
    (has : Kept f pos phase r ∨ r ∈ est ∨ (phase < 20 ∧ Receives f pos r) ∨ Here f pos phase r)
    (part : ph ≠ afterPartMove) (value : Valued f d → ph = 0 ∨ d = pos)
    (ends : t.stmt.prod = "let_stmt" → Finishing phase → d = pos ∧ Finishing ph)
    (completes : phase = 12 → d = pos ∧ (ph = 12 ∨ ph = 13)) (apart : ∀ x ∈ est, ¬Own f pos x) :
    r ∈ leavingRootsBy posInfo f pos phase d ph est ∨ Kept f d ph r := by
  have prod : Formed.prodAt f.body pos = some t.stmt.prod := by simp [Formed.prodAt, stands]
  have finishing : ∀ {k : Nat}, Finishing k → k ≠ 0 ∧ k ≠ afterPartMove := by
    intro k h
    unfold Finishing at h
    unfold afterPartMove
    omega
  have done : d = pos → Finishing ph → t.stmt.prod = "let_stmt" → Kept f d ph r := by
    rintro rfl fin kind
    obtain ⟨n0, n1⟩ := finishing fin
    unfold Kept
    rw [ite_eq_right (fun either => either.elim n0 n1)]
    exact .inl ⟨fin, by rw [prod, kind]⟩
  by_cases over : t.stmt.prod = "let_stmt" ∧ Finishing phase
  · obtain ⟨same, fin⟩ := ends over.1 over.2
    exact .inr (done same fin over.1)
  by_cases last : (d = pos ∧ ph = 12) ∧ t.stmt.prod = "let_stmt"
  · exact .inr (done last.1.1 (by rw [last.1.2]; exact .inr (.inr (.inl rfl))) last.2)
  -- The source's own claim is one of the other three.
  have has : r ∈ est ∨ (phase < 20 ∧ Receives f pos r) ∨ Here f pos phase r := by
    rcases has with kept | has
    · unfold Kept at kept
      split at kept
      · rename_i first
        exact .inr (.inr (first_here reads hf stands first kept))
      · rcases kept with ⟨fin, kind⟩ | kept
        · exact absurd ⟨Option.some.inj (prod.symm.trans kind), fin⟩ over
        · exact .inr kept
    · exact has
  have late : ph ≠ 0 → Valued f d → ¬Own f d r := by
    intro nz valued
    have same := (value valued).resolve_left nz
    subst same
    rcases has with own | ⟨_, t', _, _, at_, kind, _⟩ | here
    · exact apart r own
    · obtain ⟨t'', at', is⟩ := valued
      cases at_.symm.trans at'
      rw [value_let is] at kind
      exact absurd kind (by decide)
    · exact here.2 valued
  have out : ∀ {twelve : Bool}, twelve = (d == pos && ph == 12) → Here f pos phase r →
      r ∈ outgoing f pos phase twelve :=
    fun eq here => here_out reads hf stands here fun kind => ⟨fun fin => over ⟨kind, fin⟩, by
      rw [eq, Bool.eq_false_iff]
      intro is
      simp only [Bool.and_eq_true, beq_iff_eq] at is
      exact last ⟨is, kind⟩⟩
  by_cases quiet : (d == pos && (phase == 0 && ph == 1 || phase == 12)) = true
  · rcases has with own | receives | here
    · exact (leaves (by rw [ite_eq_left quiet]; exact own)).imp_right fun h => there_kept h part late
    all_goals
      right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at quiet
      obtain ⟨same, between⟩ := quiet
      subst same
      have two : (phase = 0 ∧ ph = 1) ∨ (phase = 12 ∧ (ph = 12 ∨ ph = 13)) :=
        between.imp_right fun twelve => ⟨twelve, (completes twelve).2⟩
      have away : ¬(ph = 0 ∨ ph = afterPartMove) := by
        unfold afterPartMove
        omega
      unfold Kept
      rw [ite_eq_right away]
    · exact .inr (.inl ⟨by omega, receives.2⟩)
    · refine .inr (.inr ⟨?_, here.2⟩)
      obtain ⟨i, info, _⟩ := point_info stands
      have mem := here.1
      rcases two with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · simpa [pointScopeBy, info, leavePhase] using mem
      · exact mem
      · simpa [pointScopeBy, info, leavePhase] using mem
  · by_cases own : (d = pos ∧ ph = 12) ∧ Receives f pos r
    · right
      unfold Kept
      rw [own.1.2, own.1.1, ite_eq_right (by decide)]
      exact .inr (.inl ⟨by decide, own.2⟩)
    refine (leaves (est := est) ?_).imp_right fun h => there_kept h part late
    rw [ite_eq_right quiet]
    rcases has with own' | ⟨small, receives⟩ | here
    · exact List.mem_append_left _ own'
    · refine List.mem_append_right _ ?_
      have no : (d == pos && ph == 12) = false := by
        rw [Bool.eq_false_iff]
        intro is
        simp only [Bool.and_eq_true, beq_iff_eq] at is
        exact own ⟨is, receives⟩
      rw [no]
      exact receiver_out small receives
    · exact List.mem_append_right _ (out rfl here)

end Source

#print axioms keeps_to

end Kernel.DescribeProof.ScopeRoots
