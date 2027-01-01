module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.ReadRecords.InstanceNamesProof

/-! # A scalar row is never the name of a declared function -/

@[expose] public section

namespace Kernel.ReadProgram.Laws

private theorem spelling {hosts path src r} (h : calleeAt hosts src path = .operation r) :
    ∃ op, OpFamily.ofSpelling? r = some (.op op) := by
  unfold calleeAt at h
  repeat' first | contradiction | split at h
  cases h
  exact ⟨_, by assumption⟩

private theorem notRow (b : Parts) (i : Modules.Inst) (op : Op) :
    OpFamily.ofSpelling? (b.name i) ≠ some (.op op) := by
  intro eq
  have all : (OpFamily.all.all fun f =>
      f.spelling != "main" && f.spelling.toList.head? != some '@') = true := by decide +kernel
  have mem := List.mem_of_find?_eq_some eq
  have spelled : (OpFamily.op op).spelling = b.name i := by
    have same := List.find?_some eq
    exact eq_of_beq same
  have apart := List.all_eq_true.mp all _ mem
  rw [spelled] at apart
  unfold Parts.name at apart
  split at apart
  · unfold ReadRecords.unitName at apart
    split at apart <;> simp [ReadRecords.instanceName_chars] at apart
  · simp [ReadRecords.instanceName_chars] at apart

private theorem formalNotRow (x : FormalAt) (op : Op) : OpFamily.ofSpelling? x.name ≠ some (.op op) := by
  intro eq
  have all : (OpFamily.all.all fun f => f.spelling.toList.head? != some '@') = true := by decide +kernel
  have spelled : (OpFamily.op op).spelling = x.name := by
    have same := List.find?_some eq
    exact eq_of_beq same
  have apart := List.all_eq_true.mp all _ (List.mem_of_find?_eq_some eq)
  rw [spelled, x.name_chars] at apart
  simp at apart

private theorem callableName (g : Given) (src : SourceProgram) {c : Callable}
    (mem : c ∈ (builtOf g src).named) (op : Op) : OpFamily.ofSpelling? c.name ≠ some (.op op) := by
  rcases named_origin mem with ⟨i, _, _, _, _, _, _, h⟩ | ⟨x, formal⟩
  · unfold callableAt at h
    split at h
    · cases h
      exact notRow _ i op
    · cases h
  · rw [formal]
    exact formalNotRow x op

private theorem appName {b : Parts} {cx i pt c n a}
    (h : applicationOf b cx i pt c n = some a) : ∃ j, a.1.id = b.name j := by
  unfold applicationOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨_,_⟩, _, ⟨_,_⟩, _, _, _, _, _, _, _, eq⟩ := h
  cases eq
  exact ⟨_, rfl⟩

private theorem boundName' {b : Built} {x : FnTy} {a}
    (h : boundCallee b x = some (some (.inl a))) : ∃ i, a.1.id = b.parts.name i := by
  unfold boundCallee at h
  split at h
  · cases h
  split at h
  · obtain ⟨⟨a', s⟩, supplied, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    obtain ⟨⟨i, _, name⟩, _⟩ := suppliedAt_origin supplied
    exact ⟨i, name⟩
  · split at h
    · cases h
    · split at h <;> cases h

private theorem unitName {b : Built} {u : Piece} {tree : Option Tree} {c : OuterCall} {a}
    (mem : .inl c ∈ unitCalls b u tree) (call : c.called = .inl a) :
    ∃ i, a.1.id = b.parts.name i := by
  unfold unitCalls at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  obtain ⟨⟨pt,w⟩, _, h⟩ := List.mem_filterMap.mp mem
  dsimp only at h
  split at h <;> try contradiction
  · split at h
    · cases h
      cases call
      apply appName
      assumption
    · cases h
  · split at h <;> try contradiction
    split at h <;> cases h
    cases call
  all_goals first
    | cases h
    | (split at h
       · cases h
       · rename_i k hk
         cases h
         obtain ⟨_, _, bound⟩ := Option.bind_eq_some_iff.1 hk
         exact boundName' (bound.trans (congrArg (fun z => some (some z)) call))
       · cases h)

private theorem retained {A : Type} (skip : A → List A → Bool) (xs : List A) (a : A)
    (mem : a ∈ xs.foldr (fun x ys => if skip x ys then ys else x :: ys) []) : a ∈ xs := by
  induction xs with
  | nil => exact mem
  | cons x xs ih =>
    rw [List.foldr_cons] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right ih)

private theorem outerName (g : Given) (src : SourceProgram) {a}
    (mem : a ∈ (outerOf (builtOf g src)).apps ++ (outerOf (builtOf g src)).bound) :
    ∃ i, a.1.id = (builtOf g src).parts.name i := by
  rcases List.mem_append.mp mem with mem | bound
  case inr =>
    obtain ⟨a, s⟩ := a
    rw [outerOf_bound] at bound
    obtain ⟨⟨i, _, eq⟩, _⟩ := supplied_origin bound
    exact ⟨i, eq⟩
  unfold outerOf at mem
  dsimp only at mem
  have found := retained (fun (x : Prelude.Application × Prelude.Specialization) ys =>
    ys.any (·.1.id == x.1.id)) _ _ mem
  obtain ⟨c, hc, ha⟩ := List.mem_filterMap.mp found
  obtain ⟨r, hr, eq⟩ := List.mem_filterMap.mp hc
  obtain ⟨⟨u,t⟩, _, hr⟩ := List.mem_flatMap.mp hr
  cases r <;> cases eq
  cases h : c.called <;> rw [h] at ha <;> cases ha
  exact unitName hr h

private theorem apartDeclared (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
    (row : String) (op : Op) (hop : OpFamily.ofSpelling? row = some (.op op))
    (names : ∀ {c : Callable}, c ∈ b.named → ∀ op, OpFamily.ofSpelling? c.name ≠ some (.op op))
    (apps : ∀ {a : Prelude.Application × Prelude.Specialization}, a ∈ o.apps ++ o.bound → ∃ i, a.1.id = b.parts.name i)
    (declared : ((stateParams b o p I).declared row).isSome = true) : False := by
  change (match b.callable? row with
    | some c => declaredOf b o I.chapterSetting some c
    | none => (o.app? row).bind fun (a,s) => suppliedOf I.chapterSetting some a s).isSome = true at declared
  split at declared
  · rename_i c found
    have name : c.name = row := by
      have same := List.find?_some found
      exact eq_of_beq same
    rw [← name] at hop
    exact names (List.mem_of_find?_eq_some found) op hop
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp declared
    obtain ⟨a, found, _⟩ := Option.bind_eq_some_iff.mp h
    have name : a.1.id = row := by
      have same := List.find?_some found
      exact eq_of_beq same
    obtain ⟨i, eq⟩ := apps (List.mem_of_find?_eq_some found)
    rw [← name, eq] at hop
    exact notRow _ i op hop

theorem rowSpelling (b : Built) (o : Outer) (sel : Selected) (path : List String) (row : String)
    (h : (rowInputs b o sel).callee b.source path = .operation row) :
    ∃ op, OpFamily.ofSpelling? row = some (.op op) :=
  spelling (hosts := calleeHosts b o)
    (src := b.source) (path := path) (r := row) h

theorem operationUndeclared (g : Given) (src : SourceProgram) (p : RowParams) (I : ChapterInput)
    {name : String} {op : Op} (family : OpFamily.ofSpelling? name = some (.op op)) :
    (stateParams (builtOf g src) (outerOf (builtOf g src)) p I).declared name = none := by
  apply Option.not_isSome_iff_eq_none.mp
  exact apartDeclared _ _ _ _ name op family (callableName g src) (outerName g src)

theorem StateReading.total (g : Given) (src : SourceProgram) (sel : Selected) (I : ChapterInput) :
    let b := builtOf g src
    let o := outerOf b
    let p := rowInputs b o sel
    let sp := stateParams b o p I
    ∀ path row, p.callee b.source path = .operation row → (sp.declared row).isSome = true →
      ∀ ts ws why, p.operation row ts ws = .error why → stuckOwner why ≠ some .operations := by
  intro b o p sp path row callee declared
  obtain ⟨op, hop⟩ := rowSpelling b o sel path row callee
  exact False.elim (apartDeclared b o p I row op hop (callableName g src) (outerName g src) declared)

end Kernel.ReadProgram.Laws
