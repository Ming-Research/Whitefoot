module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.DeclarationLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

private theorem clauses {g : Given} {p : SourceProgram} (ok : unreadData g p = []) :
    (builtOf g p).unreadClauses = [] := by
  simp only [unreadData, Built.unread, List.append_eq_nil_iff] at ok
  exact ok.2.1.1.2

private theorem clause {b : Built} (ok : b.unreadClauses = []) (f : SourceFn) (hf : f ∈ b.source.fns)
    (q : SPos × Tree) (hq : q ∈ statementsOf f) :
    (∀ k ∈ q.2.stmt.kids, (k.prod = "header_invariant" → (RelRead.headerInvariant k).isSome = true) ∧
      (k.prod = "apart_clause" → (RelRead.apartClause k).isSome = true)) ∧
    (q.2.stmt.prod = "invariant_stmt" → (RelRead.localInvariant q.2.stmt).isSome = true) := by
  simp only [Built.unreadClauses, List.flatMap_eq_nil_iff] at ok
  have h := ok f hf q hq
  simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, List.filter_eq_nil_iff] at h
  constructor
  · intro k hk
    simpa [Option.isSome_iff_ne_none] using h.1 k hk
  · intro e
    simpa [e, Option.isSome_iff_ne_none] using h.2

private theorem statement {f : SourceFn} {q : SPos × Tree} (h : q ∈ statementsOf f) :
    stmtAt f.body q.1 = some q.2 := by
  obtain ⟨pos, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ht

private theorem traverse {α β : Type} (k : α → Option β) (xs : List α)
    (ok : ∀ x ∈ xs, (k x).isSome = true) : xs.mapM k = some (xs.filterMap k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp (ok x List.mem_cons_self)
    simp [e, ih fun y h => ok y (List.mem_cons_of_mem _ h)]

section
variable {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput}
local notation "A" => (stateParams b o prm J)
def cached (b : Built) (prm : RowParams) {J : ChapterInput} (sp : SourceStateParams J.chapterSetting)
    (f : SourceFn) (scope : List (String × String)) (x : String) : Option MT :=
  let bound := b.source.fns.map fun y => (y.name, Thunk.mk fun _ => bindingTypes b.source prm sp y)
  match scope.lookup x with
  | some key => (((bound.lookup f.name).map (·.get)).bind (·.lookup key)).join
  | none => (J.chapterSetting.constant x).map (·.1)

private theorem cached_eq (b : Built) (prm : RowParams) {J : ChapterInput} (sp : SourceStateParams J.chapterSetting)
    (unique : (b.source.fns.map SourceFn.name).Nodup) (f : SourceFn) (hf : f ∈ b.source.fns) (scope) :
    cached b prm sp f scope = scopeNameTy b.source prm sp f scope := by
  funext x
  let v := fun y : SourceFn => Thunk.mk fun _ => bindingTypes b.source prm sp y
  have h := StateProof.CallReads.lookup_of_mem (l := b.source.fns.map fun y => (y.name, v y))
    (by simpa [Function.comp_def] using unique) (List.mem_map.mpr ⟨f, hf, rfl⟩)
  unfold cached scopeNameTy
  dsimp only
  unfold v at h
  rw [h]
  rfl

private theorem body (unique : (b.source.fns.map SourceFn.name).Nodup) (ok : b.unreadClauses = []) :
    HeadersRead b.source prm A ∧ LocalsRead b.source prm A ∧ SeparationsRead b.source prm A := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf q hq
    refine ⟨_, traverse _ _ (fun k hk => (clause ok f hf q hq |>.1 k (List.mem_filter.mp hk).1).1
      (eq_of_beq (List.mem_filter.mp hk).2)), ?_⟩
    rw [← cached_eq b prm A unique f hf]
    change (match stmtAt f.body q.1 with
      | some (s : Tree) => ((s.stmt.kids.filter (fun t : Tree => t.prod == "header_invariant")).filterMap RelRead.headerInvariant).map
          (HeaderInvariant.measures J.chapterSetting.toRelSetting (cached b prm A f (headerScope f q.1 s)))
      | none => []) = _
    rw [statement hq]
  · intro f hf q hq
    have read : (A).localInvariant f q.1 = ((stmtAt f.body q.1).bind fun s =>
      if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map (·.measures J.chapterSetting.toRelSetting (cached b prm A f (scopeAt f q.1)))
      else none) := rfl
    rw [read, statement hq, cached_eq b prm A unique f hf]
    split
    · rename_i e
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((clause ok f hf q hq).2 e)
      exact ⟨i, hi, by simp [hi, e]⟩
    · rename_i e
      simp [e]
  · intro f hf q hq
    have read : (A).separation f q.1 = (q.2.stmt.kids.find? (·.prod == "apart_clause")).bind fun n =>
        (RelRead.apartClause n).map fun c => c.measures J.chapterSetting.toRelSetting
          (separationNameTy b.source prm A f q.1 q.2 c) := by
      change ((stmtAt f.body q.1).bind fun s =>
        ((s.stmt.kids.find? (·.prod == "apart_clause")).bind RelRead.apartClause).map fun c =>
          c.measures J.chapterSetting.toRelSetting fun x =>
            if x == c.lower || x == c.higher then some (J.chapterSetting.int 64 false)
            else cached b prm A f (headerScope f q.1 s) x) = _
      rw [statement hq, Option.bind_some, cached_eq b prm A unique f hf]
      cases q.2.stmt.kids.find? (·.prod == "apart_clause") <;> rfl
    rw [read]
    split
    · rename_i n hn
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
        ((clause ok f hf q hq |>.1 n (List.mem_of_find?_eq_some hn)).2 (eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "apart_clause") hn)))
      exact ⟨c, hc, by rw [hn]; simp [hc]⟩
    · rename_i hn
      rw [hn]; rfl
end

variable {g : Given} {p : SourceProgram}
local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)

theorem headers (ok : unreadData g p = []) : HeadersRead (B).source P S :=
  (body (o := O) (prm := P) (J := I) (functionKeys g p) (clauses ok)).1

theorem locals (ok : unreadData g p = []) : LocalsRead (B).source P S :=
  (body (o := O) (prm := P) (J := I) (functionKeys g p) (clauses ok)).2.1

theorem separations (ok : unreadData g p = []) : SeparationsRead (B).source P S :=
  (body (o := O) (prm := P) (J := I) (functionKeys g p) (clauses ok)).2.2

end Kernel.ReadProgram.Declarations
