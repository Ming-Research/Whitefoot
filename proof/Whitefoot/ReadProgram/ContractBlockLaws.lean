module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.Unread
public import Whitefoot.OpProof.FactsExact

@[expose] public section


namespace Kernel.ReadProgram.Declarations

open FactsExact

private theorem bindersNil (bs : List Binder) (used : List String) :
    renameBinders [] [] used bs = (bs, []) := by
  induction bs generalizing used with
  | nil => rfl
  | cons b bs ih =>
    simp [renameBinders, term_subst_nil, ih]

private theorem statedNil (s : Stated) : s.substMany [] = s := by
  cases s with
  | rel r => simp [Stated.substMany, rel_subst_nil]
  | range c =>
    simp [Stated.substMany, RangeClause.renameApart, bindersNil, term_subst_nil, rel_subst_nil]

private theorem ensuresNil (es : List Ensures) :
    es.map (fun e => {e with body := e.body.substMany []}) = es := by
  simp [statedNil]

theorem blockRead {g : Given} {p : SourceProgram} {c : Callable} {t : Tree}
    (ok : unreadData g p = []) (h : (builtOf g p).callable? (readFn t).name = some c)
    (tree : c.tree = some t) : ∃ block, writtenBlock t = some block := by
  have clear : (builtOf g p).unreadCallables = [] := by
    simp only [unreadData, Built.unread, List.append_eq_nil_iff] at ok
    exact ok.2.1.1.1.1.1.1
  have hc := (List.append_eq_nil_iff.mp
    (List.flatMap_eq_nil_iff.mp clear c (List.mem_of_find?_eq_some h))).2
  cases e : writtenBlock t with
  | some block => exact ⟨_,rfl⟩
  | none => simp [Callable.unreadContract, tree, e] at hc

theorem blockWritten {t : Tree} {block : ContractBlock} {x : String}
    (one : (readFn t).results = [x]) (read : writtenBlock t = some block) :
    writtenContract t = some (block.contract (readFn t).params x) := by
  unfold writtenBlock ReadRecords.child? at read
  unfold writtenContract
  simp only [one]
  split at read
  · rename_i n hn
    rw [hn]
    simp [read]
  · rename_i hn
    cases read
    rw [hn]
    rfl

theorem singleContract {b : Parts} {c : Callable} {t : Tree} {x : String} {u : MT}
    (J : ChapterInput) (tree : c.tree = some t) (one : c.results = [(x,u)])
    {block : ContractBlock} (read : writtenBlock t = some block) :
    c.contract b J.chapterSetting.toRelSetting some =
      some ((block.contract (c.params.map Prod.fst) x).measures J.chapterSetting.toRelSetting c.params (some u)) := by
  have params : (c.params.mapM fun (x,t) =>
      ((some : MT → Option J.chapterSetting.toRelSetting.Ty) t).map (x, ·)) = some c.params := by
    induction c.params with
    | nil => rfl
    | cons x xs ih => rw [List.mapM_cons, ih]; rfl
  unfold Callable.contract
  simp only [tree, Option.bind_some, read, Callable.result, one, ensuresNil]
  erw [params]
  rfl

end Kernel.ReadProgram.Declarations
