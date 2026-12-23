import Whitefoot.TypeProof.ExpansionMemo
import Whitefoot.TypeProof.PartTypes

/-! # Composing the two passes over an argument list

The first pass reads all the written items. The second may see a larger
memo than the first. Each result therefore carries a proof that its raw
functions can be resolved from *any* consistent memo on the same path.
-/

namespace Kernel.L3.ExpansionMemo

open Modules (DeclRef Site TyW)

variable {sc : NameScope} {pt : Point} {s : Site} {d f n : Nat}
  {stack : List BindingKey} {m m' : BindingMemo}
  {w : TyW} {ws : List TyW} {as bs : List XArg} {xs ys : List Argument}

theorem run_bind {α β : Type} {a : StateM BindingMemo α} {x : α}
    (h : a.run m = (x, m')) (b : α → StateM BindingMemo β) :
    (a >>= b).run m = (b x).run m' := by
  rw [StateT.run_bind, h]
  rfl

/-! ## Resolved lists -/

theorem Done.ty {t : Ty} {a : Argument} (h : typePart a = some t) : Done [.ty t] [a] := by
  cases a <;> simp [typePart] at h <;> subst t <;>
    exact ⟨⟨rfl, rfl, rfl⟩, by simp [Resolved]⟩

theorem Done.const (c : CArg) : Done [.c c] [.constant c] :=
  ⟨⟨rfl, rfl, rfl⟩, by simp [Resolved]⟩

theorem Done.formal (j : Nat) : Done [.formal j] [.fnParam j] :=
  ⟨⟨rfl, rfl, rfl⟩, by simp [Resolved]⟩

theorem Done.entry (r : DeclRef) (as : List XArg) (xs : List Argument) :
    Done [.entry r as none] [.function r xs] :=
  ⟨⟨rfl, rfl, rfl⟩, by simp [Resolved]⟩

theorem Done.forwarded (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    Done (forwardedArgs sc gi g) (forwards sc gi g) := by
  unfold forwardedArgs forwards
  apply Done.append
  · generalize g.binders = names
    induction names with
    | nil => exact Done.nil
    | cons name names ih =>
      simp only [List.map_cons]
      split
      · exact (Done.ty (a := .typeParam _) rfl).append ih
      · exact (Done.const _).append ih
  · generalize Modules.indexed (fnBinders sc) = fs
    induction fs with
    | nil => exact Done.nil
    | cons pair fs ih =>
      obtain ⟨j, name⟩ := pair
      by_cases member : name.startsWith s!"#{gi}." = true
      · simp only [List.filterMap_cons, ite_eq_left member]
        exact (Done.formal j).append ih
      · simp only [List.filterMap_cons, ite_eq_right member]
        exact ih

private def marked (r : DeclRef) : Nat × XArg → XArg
  | (j, .entry f args none) => .entry f args (some (r, j))
  | (_, x) => x

/-- The member ordinal is metadata on the outer entry. -/
theorem Done.mark (h : Done as xs) (r : DeclRef) : Done (markEntries r as) xs := by
  have cols (rows : List (Nat × XArg)) :
      XArg.types (rows.map (marked r)) = XArg.types (rows.map Prod.snd) ∧
      XArg.consts (rows.map (marked r)) = XArg.consts (rows.map Prod.snd) ∧
      (rows.map (marked r)).map XArg.kind = (rows.map Prod.snd).map XArg.kind := by
    induction rows with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons row rows ih =>
      obtain ⟨j, a⟩ := row
      unfold XArg.types XArg.consts at *
      cases a with
      | entry f args origin =>
        cases origin <;> simp only [List.map_cons, marked, List.filterMap_cons, XArg.kind, XArg.kindOf,
          ih.1, ih.2.1, ih.2.2, and_self]
      | _ => simp only [List.map_cons, marked, List.filterMap_cons, XArg.kind, XArg.kindOf,
          ih.1, ih.2.1, ih.2.2, and_self]
  have eq : markEntries r as = (Modules.indexed as).map (marked r) := by
    unfold markEntries
    apply congrArg (fun f => (Modules.indexed as).map f)
    funext row
    obtain ⟨j, a⟩ := row
    cases a with
    | entry f args origin => cases origin <;> rfl
    | _ => rfl
  rw [eq]
  have all := cols (Modules.indexed as)
  rw [PartTypes.indexed_snd] at all
  refine ⟨⟨all.1.trans h.types, all.2.1.trans h.consts, all.2.2.trans h.kinds⟩, ?_⟩
  intro x mem q ws
  obtain ⟨⟨j, a⟩, child, rfl⟩ := List.mem_map.mp mem
  have ha : a ∈ as := by
    rw [← PartTypes.indexed_snd as]
    exact List.mem_map.mpr ⟨(j, a), child, rfl⟩
  have good := h.resolved a ha q ws
  cases a with
  | entry f args origin => cases origin <;> (intro eq; cases eq)
  | _ => first | exact good | intro eq; cases eq

/-! ## The resolution pass -/

def Solves (d : Nat) (sc : NameScope) (pt : Point) (s : Site) (stack : List BindingKey)
    (f : Nat) (as : List XArg) (xs : List Argument) : Prop :=
  ∀ m, Good sc stack m → ∃ bs m', (resolveFnsAt d sc pt s f as).run m = (some bs, m') ∧
    Good sc stack m' ∧ Done bs xs

theorem Solves.nil : Solves d sc pt s stack f [] [] := by
  intro m valid
  exact ⟨[], m, by rw [resolveFnsAt]; rfl, valid, Done.nil⟩

/-- Resolve a prefix and leave enough depth for any following items.
The depth bound is per raw function, so the tail receives the same f. -/
def Resumes (d : Nat) (sc : NameScope) (pt : Point) (s : Site) (stack : List BindingKey)
    (n : Nat) (as : List XArg) (xs : List Argument) : Prop :=
  ∀ f, n < f → ∀ bs ys, Solves d sc pt s stack f bs ys →
    Solves d sc pt s stack f (as ++ bs) (xs ++ ys)

private theorem skip_resolved (ready : Resolved as) {cs : List XArg}
    (rest : (resolveFnsAt d sc pt s f bs).run m = (some cs, m')) :
    (resolveFnsAt d sc pt s f (as ++ bs)).run m = (some (as ++ cs), m') := by
  induction as with
  | nil => exact rest
  | cons a as ih =>
    have head := ready a List.mem_cons_self
    have tail := ih (fun x hx => ready x (List.mem_cons_of_mem _ hx))
    rw [List.cons_append, List.cons_append]
    cases a with
    | raw => exact (head _ _ rfl).elim
    | _ =>
      simp only [resolveFnsAt, run_bind tail]
      rfl

theorem Done.resumes (h : Done as xs) : Resumes d sc pt s stack n as xs := by
  intro f _ tail zs next m valid
  obtain ⟨rest, m', ok, good, done⟩ := next m valid
  exact ⟨as ++ rest, m', skip_resolved h.resolved ok, good, h.append done⟩

theorem Resumes.finish (h : Resumes d sc pt s stack n as xs) (fuel : n < f) :
    Solves d sc pt s stack f as xs := by
  simpa only [List.append_nil] using h f fuel [] [] Solves.nil

private theorem token_length (ws : List TyW) : tokensOf ws = ws.flatten.length := by
  have aux (acc : Nat) :
      ws.foldl (fun n t => n + t.length) acc = acc + ws.flatten.length := by
    induction ws generalizing acc with
    | nil => simp
    | cons w ws ih => simp [ih, Nat.add_assoc]
  simpa only [tokensOf, Nat.zero_add] using aux 0

theorem raw_bound {q : Modules.Path} {k : Nat} {rest : TyW}
    (take : takeItems (rest.length + 1) k rest = some (ws, [])) :
    tokensOf [.fnArg q k :: rest] = tokensOf ws + 1 := by
  have flat : ws.flatten = rest := by simpa using Selection.partition_items take
  simp [token_length, flat]

private theorem Resumes.append (w : TyW) (ws : List TyW)
    (a : Resumes d sc pt s stack (tokensOf [w]) as xs)
    (b : Resumes d sc pt s stack (tokensOf ws) bs ys) :
    Resumes d sc pt s stack (tokensOf (w :: ws)) (as ++ bs) (xs ++ ys) := by
  intro f fuel tail zs next
  have add : tokensOf (w :: ws) = tokensOf [w] + tokensOf ws := by simp [token_length]
  rw [add] at fuel
  rw [List.append_assoc, List.append_assoc]
  exact a f (by omega) _ _ (b f (by omega) _ _ next)

/-! ## The expansion pass -/

private def ok (as : List XArg) : Except (Option Modules.Rejection) (List XArg) := .ok as

/-- Keep the groups until the end of the map. A successful empty group
is one result in this list and contributes no item to the flattening. -/
def Reads (d : Nat) (sc : NameScope) (pt : Point) (s : Site) (stack : List BindingKey)
    (ws : List TyW) (xs : List Argument) : Prop :=
  ∀ m, Good sc stack m → ∃ (groups : List (List XArg)) (m' : BindingMemo),
    (ws.mapM (expandItemAt d sc pt s)).run m = (groups.map ok, m') ∧ Good sc stack m' ∧
    Projects groups.flatten xs ∧ Resumes d sc pt s stack (tokensOf ws) groups.flatten xs

theorem Reads.nil : Reads d sc pt s stack [] [] := by
  intro m good
  exact ⟨[], m, by rw [List.mapM_nil]; rfl, good, Done.nil.toProjects, Done.nil.resumes⟩

theorem Reads.one
    (step : ∀ m, Good sc stack m → ∃ as m',
      (expandItemAt d sc pt s w).run m = (.ok as, m') ∧ Good sc stack m' ∧
      Projects as xs ∧ Resumes d sc pt s stack (tokensOf [w]) as xs) :
    Reads d sc pt s stack [w] xs := by
  intro m valid
  obtain ⟨as, m', h, good, cols, cont⟩ := step m valid
  refine ⟨[as], m', ?_, good, ?_⟩
  · rw [List.mapM_cons, List.mapM_nil, run_bind h]
    rfl
  · simpa using And.intro cols cont

theorem Reads.pure (h : expandItemAt d sc pt s w = pure (.ok as)) (done : Done as xs) :
    Reads d sc pt s stack [w] xs :=
  Reads.one fun m good => ⟨as, m, by rw [h]; rfl, good, done.toProjects, done.resumes⟩

theorem Reads.append (head : Reads d sc pt s stack [w] xs) (tail : Reads d sc pt s stack ws ys) :
    Reads d sc pt s stack (w :: ws) (xs ++ ys) := by
  intro m valid
  obtain ⟨gs, n, first, good, a, ca⟩ := head m valid
  obtain ⟨hs, l, rest, last, b, cb⟩ := tail n good
  refine ⟨gs ++ hs, l, ?_, last, ?_⟩
  · change (([w] ++ ws).mapM (expandItemAt d sc pt s)).run m = _
    rw [List.mapM_append, run_bind first, run_bind rest, List.map_append]
    rfl
  · rw [List.flatten_append]
    exact ⟨a.append b, Resumes.append w ws ca cb⟩

private theorem collect (gs : List (List XArg)) :
    (gs.map ok).mapM Except.toOption = some gs ∧
    ((gs.map ok).filterMap fun | .error e => e | .ok _ => none) = [] := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    rw [List.map_cons, List.mapM_cons, ih.1, List.filterMap_cons]
    exact ⟨rfl, ih.2⟩

theorem Reads.expand (h : Reads d sc pt s stack ws xs) (valid : Good sc stack m) :
    ∃ as m', (expandArgsAt d sc pt s ws).run m = ((some as, []), m') ∧
      Good sc stack m' ∧ Projects as xs ∧ Resumes d sc pt s stack (tokensOf ws) as xs := by
  obtain ⟨gs, n, result, good, cols, cont⟩ := h _ valid
  refine ⟨gs.flatten, n, ?_, good, cols, cont⟩
  rw [expandArgsAt, run_bind result]
  change ((Option.map List.flatten ((gs.map ok).mapM Except.toOption),
    (gs.map ok).filterMap fun | .error e => e | .ok _ => none), n) = _
  rw [(collect gs).1, (collect gs).2]
  rfl

end Kernel.L3.ExpansionMemo
