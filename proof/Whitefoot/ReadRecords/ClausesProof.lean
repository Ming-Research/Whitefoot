module

public import Whitefoot.ReadRecords.TypesProof
public import Whitefoot.ReadRecords.Clauses

/-!
# Clauses meet the source format (REL-1)

Each path a clause writes is one name or a use, in the domain its last name
selects or, in a function argument with no member, as a function.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView STok Clause)
open L3.SourceRecord (covered pathDomain clausePaths signaturePaths)

theorem spelling_typeId (s : String) : isTypeSpelling s = Modules.isTypeId s := rfl

def PathsCovered (f : FileId) (r : RecordView) (ts : List STok) : Prop := clausePaths f r none ts = true

/-- What a token before a path adds only admits more. -/
theorem paths_after {f : FileId} {r : RecordView} {ts : List STok} (prev : Option STok) (h : PathsCovered f r ts) :
    clausePaths f r prev ts = true := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    unfold PathsCovered at h
    cases t with
    | path q =>
      simp only [clausePaths, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      rcases h.1 with c | c
      · exact .inl c
      · exact absurd c.1 (by decide)
    | binder _ => exact h
    | lit _ => exact h

theorem paths_append {f : FileId} {r : RecordView} : ∀ (a b : List STok) (prev : Option STok),
    clausePaths f r prev a = true → PathsCovered f r b → clausePaths f r prev (a ++ b) = true
  | [], _, prev, _, hb => paths_after prev hb
  | t :: a, b, prev, ha, hb => by
    simp only [clausePaths, List.cons_append, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, paths_append a b _ ha.2 hb⟩

theorem paths_flatMap {f : FileId} {r : RecordView} {α : Type} {g : α → List STok} : ∀ (xs : List α),
    (∀ x ∈ xs, PathsCovered f r (g x)) → PathsCovered f r (xs.flatMap g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons]
    exact paths_append _ _ _ (h x List.mem_cons_self) (paths_flatMap xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Tokens with no path. -/
theorem paths_free {f : FileId} {r : RecordView} : ∀ (ts : List STok) (prev : Option STok),
    (∀ q, STok.path q ∉ ts) → clausePaths f r prev ts = true
  | [], _, _ => rfl
  | t :: ts, prev, h => by
    have rest := paths_free (f := f) (r := r) ts (some t) fun q m => h q (List.mem_cons_of_mem _ m)
    cases t with
    | path q => exact absurd List.mem_cons_self (h q)
    | binder _ => exact rest
    | lit _ => exact rest

theorem paths_single {f : FileId} {r : RecordView} {q : Modules.Path} (prev : Option STok)
    (h : covered f r (pathDomain q) q = true) : clausePaths f r prev [.path q] = true := by
  simp only [clausePaths, h, Bool.true_or, Bool.and_true]

/-- A function argument's path with no member after it. -/
theorem paths_function {f : FileId} {r : RecordView} {q : Modules.Path} (h : covered f r .callable q = true) :
    clausePaths f r (some (.lit "fn")) [.path q] = true := by
  have e : (some (STok.lit "fn") == some (STok.lit "fn")) = true := by decide
  simp only [clausePaths, e, h, Bool.and_true, Bool.or_true]

structure ClauseOk (f : FileId) (res : Got (List STok)) : Prop where
  fine : Fine f res.2
  paths : ∀ r, Within r res.2 → PathsCovered f r res.1

theorem clause_join {f : FileId} {rs : List (Got (List STok))} (h : ∀ x ∈ rs, ClauseOk f x) :
    ClauseOk f (rs.flatMap (·.1), Met.join (rs.map (·.2))) := by
  refine ⟨fine_join fun m hm => ?_, fun r hr => paths_flatMap _ fun y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact (h y hy).fine
  · exact (h y hy).paths r (within_join.mp hr _ (List.mem_map.mpr ⟨y, hy, rfl⟩))

theorem clause_plain {f : FileId} {ts : List STok} (h : ∀ q, STok.path q ∉ ts) : ClauseOk f (ts, {}) :=
  ⟨fine_empty f, fun _ _ => paths_free _ _ h⟩

theorem clause_name (w : Where) (l : List String) (dom : Modules.Domain) (t : Tok) :
    ClauseOk w.file ([nameOrPath l t], nameMet w dom l t) := by
  unfold nameOrPath nameMet
  split
  · exact clause_plain (by simp)
  · exact ⟨nameUse_fine w dom t, fun r _ => paths_single none (covered_single rfl)⟩

/-- A token that is no name of its own, a generic literal's suffix included. -/
theorem clause_leaf (w : Where) (b : Binders) (t : Tok) : ClauseOk w.file (leafTokens w b t) := by
  unfold leafTokens
  split
  · rename_i body s _
    have name := clause_name w b.types .typeName (suffixName t s)
    exact ⟨name.fine, fun r hr => paths_append [.lit (body ++ "_")] _ none rfl (name.paths r hr)⟩
  · exact clause_plain (by simp)

/-- A child is a formed token or a derived node. -/
theorem Good.below {n k : Tree} (h : Good n) (hk : k ∈ n.kids) : (∃ t, k = .leaf t) ∨ Good k := by
  obtain ⟨p, _, hs⟩ := h.derived
  rcases kid_of hs k hk with ⟨t, _, rfl, _⟩ | ⟨q, ks, rfl, _, s⟩
  · exact .inl ⟨t, rfl⟩
  · refine .inr ⟨s, fun x hx => h.tokens x ?_⟩
    cases n with
    | leaf => cases hk
    | node _ kids => exact mem_tokensList.mpr ⟨_, hk, hx⟩

theorem getLast_concat {q : Modules.Path} {s : String} (h : q.comps.getLast? = some s) :
    pathDomain q = if Modules.isTypeId s then .typeName else .callable := by
  unfold pathDomain
  rw [h, Option.getD_some, spelling_typeId]

theorem calleeHead_cases (b : Binders) (c : CalleeParts) :
    (∃ s, calleeHead b c = .binder s) ∨ calleeHead b c = .path (pathOf c.path) := by
  unfold calleeHead
  cases c.path with
  | nil => exact .inr rfl
  | cons t ts =>
    cases ts with
    | cons _ _ => exact .inr rfl
    | nil =>
      cases c.pack.isSome with
      | true => exact .inr rfl
      | false =>
        by_cases own : b.callables.contains t.text = true
        · exact .inl ⟨t.text, by simp only [Bool.false_eq_true, ↓reduceIte, nameOrPath, own]⟩
        · exact .inr (by simp only [Bool.false_eq_true, ↓reduceIte, nameOrPath, own])

/-- Only a group or a type has a member after it. -/
theorem Parts.member_pack {c : CalleeParts} (h : Parts c) {m : Tok} (hm : c.member = some m) : c.pack.isSome = true := by
  cases h with
  | group pk => rw [pk]; rfl
  | function _ no => rw [no] at hm; cases hm
  | operation _ no => rw [no] at hm; cases hm

/-- The token before a callee: a function argument's `fn`, or any. -/
def before : Bool → Option STok
  | true => some (.lit "fn")
  | false => none

/-- A callee's tokens, `args` being its group's arguments. -/
theorem callee_tokens {w : Where} {c : CalleeParts} (p : Parts c) (b : Binders) (argument : Bool)
    {args : Got (List STok)} (ha : ClauseOk w.file args) {met : Met}
    (hm : met = (if (c.pack.isNone && c.names.length == 1 && c.names.all fun t => b.callables.contains t.text) then {}
        else c.lookup w argument) ++ args.2) :
    Fine w.file met ∧
      ∀ r, Within r met → clausePaths w.file r (before argument) (calleeTokens b c args.1) = true := by
  subst hm
  constructor
  · refine Fine.append ?_ ha.fine
    split
    · exact fine_empty _
    · exact lookup_fine w c argument
  · intro r hr
    obtain ⟨hl, hb⟩ := within_append.mp hr
    have rest : PathsCovered w.file r (args.1 ++ (c.member.toList.flatMap fun m => [.lit "::", .lit m.text])) :=
      paths_append _ _ _ (ha.paths r hb) (paths_free _ _ (by
        intro q hq
        obtain ⟨m, _, hq⟩ := List.mem_flatMap.mp hq
        simp at hq))
    unfold calleeTokens
    rw [List.cons_append]
    refine paths_append [calleeHead b c] _ _ ?_ rest
    rcases calleeHead_cases b c with ⟨s, e⟩ | e
    · rw [e]
      exact paths_free _ _ (by simp)
    · rw [e]
      by_cases one : c.path.length = 1
      · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp one
        rw [ht]
        exact paths_single _ (covered_single rfl)
      · have own : (c.pack.isNone && c.names.length == 1 && c.names.all fun t => b.callables.contains t.text) = false := by
          cases hp : c.pack with
          | some _ => rfl
          | none =>
            have : c.path = c.names := by simp [CalleeParts.path, hp]
            rw [this] at one
            simp [one]
        rw [own] at hl
        have cov : covered w.file r (if (if argument then c.member.isSome else c.pack.isSome) then .typeName else .callable)
            (pathOf c.path) = true := pathUse_covered (w := w) rfl hl
        have dom : pathDomain (pathOf c.path) = if c.pack.isSome then .typeName else .callable := by
          cases p with
          | @group _ x pk _ _ name word front _ =>
            have hp : c.path = c.names ++ [x] := by simp [CalleeParts.path, pk, name]
            rw [hp, getLast_concat (front_last front), word.typeId, pk]
            rfl
          | @function pre x pk hm names front word =>
            have hp : c.path = pre ++ [x] := by simp [CalleeParts.path, pk, names]
            rw [hp, getLast_concat (front_last front), word.notTypeId, pk]
            rfl
          | @operation x pk hm names _ =>
            exact absurd (by simp [CalleeParts.path, pk, names]) one
        cases argument with
        | false =>
          refine paths_single _ ?_
          rw [dom]
          exact cov
        | true =>
          cases hm : c.member with
          | none =>
            rw [hm] at cov
            exact paths_function cov
          | some m =>
            rw [hm] at cov
            refine paths_single _ ?_
            rw [dom, p.member_pack hm]
            exact cov

theorem calleeAt_ok {read : Tree → Got (List STok)} {w : Where} (b : Binders) (argument : Bool) {n : Tree} (h : Good n)
    (hq : n.prod = "callee") (hr : ∀ t, Good t → t.size + 1 ≤ n.size → ClauseOk w.file (read t)) :
    Fine w.file (calleeAt read w b argument n).2 ∧ ∀ r, Within r (calleeAt read w b argument n).2 →
      clausePaths w.file r (before argument) (calleeAt read w b argument n).1 = true := by
  obtain ⟨parts, below⟩ := callee_parts h hq
  refine callee_tokens parts b argument (args := (_, _)) (clause_join fun x hx => ?_) rfl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hl)
  obtain ⟨good, _, sg⟩ := below g hg
  have f := good.childIn ht
  have := f.size
  exact hr t f.good (by omega)

theorem clauseAt_ok : ∀ (fuel : Nat) (w : Where) (b : Binders) (n : Tree), ((∃ t, n = .leaf t) ∨ Good n) →
    n.size ≤ fuel → ClauseOk w.file (clauseAt fuel w b n)
  | fuel, w, b, .leaf t, _, _ => by
    cases fuel <;> (simp only [clauseAt]; exact clause_leaf w b t)
  | 0, _, _, .node p ks, _, sz => by
    have := size_pos' (.node p ks)
    omega
  | fuel + 1, w, b, .node p kids, h, sz => by
    have h : Good (.node p kids) := by
      rcases h with ⟨_, no⟩ | h
      · cases no
      · exact h
    have sub : ∀ k ∈ kids, ClauseOk w.file (clauseAt fuel w b k) := by
      intro k hk
      have := kid_size (n := .node p kids) hk
      exact clauseAt_ok fuel w b k (h.below hk) (by omega)
    have named : ∀ (t : Terminal) (g : Tok → STok) (met : Tok → Met), (∀ x, ClauseOk w.file ([g x], met x)) →
        ∀ x ∈ kids.map (fun
          | .leaf x => if satisfies x t then ([g x], met x) else leafTokens w b x
          | k => clauseAt fuel w b k), ClauseOk w.file x := by
      intro t g met hg x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      cases k with
      | leaf y =>
        dsimp only
        split
        · exact hg y
        · exact clause_leaf w b y
      | node q ls => exact sub _ hk
    rw [clauseAt]
    dsimp only
    split
    · exact clause_join (named _ _ _ (clause_name w _ _))
    split
    · exact clause_join (named _ _ _ fun x => clause_plain (by simp))
    split
    · rename_i hp
      have hp : p = "fieldbind" := by simpa using hp
      obtain ⟨ks, e, s⟩ := h.open (q := "fieldbind") hp (e := .seq [.term .ident, k ":", .term .ident]) (by decide +kernel)
      obtain ⟨x, b1, e1, _, h1⟩ := seq_term s
      obtain ⟨c, b2, e2, _, h2⟩ := seq_term h1
      obtain ⟨y, b3, e3, _, h3⟩ := seq_term h2
      cases inv_seqNil h3
      have lv : leaves (.node p kids) = [x, c, y] := by rw [e, e1, e2, e3]; rfl
      rw [lv]
      exact clause_plain (by simp)
    split
    · rename_i hp
      have hp : p = "callee" := by simpa using hp
      have c := calleeAt_ok (w := w) (read := clauseAt fuel w b) b false h hp fun x hx _ =>
        clauseAt_ok fuel w b x (.inr hx) (by omega)
      exact ⟨c.1, c.2⟩
    split
    · rename_i hp
      have hp : p = "function_arg" := by simpa using hp
      obtain ⟨ks, e, s⟩ := h.open (q := "function_arg") hp
        (e := .seq [k "fn", r "callee", .opt (.seq [k "::", r "targs"])]) (by decide +kernel)
      cases e
      obtain ⟨t, b1, e1, _, h1⟩ := seq_term s
      obtain ⟨ls, b2, e2, _⟩ := seq_ref h1
      subst e2
      subst e1
      have mem : Tree.node "callee" ls ∈ (Tree.node "function_arg" (.leaf t :: .node "callee" ls :: b2)).kids := by
        simp [Tree.kids]
      have good := (h.below mem).resolve_left (by rintro ⟨_, no⟩; cases no)
      have := kid_size mem
      have c := calleeAt_ok (w := w) (read := clauseAt fuel w b) b true good rfl fun x hx _ =>
        clauseAt_ok fuel w b x (.inr hx) (by omega)
      have rest := clause_join (f := w.file) (rs := b2.map (clauseAt fuel w b)) fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact sub k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
      unfold argumentAt
      refine ⟨c.1.append rest.fine, fun r hr => ?_⟩
      obtain ⟨hc, hb⟩ := within_append.mp hr
      exact paths_append (.lit "fn" :: _) _ none (c.2 r hc) (rest.paths r hb)
    split
    · rename_i hp
      have hp : p = "type_path" := by simpa using hp
      obtain ⟨pre, x, nm, front, wx⟩ := type_path_names h hp
      rw [nm]
      refine ⟨pathUse_fine w _ _ rfl, fun r hr => paths_single none ?_⟩
      rw [getLast_concat (front_last front), wx.typeId]
      exact pathUse_covered rfl hr
    split
    · exact clause_join (named _ _ _ (clause_name w _ _))
    · exact clause_join fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact sub k hk

theorem readRelation_ok {w : Where} {b : Binders} {n : Tree} (h : (∃ t, n = .leaf t) ∨ Good n) :
    ClauseOk w.file (readRelation w b n) :=
  clauseAt_ok _ w b n h (by unfold steps; omega)

theorem readUses_ok {w : Where} {n : Tree} (h : (∃ t, n = .leaf t) ∨ Good n) : Fine w.file (readUses w n) :=
  (readRelation_ok (b := {}) h).fine

theorem clauseBody_ok {w : Where} {b : Binders} {n : Tree} (h : Good n) : ClauseOk w.file (clauseBody w b n) := by
  unfold clauseBody
  refine clause_join fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact readRelation_ok (h.below (List.mem_of_mem_drop (List.dropLast_subset _ hk)))

/-- The clauses of a contract block, and the uses of their paths. -/
structure ContractOk (f : FileId) (res : Got (List Clause)) : Prop where
  fine : Fine f res.2
  paths : ∀ r, Within r res.2 → PathsCovered f r (res.1.flatMap Clause.toks)

theorem readClause_ok {w : Where} {b : Binders} {n : Tree} (h : Good n)
    (hq : n.prod = "contract_define" ∨ n.prod = "requires_clause" ∨ n.prod = "ensures_clause") :
    ∃ v, (readClause w b n).1 = some v ∧ Fine w.file (readClause w b n).2 ∧ True ∧
      ∀ r, Within r (readClause w b n).2 → PathsCovered w.file r v.toks := by
  unfold readClause
  rcases hq with hq | hq | hq
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
    obtain ⟨e, he⟩ := h.has hq "relation" (by decide +kernel)
    have ok := readRelation_ok (w := w) (b := b) (.inr (h.child he).good)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx, he]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr => ok.paths r hr⟩
  · have ok := clauseBody_ok (w := w) (b := b) h
    simp only [hq, String.reduceBEq, ↓reduceIte]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr => ok.paths r hr⟩
  · have ok := clauseBody_ok (w := w) (b := b) h
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, ok.fine, trivial, fun r hr => ok.paths r hr⟩

theorem clauses_ok {w : Where} {own : Binders} {c : Tree} (h : Good c) (hq : c.prod = "contract_block") :
    ContractOk w.file (gather (readClause { w with role := .contract } own) (c.kids.filter (·.prod != ""))) := by
  have all := gather_all (f := w.file) (read := readClause { w with role := .contract } own)
    (ns := c.kids.filter (·.prod != "")) (P := fun _ => True) (C := fun r v => PathsCovered w.file r v.toks) (by
      intro k hk
      obtain ⟨mem, ne⟩ := List.mem_filter.mp hk
      have ne : k.prod ≠ "" := by simpa using ne
      have among := h.among hq mem ne ["contract_define", "requires_clause", "ensures_clause"] (by decide +kernel)
      exact readClause_ok (w := { w with role := .contract }) (h.kid mem ne) (by simpa using among))
  refine ⟨all.1, fun r hr => paths_flatMap _ fun v hv => all.2.2 r hr v hv⟩

theorem readContract_ok {w : Where} {b : Binders} {n : Tree} (h : Good n) :
    ContractOk w.file (readContract w b (child? n "contract_block")) := by
  cases hc : child? n "contract_block" with
  | none => exact ⟨fine_empty _, fun _ _ => rfl⟩
  | some c =>
    have f := h.child hc
    unfold readContract
    exact clauses_ok f.good f.prod

theorem signature_paths {f : FileId} {r : RecordView} {row : List STok} {cs : List Clause}
    (hr : PathsCovered f r row) (hc : PathsCovered f r (cs.flatMap Clause.toks)) :
    signaturePaths f r row cs = true := by
  unfold signaturePaths
  exact paths_append _ _ _ hr hc

end Kernel.ReadRecords
