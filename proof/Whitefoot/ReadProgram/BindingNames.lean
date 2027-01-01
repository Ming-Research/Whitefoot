module

public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.ReadRecords.Derived
public import Whitefoot.DescribeProof.RootTypes.Operands

/-! Binding names can be recovered from the words of a header. Closed types
cannot insert a colon, an arrow or the start of an effect row. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Header

def visible : Word → String
  | (.lower, s) | (.punct, s) => s
  | _ => ""

def token (t : Tok) : Word := (t.shape, t.text)

def quiet (s : String) : Bool := ![":","->","pure","reads","writes"].contains s

theorem identQuiet {t : Tok} (ok : satisfies t .ident = true)
    (colon : t.text ≠ ":") (arrow : t.text ≠ "->") : quiet t.text = true := by
  have un := (Bool.and_eq_true_iff.mp ok).2
  have apart : ∀ s ∈ ["pure","reads","writes"], t.text ≠ s := by
    intro s h eq
    rw [eq] at un
    have : ∀ x ∈ ["pure","reads","writes"], reservedWords.contains x = true := by decide +kernel
    rw [this s h] at un
    cases un
  simp [quiet, colon, arrow, apart "pure" (by decide), apart "reads" (by decide), apart "writes" (by decide)]

def Clear (ws : List Word) := ∀ w ∈ ws, quiet (visible w) = true

private theorem plain {s : String} (h : quiet s = true) (sh : Shape) : quiet (visible (sh,s)) = true := by
  cases sh <;> first | exact h | rfl

private theorem keyword {s : String} (h : quiet s = true) : quiet (visible (word s)) = true := by
  unfold word
  split <;> exact plain h _

private theorem angles (ws : List (List Word)) (h : ∀ w ∈ ws, Clear w) : Clear (angled ws) := by
  cases ws with
  | nil => simp [Clear, angled]
  | cons a rest =>
    intro w hw
    simp only [angled, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
    rcases hw with ((rfl | mem) | ⟨l, hl, rfl | mem⟩) | rfl
    · exact keyword rfl
    · exact h _ List.mem_cons_self w mem
    · exact keyword rfl
    · exact h _ (List.mem_cons_of_mem _ hl) w mem
    · exact keyword rfl

private theorem actuals {α : Type} {xs : List α} {f : α → Option (List Word)}
    (good : ∀ x ws, f x = some ws → Clear ws) {ys : List (List Word)}
    (h : xs.mapM f = some ys) : ∀ w ∈ ys, Clear w := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact List.forall_mem_cons.mpr ⟨good x _ ha, ih hb⟩

private theorem constant (c : CArg) (ws : List Word) (h : constWords c = some ws) : Clear ws := by
  unfold constWords at h
  split at h <;> cases h
  intro w hw
  cases List.mem_singleton.mp hw
  rfl

private theorem function (b : Parts) (f : FnTy) (ws : List Word) (h : fnWords b.name f = some ws) : Clear ws := by
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact keyword rfl
  cases List.mem_singleton.mp hw
  have hi : quiet (ReadRecords.instanceName i) = true := by
    unfold quiet
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro mem
    have apart : ∀ x ∈ [":","->","pure","reads","writes"], x.toList.head? ≠ some '@' := by decide
    exact ReadRecords.instanceName_apart i (apart _ (List.contains_iff_mem.mp mem)) rfl
  unfold Parts.name
  split
  · unfold ReadRecords.unitName; split
    · rfl
    · exact hi
  · exact hi

private theorem numeric {s : String} (h : s.toList.head? ∈ [some 'i',some 'f',some 'u']) : quiet s = true := by
  have no : ∀ x ∈ [":","->","pure","reads","writes"], x.toList.head? ∉ [some 'i',some 'f',some 'u'] := by decide
  unfold quiet
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact fun m => no _ (List.contains_iff_mem.mp m) h

mutual
theorem closed (b : Parts) (t : Ty) (ws : List Word) (h : typeWords b.name t = some ws) : Clear ws := by
  cases t with
  | named d ts cs fs =>
    rw [typeWords] at h
    obtain ⟨tys, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨args, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fns, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    refine angles _ ?_ w hw
    simp only [List.forall_mem_append]
    exact ⟨⟨closedList b ts tys ht, actuals constant hc⟩, actuals (function b) hf⟩
  | run flag e =>
    cases flag <;> simp only [typeWords] at h
    · cases h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact keyword rfl
    exact angles [a] (by simpa using closed b e a ha) w hw
  | param => rw [typeWords] at h; cases h
  | int b flag =>
    cases flag <;> simp only [typeWords] at h <;> cases h <;> intro w hw <;> cases List.mem_singleton.mp hw <;>
      apply keyword <;> apply numeric <;>
      simp [Ty.text, String.toList_append, show toString "i" = "i" by rfl, show toString "u" = "u" by rfl,
        show "u".toList = ['u'] by rfl, show "i".toList = ['i'] by rfl]
  | unit | float =>
    simp only [typeWords] at h
    cases h
    intro w hw
    cases List.mem_singleton.mp hw
    apply keyword
    apply numeric
    simp [Ty.text, String.toList_append, show toString "f" = "f" by rfl, show "f".toList = ['f'] by rfl]

theorem closedList (b : Parts) (ts : List Ty) (ws : List (List Word)) (h : typesWords b.name ts = some ws) :
    ∀ w ∈ ws, Clear w := by
  cases ts with
  | nil => rw [typesWords] at h; cases h; simp
  | cons t ts =>
    rw [typesWords] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.forall_mem_cons.mpr ⟨closed b t a ha, closedList b ts l hl⟩
end

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open ReadRecords DeliveryProof

def Valid (n : Tree) := ∀ t ∈ n.tokens, t.readable = true

theorem under {q : String} {ks : List Tree} {k : Tree}
    (v : Valid (.node q ks)) (mem : k ∈ ks) : Valid k :=
  fun t ht => v t (RenderInv.mem_tokensList mem ht)

theorem ident {t : Tok} (v : t.readable = true) (ok : satisfies t .ident = true) :
    t.shape = .lower ∧ quiet t.text = true := by
  have lo : t.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
  refine ⟨lo, identQuiet ok ?_ ?_⟩ <;> intro h <;>
    have bad := DescribeProof.RootTypes.readable_text (shape := .punct) (t := t)
      (by decide +kernel) (by decide) v h <;> rw [lo] at bad <;> contradiction

def safe : Terminal → Bool
  | .fixed s => quiet s
  | .digits | .ident | .typeid | .opname => true
  | _ => false

private theorem terminal {t : Tok} {y : Terminal} (v : t.readable = true) (ok : satisfies t y = true)
    (h : safe y = true) : quiet (visible (token t)) = true := by
  cases y with
  | fixed s =>
    have e : t.text = s := eq_of_beq ok
    unfold token
    rw [e]
    cases t.shape <;> first | exact h | rfl
  | ident =>
    obtain ⟨e, q⟩ := ident v ok
    unfold token; rw [e]; exact q
  | digits =>
    have e : t.shape = .num := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    unfold token; rw [e]; rfl
  | typeid | opname => unfold token; rw [eq_of_beq ok]; rfl
  | _ => cases h

def productions := ["type","type_path","targs","targ","const","infix_op",
    "function_arg","callee","callee_path","pack_use"]

private theorem grammarSafe :
    ∀ q ∈ productions, onRhs q (fun e => (termsE e).all safe && (refsE e).all productions.contains) = true := by
  decide +kernel

private theorem raw (n : Tree) (v : Valid n) (sh : Shapes (.ref n.prod) [n]) (hq : n.prod ∈ productions) :
    Clear (n.tokens.map token) := by
  obtain ⟨p, ks, eq, hp, hs⟩ := inv_ref sh
  have e : n = .node n.prod ks := List.singleton_inj.mp eq
  have kids : n.kids = ks := by rw [e]; rfl
  obtain ⟨ts, qs⟩ := Bool.and_eq_true_iff.mp (onRhs_of (grammarSafe _ hq) hp)
  intro w hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  have mem := ht
  rw [e] at mem
  obtain ⟨k, hk, tk⟩ := mem_tokensList.mp mem
  rcases kid_of hs k hk with ⟨u,y,rfl,hy,ok⟩ | ⟨q,l,rfl,hq',der⟩
  · have same : t = u := List.mem_singleton.mp tk
    subst u
    exact terminal (v t ht) ok (List.all_eq_true.mp ts y hy)
  · exact raw (.node q l) (under (q := n.prod) (ks := ks) (by rw [← e]; exact v) hk) der
      (List.contains_iff_mem.mp (List.all_eq_true.mp qs _ hq')) _ (List.mem_map_of_mem tk)
termination_by n.size
decreasing_by exact kid_size (by rw [kids]; exact hk)

structure Mode where
  setting : Setting
  parts : Parts
  name : setting.name = parts.name
  inst : setting.inst.isSome = true

def emit : Option Mode → Nat → Tree → List Word
  | none, _, n => n.tokens.map token
  | some m, k, n => (rewrite m.setting k {} n).toks.map token

theorem typeClear (m : Option Mode) (k : Nat) {ks : List Tree} (v : Valid (.node "type" ks))
    (sh : Shapes (.ref "type") [.node "type" ks]) : Clear (emit m k (.node "type" ks)) := by
  have h := raw (.node "type" ks) v sh (by change "type" ∈ productions; decide)
  cases m with
  | none => exact h
  | some m =>
    cases k with
    | zero => exact h
    | succ k =>
      rw [emit, rewrite]
      simp only [beq_self_eq_true, ↓reduceIte, m.inst]
      split
      · rename_i ws got
        have good : Clear ws := by
          obtain ⟨⟨_,_,_,_⟩,_,ht⟩ := Option.bind_eq_some_iff.mp got
          dsimp only at ht
          split at ht
          · rw [m.name] at ht
            exact closed _ _ _ ht
          · contradiction
        simpa [inPlace, token, Function.comp_def] using good
      · exact h

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

def marks : List Word → String → List (Option String)
  | [], _ => []
  | w :: ws, prev =>
    let s := visible w
    if [ "pure", "reads", "writes" ].contains s then []
    else if s == ":" then some prev :: marks ws s
    else if s == "->" then none :: marks ws s
    else marks ws s

def Gives (ws : List Word) (ns : List (Option String)) :=
  ∀ tail after, (∀ prev, marks tail prev = after) → ∀ prev, marks (ws ++ tail) prev = ns ++ after

theorem Gives.join {xs ys : List Word} {a b : List (Option String)} (h : Gives xs a) (g : Gives ys b) :
    Gives (xs ++ ys) (a ++ b) := by
  intro tail after t prev
  rw [List.append_assoc, h _ _ (g _ _ t), List.append_assoc]

theorem skip {xs : List Word} (h : Clear xs) : Gives xs [] := by
  induction xs with
  | nil => exact fun _ _ t => t
  | cons w ws ih =>
    obtain ⟨q, rest⟩ := List.forall_mem_cons.mp h
    have t := ih rest
    intro tail after end_ prev
    simp [quiet] at q
    simp [marks, q, t tail after end_]

theorem pair {x : Word} (q : quiet (visible x) = true) :
    Gives [x, (.punct, ":")] [some (visible x)] := by
  intro tail after end_ prev
  simp [quiet] at q
  simp [marks, q, end_, show visible (.punct, ":") = ":" by rfl]

theorem arrow : Gives [(.punct,"->")] [none] := by
  intro tail after end_ prev
  exact congrArg (none :: ·) (end_ "->")

theorem separate (ps rs ps' rs' : List String)
    (eq : ps.map some ++ none :: rs.map some = ps'.map some ++ none :: rs'.map some) :
    ps = ps' ∧ rs = rs' := by
  have inj : Function.Injective (@some String) := fun _ _ => Option.some.inj
  induction ps generalizing ps' with
  | nil =>
    cases ps' with
    | nil =>
      have same : rs.map some = rs'.map some := (List.cons.inj eq).2
      have back (xs : List String) : (xs.map some).filterMap id = xs := by
        induction xs with
        | nil => rfl
        | cons x xs ih => rw [List.map_cons, List.filterMap_cons, ih]; rfl
      exact ⟨rfl, (back rs).symm.trans ((congrArg (List.filterMap id) same).trans (back rs'))⟩
    | cons => cases eq
  | cons x ps ih =>
    cases ps' with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      have e := ih ys b
      exact ⟨by rw [inj a,e.1], e.2⟩

theorem flatten (xs : List Tree) : Tree.tokensList xs = xs.flatMap Tree.tokens := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Tree.tokensList, ih, List.flatMap_cons]

theorem node (m : Option Mode) (fuel : Nat) {q : String}
    (hq : q ∈ ["param_list","param","result_binding","rtype"])
    (ks : List Tree) :
    emit m (fuel + 1) (.node q ks) = ks.flatMap (emit m fuel) := by
  cases m with
  | none =>
    simp [emit, Tree.tokens, flatten, List.map_flatMap]
    rfl
  | some m =>
    have plain : q ≠ "type" ∧ q ≠ "targs" ∧ q ≠ "type_path" ∧ q ≠ "let_stmt" ∧ q ≠ "const" ∧
        q ≠ "atom" ∧ q ≠ "pbase" ∧ q ≠ "arm" ∧ q ≠ "epsuffix" ∧ q ≠ "erange" ∧ q ≠ "range_clause" ∧
        q ≠ "ensures_clause" ∧ q ≠ "call" := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    have normal : clauseProductions.contains q = false := by
      have ok : ∀ y ∈ ["param_list","param","result_binding","rtype"], clauseProductions.contains y = false := by decide
      exact ok q hq
    have out : q ∉ clauseProductions := by simpa using normal
    simp [emit, rewrite, plain, out, Out.join, List.map_flatMap,List.flatMap_map]
    rfl

theorem leaf (m : Option Mode) (fuel : Nat) {t : Tok}
    (h : t.shape = .lower ∨ t.shape = .punct) : emit m fuel (.leaf t) = [token t] := by
  cases m with
  | none => rfl
  | some m =>
    rcases h with h | h <;>
      simp [emit, rewrite, leafOut, literalParts, h] <;> split <;> rfl

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

theorem rhs {q : String} {ks : List Tree} (sh : Shapes (.ref q) [.node q ks])
    {e : Ebnf} (is : rhsIs q e = true) : Shapes e ks := by
  obtain ⟨p,l,h,hp,hs⟩ := inv_ref sh
  cases h
  rw [← rhs_of is hp]
  exact hs

theorem fixed {t : Tok} {s : String} {sh : Shape}
    (v : Valid (.leaf t)) (ok : satisfies t (.fixed s) = true)
    (formed : (match formSegment 0 (bytesOf s) with
      | Except.ok [u] => u.shape == sh
      | _ => false) = true) (plain : s.toList.head? ≠ some '@') :
    token t = (sh,s) := by
  have e : t.text = s := eq_of_beq ok
  exact Prod.ext (DescribeProof.RootTypes.readable_text formed plain (v t List.mem_cons_self) e) e

private theorem pieces (m : Option Mode) (fuel : Nat) (ks : List Tree)
    (v : ∀ n ∈ ks, Valid n)
    (kids : ∀ n ∈ ks, Kid [.fixed "&", .fixed "[", .fixed "]"] ["type","rtype"] n) :
    Clear (ks.flatMap (emit m (fuel+1))) := by
  intro w hw
  obtain ⟨n,hn,hw⟩ := List.mem_flatMap.mp hw
  have valid := v n hn
  rcases kids n hn with ⟨t,y,rfl,hy,ok⟩ | ⟨q,l,rfl,hq,der⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl <;>
      have e := fixed (sh := .punct) valid ok (by decide +kernel) (by decide) <;>
      rw [leaf m _ (.inr (congrArg Prod.fst e)), e] at hw <;>
      cases List.mem_singleton.mp hw <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact typeClear m _ valid der w hw
    have ty := rhs der (e := .ref "type") (by decide +kernel)
    obtain ⟨_,ts,rfl,_,_⟩ := inv_ref ty
    rw [node m _ (by decide), List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
    exact typeClear m _ (under valid List.mem_cons_self) ty w hw

def byRecord (w : Where) (n : Tree) : Option String :=
  ((readParam .header w n).1).map Modules.Param.name

def byTree (n : Tree) : Option String := (firstLeaf? n.kids).map Tok.text

theorem binding (m : Option Mode) (w : Where) (fuel : Nat) {q : String} {ks : List Tree}
    (hq : q = "param" ∨ q = "result_binding") (v : Valid (.node q ks)) (sh : Shapes (.ref q) [.node q ks]) :
    byRecord w (.node q ks) = byTree (.node q ks) ∧
    Gives (emit m (fuel+2) (.node q ks)) (((byTree (.node q ks)).toList).map some) := by
  have start : ∃ x c rest, ks = .leaf x :: .leaf c :: rest ∧ satisfies x .ident = true ∧
      satisfies c (.fixed ":") = true ∧
      ∀ n ∈ rest, Kid [.fixed "&", .fixed "[", .fixed "]"] ["type","rtype"] n := by
    have shape : ∃ e, Shapes (.seq [.term .ident, k ":", e]) ks ∧
        (∀ y ∈ termsE e, y ∈ [Terminal.fixed "&", .fixed "[", .fixed "]"]) ∧
        (∀ q ∈ refsE e, q ∈ ["type","rtype"]) := by
      rcases hq with rfl | rfl
      · exact ⟨.alt [r "type", .seq [k "&", .alt [r "type", .seq [k "[", r "type", k "]"]]]],
          rhs sh (by decide +kernel), by decide, by decide⟩
      · exact ⟨r "rtype", rhs sh (by decide +kernel), by decide, by decide⟩
    obtain ⟨e,h,a,b⟩ := shape
    obtain ⟨x,l,rfl,hx,h⟩ := seq_term h
    obtain ⟨c,l,rfl,hc,h⟩ := seq_term h
    exact ⟨x,c,l,rfl,hx,hc,fun n hn => (kid_of h n hn).mono (by simpa [termsE,termsL] using a) (by simpa [refsE,refsL] using b)⟩
  obtain ⟨x,c,l,rfl,hx,hc,ks⟩ := start
  have vx := under v List.mem_cons_self
  have vc := under v (List.mem_cons_of_mem _ List.mem_cons_self)
  have eq := fixed (sh := .punct) vc hc (by decide +kernel) (by decide)
  obtain ⟨lo, quietX⟩ := ident (vx x List.mem_cons_self) hx
  constructor
  · have found : leaf? (.node q (.leaf x :: .leaf c :: l)) .ident = some x := by
      simp [leaf?, leaves, Tree.kids, hx]
    unfold byRecord
    simp only [readParam, found]
    rfl
  · have inside : q ∈ ["param_list","param","result_binding","rtype"] := by
      rcases hq with rfl | rfl <;> decide
    rw [node m _ inside, List.flatMap_cons, List.flatMap_cons, leaf m _ (.inl lo),
      leaf m _ (.inr (congrArg Prod.fst eq)), eq]
    have rest := pieces m fuel l (fun n hn => under v (by simp [hn])) ks
    have qx : quiet (visible (token x)) = true := by unfold token; rw [lo]; exact quietX
    have result := (pair qx).join (skip rest)
    unfold token at result
    rw [lo] at result
    unfold token
    rw [lo]
    exact result

def bindings (q : String) (ks : List Tree) := ks.filter (·.prod == q)

theorem sequence (m : Option Mode) (w : Where) (fuel : Nat) {q : String}
    (hq : q = "param" ∨ q = "result_binding") (ks : List Tree)
    (v : ∀ n ∈ ks, Valid n) (sh : ∀ n ∈ ks, Kid [.fixed "(", .fixed ",", .fixed ")"] [q] n) :
    (bindings q ks).filterMap (byRecord w) = (bindings q ks).filterMap byTree ∧
    Gives (ks.flatMap (emit m (fuel+2))) (((bindings q ks).filterMap byTree).map some) := by
  induction ks with
  | nil => exact ⟨rfl, skip (by simp [Clear])⟩
  | cons n ks ih =>
    obtain ⟨eq,scan⟩ := ih (fun k hk => v k (List.mem_cons_of_mem _ hk))
      (fun k hk => sh k (List.mem_cons_of_mem _ hk))
    have valid := v n List.mem_cons_self
    rcases sh n List.mem_cons_self with ⟨t,y,rfl,hy,ok⟩ | ⟨p,l,rfl,member,der⟩
    · have ne : "" ≠ q := by rcases hq with rfl | rfl <;> decide
      have free : Clear (emit m (fuel+2) (.leaf t)) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl <;>
          have e := fixed (sh := .punct) valid ok (by decide +kernel) (by decide) <;>
          rw [leaf m _ (.inr (congrArg Prod.fst e)), e] <;> intro a ha <;>
          cases List.mem_singleton.mp ha <;> rfl
      have same : bindings q (.leaf t :: ks) = bindings q ks := by simp [bindings,Tree.prod,ne]
      rw [same,List.flatMap_cons]
      exact ⟨eq, (skip free).join scan⟩
    · have ep : p = q := List.mem_singleton.mp member
      subst p
      obtain ⟨name,first⟩ := binding m w fuel hq valid der
      have same : bindings q (.node q l :: ks) = .node q l :: bindings q ks := by simp [bindings,Tree.prod]
      rw [same,List.flatMap_cons,List.filterMap_cons,List.filterMap_cons,name,eq]
      refine ⟨rfl,?_⟩
      have all := first.join scan
      cases e : byTree (.node q l) <;> rw [e] at all <;> exact all

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

def inside (m : Option Mode) (fuel : Nat) (n : Tree) : List Word :=
  match m with
  | none => n.tokens.map token
  | some e => (rewrite e.setting fuel {clause := true} n).toks.map token

private theorem effect (m : Option Mode) (fuel : Nat) {ks : List Tree}
    (sh : Shapes (.ref "effect") [.node "effect" ks]) (v : Valid (.node "effect" ks)) :
    ∀ tail prev, marks (inside m (fuel+1) (.node "effect" ks) ++ tail) prev = [] := by
  have start : ∃ t rest, ks = .leaf t :: rest ∧
      (token t = (.lower, "reads") ∨ token t = (.lower, "writes")) := by
    have h := rhs sh (e := .alt [.seq [k "reads", k "(", r "effect_path", k ")"],
      .seq [k "writes", k "(", r "effect_path", k ")"]]) (by decide +kernel)
    obtain ⟨e,he,h⟩ := inv_alt h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> obtain ⟨t,l,rfl,ok,_⟩ := seq_term h <;> refine ⟨t,l,rfl,?_⟩
    · exact .inl (fixed (under v List.mem_cons_self) ok (by decide +kernel) (by decide))
    · exact .inr (fixed (under v List.mem_cons_self) ok (by decide +kernel) (by decide))
  obtain ⟨t,l,rfl,ok⟩ := start
  have lo : t.shape = .lower := by rcases ok with h | h <;> exact congrArg Prod.fst h
  have head : ∃ rest, inside m (fuel+1) (.node "effect" (.leaf t :: l)) = token t :: rest := by
    cases m with
    | none => exact ⟨_,rfl⟩
    | some m =>
      have out : leafOut m.setting t = {toks := [t]} := by
        simp [leafOut, literalParts, lo] <;> split <;> rfl
      simp [inside, rewrite, Out.join, out]
  obtain ⟨rest,h⟩ := head
  rw [h]
  rcases ok with ok | ok <;> rw [ok] <;> intros <;> rfl

theorem stop (m : Option Mode) (fuel : Nat) {ks : List Tree}
    (sh : Shapes (.ref "effects") [.node "effects" ks]) (v : Valid (.node "effects" ks)) :
    ∀ tail prev, marks (emit m (fuel+2) (.node "effects" ks) ++ tail) prev = [] := by
  have h := rhs sh (e := .alt [k "pure", .seq [r "effect", .star (.seq [k ",", r "effect"])]]) (by decide +kernel)
  obtain ⟨e,he,h⟩ := inv_alt h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨t,rfl,ok⟩ := inv_term h
    have eq := fixed (sh := .lower) (under v List.mem_cons_self) ok (by decide +kernel) (by decide)
    have lo : t.shape = .lower := congrArg Prod.fst eq
    have head : emit m (fuel+2) (.node "effects" [.leaf t]) = [token t] := by
      cases m with
      | none => rfl
      | some m =>
        have out : leafOut m.setting t = {toks := [t]} := by
          simp [leafOut, literalParts, lo] <;> split <;> rfl
        simp [emit,rewrite,Out.join,out]
    rw [head,eq]
    intros; rfl
  · obtain ⟨a,l,rfl,ha,_⟩ := inv_seqCons h
    obtain ⟨_,es,rfl,_,_⟩ := inv_ref ha
    have head : ∃ rest, emit m (fuel+2) (.node "effects" (.node "effect" es :: l)) =
        inside m (fuel+1) (.node "effect" es) ++ rest := by
      cases m with
      | none => rw [emit,inside, Tree.tokens, Tree.tokensList,List.map_append]; exact ⟨_,rfl⟩
      | some m =>
        change ∃ rest, ((rewrite m.setting (fuel+1) {clause := true} (.node "effect" es)).toks ++
          (Out.join (l.map (rewrite m.setting (fuel+1) {clause := true}))).toks).map token = _ ++ rest
        rw [List.map_append]
        exact ⟨_,rfl⟩
    obtain ⟨rest,eq⟩ := head
    intro tail prev
    rw [List.singleton_append,eq,List.append_assoc]
    exact effect m fuel ha (under v List.mem_cons_self) _ _

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

def params (ks : List Tree) : List Tree :=
  match ks.find? (·.prod == "param_list") with
  | some pl => bindings "param" pl.kids
  | none => []

def paramShape := Ebnf.opt (r "param_list")

def resultShape := Ebnf.alt [r "result_binding",
  .seq [k "(", r "result_binding", .plus (.seq [k ",", r "result_binding"]), k ")"]]

theorem paramList (m : Option Mode) (w : Where) (fuel : Nat) {ks : List Tree}
    (v : ∀ n ∈ ks, Valid n) (sh : Shapes paramShape ks) :
    (params ks).filterMap (byRecord w) = (params ks).filterMap byTree ∧
    Gives (ks.flatMap (emit m (fuel+3))) (((params ks).filterMap byTree).map some) := by
  rcases inv_opt sh with rfl | h
  · exact ⟨rfl,skip (by simp [Clear])⟩
  obtain ⟨p,l,rfl,hp,hs⟩ := inv_ref h
  have valid := v _ List.mem_cons_self
  have kids := rhs (.ref hp hs) (e := .seq [r "param", .star (.seq [k ",", r "param"])]) (by decide +kernel)
  have all := sequence m w fuel (q := "param") (.inl rfl) l (fun _ hk => under valid hk)
    (fun n hn => (kid_of kids n hn).mono (by decide) (by decide))
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,node m _ (by decide)]
  exact all

theorem resultList (m : Option Mode) (w : Where) (fuel : Nat) {ks : List Tree}
    (v : ∀ n ∈ ks, Valid n) (sh : Shapes resultShape ks) :
    (bindings "result_binding" ks).filterMap (byRecord w) = (bindings "result_binding" ks).filterMap byTree ∧
    Gives (ks.flatMap (emit m (fuel+3))) (((bindings "result_binding" ks).filterMap byTree).map some) :=
  sequence m w (fuel+1) (.inr rfl) ks v (fun n hn => (kid_of sh n hn).mono (by decide) (by decide))

def afterShape := Ebnf.seq [.opt (.alt [k "waits", k "repeatable"]), .opt (r "contract_block"),
  .alt [k ";", r "doc", .seq [k "{", .opt (r "doc"), .star (r "stmt"), k "}"]]]

def genShape := Ebnf.opt (r "generics")

def bodyShape := Ebnf.seq [.term (.fixed "fn"), .term .ident, genShape, k "(", paramShape, k ")", k "->",
  resultShape, r "effects", .opt (.alt [k "waits", k "repeatable"]), .opt (r "contract_block"),
  .alt [k ";", r "doc", .seq [k "{", .opt (r "doc"), .star (r "stmt"), k "}"]]]

theorem openFn {ks : List Tree} (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) :
    ∃ a b gs l ps r' arrowTok rs es tail,
      ks = .leaf a :: .leaf b :: (gs ++ .leaf l :: (ps ++ .leaf r' :: .leaf arrowTok ::
        (rs ++ .node "effects" es :: tail))) ∧
      satisfies a (.fixed "fn") = true ∧ satisfies b .ident = true ∧ Shapes genShape gs ∧
      satisfies l (.fixed "(") = true ∧ Shapes paramShape ps ∧ satisfies r' (.fixed ")") = true ∧
      satisfies arrowTok (.fixed "->") = true ∧ Shapes resultShape rs ∧
      Shapes (.ref "effects") [.node "effects" es] ∧ Shapes afterShape tail := by
  have shape := rhs h (e := bodyShape) (by decide +kernel)
  obtain ⟨a,_,rfl,ha,h⟩ := seq_term shape
  obtain ⟨b,_,rfl,hb,h⟩ := seq_term h
  obtain ⟨gs,_,rfl,hg,h⟩ := inv_seqCons h
  obtain ⟨l,_,rfl,hl,h⟩ := seq_term h
  obtain ⟨ps,_,rfl,hp,h⟩ := inv_seqCons h
  obtain ⟨r',_,rfl,hr,h⟩ := seq_term h
  obtain ⟨arr,_,rfl,ha',h⟩ := seq_term h
  obtain ⟨rs,_,rfl,hs,h⟩ := inv_seqCons h
  obtain ⟨es,tail,rfl,he,ht⟩ := inv_seqCons h
  obtain ⟨_,es,rfl,_,_⟩ := inv_ref he
  exact ⟨a,b,gs,l,ps,r',arr,rs,es,tail,rfl,ha,hb,hg,hl,hp,hr,ha',hs,he,ht⟩

theorem excludes {ks : List Tree} {e : Ebnf} (sh : Shapes e ks) {q : String}
    (n : q ≠ "") (no : q ∉ refsE e) : ∀ k ∈ ks, k.prod ≠ q := by
  intro k hk
  rcases kid_of sh k hk with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,mem,_⟩
  · exact Ne.symm n
  · exact fun eq => no (eq ▸ mem)

theorem nos {ks : List Tree} {e : Ebnf} (sh : Shapes e ks) {q : String}
    (n : q ≠ "") (no : q ∉ refsE e) :
    ks.find? (·.prod == q) = none ∧ ks.filter (·.prod == q) = [] ∧ ks.filter (·.prod != q) = ks := by
  have h := excludes sh n no
  exact ⟨List.find?_eq_none.mpr (by simpa using h),List.filter_eq_nil_iff.mpr (by simpa using h),
    List.filter_eq_self.mpr (by simpa using h)⟩

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

def stream (m : Option Mode) (n : Tree) : List Word :=
  match m with
  | none => (n.tokens.map token).drop 2
  | some e => ((named e.setting n .ident (.lower,"")).toks.map token).drop 2

theorem namedStream (m : Mode) (a b : Tok) (ks : List Tree) (name : String)
    (ha : satisfies a (.fixed "fn") = true) (hb : satisfies b .ident = true) :
    let n := Tree.node "fn_decl" (.leaf a :: .leaf b :: ks)
    ((named m.setting n .ident (.lower,name)).toks.map token).drop 2 =
      (ks.filter (·.prod != "generics")).flatMap (emit (some m) (steps n)) := by
  intro n
  have no : satisfies a .ident = false := by
    have e : a.text = "fn" := eq_of_beq ha
    have kw : reservedWords.contains "fn" = true := by decide +kernel
    simp only [satisfies,e,kw,Bool.not_true,Bool.and_false]
  simp only [n,named,Tree.kids,List.takeWhile_cons,no,hb,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,
    m.inst]
  change (((ks.filter (fun k : Tree => k.prod != "generics")).map
    (rewrite m.setting (steps n) {})).flatMap Out.toks).map token = _
  rw [List.map_flatMap,List.flatMap_map]
  rfl

theorem rawStream (a b : Tok) (ks : List Tree) (fuel : Nat) :
    stream none (.node "fn_decl" (.leaf a :: .leaf b :: ks)) = ks.flatMap (emit none fuel) := by
  simp [stream, Tree.tokens,flatten,List.map_flatMap]
  rfl

private theorem openParen {l : Tok} (vl : Valid (.leaf l)) (hl : satisfies l (.fixed "(") = true)
    (m : Option Mode) (fuel : Nat) : emit m fuel (.leaf l) = [(.punct,"(")] := by
  have e := fixed (sh := .punct) vl hl (by decide +kernel) (by decide)
  rw [leaf m _ (.inr (congrArg Prod.fst e)), e]

theorem words {a b l : Tok} {gs rest : List Tree}
    (ha : satisfies a (.fixed "fn") = true) (hb : satisfies b .ident = true)
    (hg : Shapes genShape gs) (hl : satisfies l (.fixed "(") = true) (vl : Valid (.leaf l))
    (keep : rest.filter (·.prod != "generics") = rest)
    (m : Option Mode) :
    let n := Tree.node "fn_decl" (.leaf a :: .leaf b :: (gs ++ .leaf l :: rest))
    (m = none → (stream m n).head? = some (.punct,"(")) →
    stream m n = (.punct,"(") :: rest.flatMap (emit m (steps n)) := by
  intro n start
  cases m with
  | some m =>
    have gen : gs.filter (·.prod != "generics") = [] := by
      rcases inv_opt hg with rfl | h
      · rfl
      obtain ⟨_,_,rfl,_,_⟩ := inv_ref h
      rfl
    have eq : (gs ++ .leaf l :: rest).filter (·.prod != "generics") = .leaf l :: rest := by
      rw [List.filter_append,gen,List.nil_append,List.filter_cons,keep]
      rfl
    rw [stream,namedStream m a b _ _ ha hb,eq,List.flatMap_cons,openParen vl hl]
    rfl
  | none =>
    have st := start rfl
    change stream none (.node "fn_decl" (.leaf a :: .leaf b :: _)) = _
    rw [rawStream _ _ _ (steps n),List.flatMap_append,List.flatMap_cons,openParen vl hl]
    rcases inv_opt hg with rfl | h
    · rfl
    obtain ⟨p,ks,rfl,hp,hs⟩ := inv_ref h
    have shape := rhs (.ref hp hs) (e := .seq [k "<", r "gparam", .star (.seq [k ",", r "gparam"]), k ">"]) (by decide +kernel)
    obtain ⟨t,tail,rfl,ht,_⟩ := seq_term shape
    have bad : some (token t) = some (Shape.punct,"(") := st
    have lt : t.text = "<" := eq_of_beq ht
    have e : t.text = "(" := congrArg Prod.snd (Option.some.inj bad)
    rw [lt] at e
    contradiction

def fields (w : Where) (n : Tree) :=
  let sig := (readSignature .header w {} n).1
  (sig.params.map Modules.Param.name, sig.results.map Modules.Param.name)

theorem projections (w : Where) (n : Tree) :
    fields w n = ((params n.kids).filterMap (byRecord w),
      (bindings "result_binding" n.kids).filterMap (byRecord w)) := by
  change (((((n.kids.find? (·.prod == "param_list")).map (children · "param")).getD []).filterMap
    (fun k => (readParam .header w k).1)).map Modules.Param.name,
    ((bindings "result_binding" n.kids).filterMap (fun k => (readParam .header w k).1)).map Modules.Param.name) = _
  rw [List.map_filterMap,List.map_filterMap]
  unfold params
  cases n.kids.find? (·.prod == "param_list") <;> rfl

end Kernel.ReadProgram.Declarations.Header

namespace Kernel.ReadProgram.Declarations.Header
open DeliveryProof ReadRecords Ebnf

/-- The words of a header give its binding names, whatever `cut` leaves of the
contract block. -/
theorem analyzeCut (m : Option Mode) (w : Where) {ks : List Tree} (cut : Tree → Tree)
    (same : ∀ k : Tree, k.prod ≠ "contract_block" → cut k = k) (keeps : ∀ k : Tree, (cut k).prod = k.prod)
    (v : Valid (.node "fn_decl" ks)) (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) :
    (m = none → (stream m (.node "fn_decl" (ks.map cut))).head? = some (.punct,"(")) →
    (stream m (.node "fn_decl" (ks.map cut))).head? = some (.punct,"(") ∧
    fields w (.node "fn_decl" ks) = ((Kernel.readFn (.node "fn_decl" ks)).params,(Kernel.readFn (.node "fn_decl" ks)).results) ∧
    marks (stream m (.node "fn_decl" (ks.map cut))) "" =
      (Kernel.readFn (.node "fn_decl" ks)).params.map some ++ none :: (Kernel.readFn (.node "fn_decl" ks)).results.map some := by
  obtain ⟨a,b,gs,l,ps,rt,arr,rs,es,tail,rfl,ha,hb,hg,hl,hp,hr,har,hs,he,ht⟩ := openFn h
  have plain : ∀ {es : List Tree} {e : Ebnf}, Shapes e es → "contract_block" ∉ refsE e → es.map cut = es :=
    fun sh no => (List.map_congr_left (g := id) fun k hk => same k (excludes sh (by decide) no k hk)).trans (List.map_id _)
  have one : ∀ t : Tok, cut (.leaf t) = .leaf t := fun t => same _ (by change "" ≠ "contract_block"; decide)
  have row : cut (.node "effects" es) = .node "effects" es := same _ (by change "effects" ≠ "contract_block"; decide)
  have whole : (.leaf a :: .leaf b :: (gs ++ .leaf l :: (ps ++ .leaf rt :: .leaf arr ::
      (rs ++ .node "effects" es :: tail)))).map cut = .leaf a :: .leaf b :: (gs ++ .leaf l :: (ps ++ .leaf rt ::
        .leaf arr :: (rs ++ .node "effects" es :: tail.map cut))) := by
    simp only [List.map_cons, List.map_append, one, row, plain hg (by decide), plain hp (by decide), plain hs (by decide)]
  rw [whole]
  intro start
  let n := Tree.node "fn_decl" (.leaf a :: .leaf b :: (gs ++ .leaf l :: (ps ++ .leaf rt :: .leaf arr ::
    (rs ++ .node "effects" es :: tail))))
  let c := Tree.node "fn_decl" (.leaf a :: .leaf b :: (gs ++ .leaf l :: (ps ++ .leaf rt :: .leaf arr ::
    (rs ++ .node "effects" es :: tail.map cut))))
  have gp := nos hg (q := "param_list") (by decide) (by decide)
  have rp := nos hs (q := "param_list") (by decide) (by decide)
  have tp := nos ht (q := "param_list") (by decide) (by decide)
  have pp : params n.kids = params ps := by
    unfold params
    simp only [n,Tree.kids,List.find?_append,List.find?_cons]
    rw [gp.1,rp.1,tp.1]
    simp [Tree.prod]
  have gr := nos hg (q := "result_binding") (by decide) (by decide)
  have pr := nos hp (q := "result_binding") (by decide) (by decide)
  have tr := nos ht (q := "result_binding") (by decide) (by decide)
  have rr : bindings "result_binding" n.kids = bindings "result_binding" rs := by
    simp only [n,bindings,Tree.kids,List.filter_append,List.filter_cons]
    rw [gr.2.1,pr.2.1,tr.2.1]
    simp [Tree.prod]
  have pg := nos hp (q := "generics") (by decide) (by decide)
  have rg := nos hs (q := "generics") (by decide) (by decide)
  have tg : (tail.map cut).filter (·.prod != "generics") = tail.map cut :=
    List.filter_eq_self.mpr fun k hk => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      rw [keeps]
      simpa using excludes ht (q := "generics") (by decide) (by decide) x hx
  have keep : (ps ++ .leaf rt :: .leaf arr :: (rs ++ .node "effects" es :: tail.map cut)).filter
      (·.prod != "generics") = ps ++ .leaf rt :: .leaf arr :: (rs ++ .node "effects" es :: tail.map cut) := by
    simp only [List.filter_append,List.filter_cons]
    rw [pg.2.2,rg.2.2,tg]
    simp [Tree.prod]
  have vl : Valid (.leaf l) := under v (by simp)
  have vr : Valid (.leaf rt) := under v (by simp)
  have va : Valid (.leaf arr) := under v (by simp)
  have ve : Valid (.node "effects" es) := under v (by simp)
  have input := words ha hb hg hl vl keep m start
  have enough : ∃ fuel, steps c = fuel + 3 := by
    have pos : c.size ≥ 1 := by unfold c; rw [Tree.size]; omega
    exact ⟨steps c - 3, by unfold steps; omega⟩
  obtain ⟨fuel,hf⟩ := enough
  change stream m c = _ :: List.flatMap (emit m (steps c)) _ at input
  rw [hf] at input
  obtain ⟨pq,pScan⟩ := paramList m w fuel (fun k hk => under v (by simp [hk])) hp
  obtain ⟨rq,rScan⟩ := resultList m w fuel (fun k hk => under v (by simp [hk])) hs
  have rtWord := fixed (sh := .punct) vr hr (by decide +kernel) (by decide)
  have arWord := fixed (sh := .punct) va har (by decide +kernel) (by decide)
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_cons,List.flatMap_append,List.flatMap_cons,
    leaf m _ (.inr (congrArg Prod.fst rtWord)),leaf m _ (.inr (congrArg Prod.fst arWord)),rtWord,arWord] at input
  refine ⟨by change (stream m c).head? = _; rw [input]; rfl, ?_, ?_⟩
  · rw [projections]
    change _ = ((params n.kids).filterMap byTree,(bindings "result_binding" n.kids).filterMap byTree)
    rw [pp,rr,pq,rq]
  · change marks (stream m c) "" = ((params n.kids).filterMap byTree).map some ++
      none :: ((bindings "result_binding" n.kids).filterMap byTree).map some
    rw [pp,rr,input]
    have close : Gives [(.punct,")")] [] := skip (by intro x hx; cases List.mem_singleton.mp hx; rfl)
    have end_ := stop m (fuel+1) he ve ((tail.map cut).flatMap (emit m (fuel+3)))
    exact pScan _ _ (close _ _ (arrow _ _ (rScan _ _ end_) ) ) "(" |>.trans (by simp)

theorem analyze (m : Option Mode) (w : Where) {ks : List Tree}
    (v : Valid (.node "fn_decl" ks)) (h : Shapes (.ref "fn_decl") [.node "fn_decl" ks]) :
    let n := Tree.node "fn_decl" ks
    (m = none → (stream m n).head? = some (.punct,"(")) →
    (stream m n).head? = some (.punct,"(") ∧
    fields w n = ((Kernel.readFn n).params,(Kernel.readFn n).results) ∧
    marks (stream m n) "" = (Kernel.readFn n).params.map some ++ none :: (Kernel.readFn n).results.map some := by
  have whole := analyzeCut m w id (fun _ _ => rfl) (fun _ => rfl) v h
  rw [List.map_id] at whole
  exact whole

end Kernel.ReadProgram.Declarations.Header
