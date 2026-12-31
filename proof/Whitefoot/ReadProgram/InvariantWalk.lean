module

public import Whitefoot.ReadProgram.InvariantConstruction

/-! Reconstruct the result of rewriting each subtree of a nominal
declaration. Clause context matters because a whole constant read in an
ordinary expression can be replaced by a literal. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof

def Complete (n : Tree) (o : Out) := o.unread = [] → Written n (o.toks.map canon)

def context (q : String) (a : Around) := if clauseProductions.contains q then {a with clause := true} else a

def Ready (q : String) (a : Around) := active q = true → (context q a).clause = true

theorem down {q : String} {ks : List Tree} {a b : Around} (hq : q ∈ group)
    (good : ReadRecords.Good (.node q ks)) (ready : Ready q a) (eq : b.clause = (context q a).clause)
    {x : Tree} (mem : x ∈ ks) (ne : x.prod ≠ "") : x.prod ∈ group ∧ Ready x.prod b := by
  obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids good.shapes
  rcases kid_of hs x mem with ⟨_,_,rfl,_⟩ | ⟨r,l,rfl,hx,_⟩
  · exact absurd rfl ne
  have h := edge hq hp hx
  refine ⟨h.1,?_⟩
  intro act
  rcases h.2.2.1 act with act | rfl
  · unfold context
    split
    · rfl
    · exact eq.trans (ready act)
  · rfl

def writeOwn (m : Nominal) (i : Nat) (a : Around) (x : Terminal) (f : Tok → Out) : Tree → Out
  | .leaf t => if satisfies t x then f t else leafOut m.e t
  | k => rewrite m.e i a k

theorem own {m : Nominal} {i : Nat} {a : Around} {q : String} {ks : List Tree}
    (hq : q ∈ group) (good : ReadRecords.Good (.node q ks)) (go : Descend m i a ks)
    (x : Terminal) (f : Tok → Out)
    (same : ∀ t, (writeOwn m i a x f (.leaf t)).toks.map canon = leafChange m q a t) :
    Complete (.node q ks) (Out.join (ks.map (writeOwn m i a x f))) := by
  intro clear
  have eq : (fun k => (writeOwn m i a x f k).toks.map canon) = render m i q a := by
    funext k
    cases k with
    | leaf => exact same _
    | node => rfl
  rw [join,eq]
  apply ordinary hq good
  intro k mem ne np
  apply go k mem ne np
  cases k with
  | leaf => exact absurd rfl ne
  | node => exact joined clear _ mem

theorem walk (m : Nominal) (i : Nat) (a : Around) {q : String} {ks : List Tree}
    (hq : q ∈ group) (good : ReadRecords.Good (.node q ks)) (path : q ≠ "type_path") (ready : Ready q a) :
    Complete (.node q ks) (rewrite m.e i a (.node q ks)) := by
  induction i generalizing a q ks with
  | zero => exact fun _ => sameRaw good.shapes
  | succ i ih =>
    let b := context q a
    have descend : ∀ z : Around, z.clause = b.clause → Descend m i z ks := by
      intro z ez k mem ne np
      obtain ⟨h,rd⟩ := down hq good ready ez mem ne
      cases k with
      | leaf => exact absurd rfl ne
      | node => exact ih z h (good.kid mem ne) np rd
    have go := descend b rfl
    have no : ∀ x ∈ group, x ≠ "arm" ∧ x ≠ "let_stmt" := by decide +kernel
    have arm := (no _ hq).1
    have let_ := (no _ hq).2
    have atom : (q == "atom" && !(context q a).clause) = false := by
      by_cases aq : q = "atom"
      · subst q; rw [ready (by decide)];rfl
      · simp [aq]
    rw [rewrite]
    simp only [← show context q a = (if clauseProductions.contains q then {a with clause := true} else a) from rfl,
      m.plain,Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,beq_eq_false_iff_ne.mpr path,
      beq_eq_false_iff_ne.mpr let_,beq_eq_false_iff_ne.mpr arm,Bool.or_false,atom,Bool.false_and]
    split
    · rename_i t
      have eq := eq_of_beq t
      subst q
      exact own hq good go .typeid (fun t => typeNameOut m.e [t]) (fun t => by
        simp [leafChange,writeOwn])
    rename_i t
    split
    · rename_i c
      have eq := eq_of_beq c
      subst q
      exact own hq good go .ident (valueOut m.e) (fun t => by simp [leafChange,writeOwn])
    rename_i c
    split
    · rename_i names
      split
      · exact fun _ => sameRaw good.shapes
      exact own hq good go .ident (constantOut m.e b (q == "pbase")) (fun u => by
        simp only [writeOwn,leafChange,names,Bool.true_and,
          Bool.eq_false_iff.mpr t,Bool.eq_false_iff.mpr c,Bool.false_and,Bool.false_eq_true,↓reduceIte])
    rename_i names
    have away : q ≠ "type" ∧ q ≠ "const" ∧ q ≠ "pbase" ∧ q ≠ "epsuffix" ∧ q ≠ "erange" := by
      simp only [beq_iff_eq,Bool.or_eq_true] at names t c
      grind
    split
    · exact plainJoin hq good (descend {b with bound := b.bound ++ clauseBinders (.node q ks)} rfl) away
    split
    · rename_i eq
      have h := eq_of_beq eq
      subst q
      split
      · rename_i c callee read found
        cases e : calleeOf m.e.scope none c with
        | none => exact fun _ => sameRaw good.shapes
        | some target =>
          cases target with
          | construct id v => exact constructCall good go found id v
          | op | prelude => exact plainJoin hq good go away
          | source | formal | member =>
            simp only [m.noCall]
            exact fun _ => sameRaw good.shapes
      · exact fun _ => sameRaw good.shapes
    · exact plainJoin hq good go away

end Kernel.ReadProgram.Declarations.Transfer
