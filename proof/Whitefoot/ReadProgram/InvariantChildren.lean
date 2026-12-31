module

public import Whitefoot.ReadProgram.InvariantConstants

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof

theorem edge {q x : String} {p : Production} (hq : q ∈ group)
    (hp : production? q = some p) (hx : x ∈ refsE p.rhs) :
    x ∈ group ∧ (live.contains q = true → live.contains x = true ∨ x = "callee" ∨ x = "targs") ∧
      (active x = true → active q = true ∨ x = "contract_block") ∧
      (x = "type_path" → q = "type" ∨ q = "gparam") := by
  have h := List.all_eq_true.mp (onRhs_of (closure q hq) hp) x hx
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq,
    bne_iff_ne,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨g,l⟩,a⟩,p⟩ := h
  refine ⟨g,?_,?_,?_⟩
  · intro h
    simp [List.contains_iff_mem.mp h] at l
    simpa [or_assoc] using l
  · intro h
    simp [h] at a
    exact a
  · intro h
    simpa [h] using p

theorem keyed {q x : String} {l : List Tree} {ts : List Tok}
    (edge : live.contains q = true → live.contains x = true ∨ x = "callee" ∨ x = "targs")
    (w : Written (.node x l) ts) :
    ∃ u : Tree, ts = u.tokens ∧ Shapes (.ref x) [u] ∧ key q (.node x l) = key q u := by
  obtain ⟨u,e,s,eq⟩ := w
  refine ⟨u,e,s,?_⟩
  obtain ⟨_,ys,hu,_,_⟩ := inv_ref s
  have ueq : u = Tree.node x ys := List.singleton_inj.mp hu
  subst u
  unfold key
  split
  · rename_i h
    rwa [opaqueMark (edge h),opaqueMark (edge h)] at eq
  · rfl

theorem ordinary {m : Nominal} {i : Nat} {a : Around} {q : String} {ks : List Tree}
    (hq : q ∈ group) (good : ReadRecords.Good (.node q ks)) (kids : BuiltKids (feed m i a) q ks) :
    Written (.node q ks) (ks.flatMap (render m i q a)) := by
  obtain ⟨p,hp,hs⟩ := ReadTrees.shapes_kids good.shapes
  by_cases c : q = "const"
  · subst q; exact constant kids good.shapes
  by_cases t : ∃ n ∈ ks, n.prod = "type_path"
  · exact pathParent kids good.shapes ((edge hq hp (usesPath hs t)).2.2.2 rfl) t
  have rep := replace hs (render m i q a) (key q)
  have terms : ∀ t x, Tree.leaf t ∈ ks → x ∈ termsE p.rhs → satisfies t x = true →
      ∃ u, render m i q a (.leaf t) = [u] ∧ satisfies u x = true ∧ key q (.leaf t) = key q (.leaf u) :=
    fun _ _ mem term sat => terminalOut m a hp c term (good.tokens _ (ReadTrees.tokens_kid mem (by simp [Tree.tokens]))) sat
  obtain ⟨ys,e,s,eq⟩ := rep terms (fun x l mem hx _ => keyed (edge hq hp hx).2.1
    (kids _ mem (by
      have no : "" ∉ group := by decide +kernel
      exact fun h => no ((show x = "" from h) ▸ (edge hq hp hx).1))
      (fun h => t ⟨_,mem,h⟩)))
  exact finishNode hp rfl e s eq

def Descend (m : Nominal) (i : Nat) (a : Around) (ks : List Tree) :=
  ∀ n ∈ ks, n.prod ≠ "" → n.prod ≠ "type_path" →
    (rewrite m.e i a n).unread = [] → Written n (feed m i a n)

theorem joined {f : Tree → Out} {ks : List Tree} (h : (Out.join (ks.map f)).unread = []) :
    ∀ k ∈ ks, (f k).unread = [] :=
  fun k mem => List.flatMap_eq_nil_iff.mp h _ (List.mem_map.mpr ⟨k,mem,rfl⟩)

theorem childGroup {m : Nominal} {i : Nat} {a : Around} {ks : List Tree}
    (go : Descend m i a ks) (clear : (Out.join (ks.map (rewrite m.e i a))).unread = [])
    (q : String) : BuiltKids (feed m i a) q ks :=
  fun n mem ne np => go n mem ne np (joined clear n mem)

theorem plainJoin {m : Nominal} {i : Nat} {a : Around} {q : String} {ks : List Tree}
    (hq : q ∈ group) (good : ReadRecords.Good (.node q ks)) (go : Descend m i a ks)
    (away : q ≠ "type" ∧ q ≠ "const" ∧ q ≠ "pbase" ∧ q ≠ "epsuffix" ∧ q ≠ "erange")
    (clear : (Out.join (ks.map (rewrite m.e i a))).unread = []) :
    Written (.node q ks) ((Out.join (ks.map (rewrite m.e i a))).toks.map canon) := by
  rw [join]
  have eq : (fun k => (rewrite m.e i a k).toks.map canon) = render m i q a := by
    funext k
    rcases away with ⟨h,j,l,r,s⟩
    cases k <;> simp [render,feed,rewrite,leafChange,h,j,l,r,s]
  rw [eq]
  exact ordinary hq good (childGroup go clear q)

end Kernel.ReadProgram.Declarations.Transfer
