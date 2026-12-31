module

public import Whitefoot.RowOperands

/-! # Expression results and the kinds passed to continuations -/

@[expose] public section


namespace Kernel.RowProgress
variable {T P I : Type} [Journal T] {tc : TypeCells T} {act : ActId} {R : WalkState T → List Held → (I → Row P) → Prop}
  {Q : List Held → Prop} {before : Sofar Unit} {x : SourceTypes T} {prm : RowParams} {src : Source}

inductive Many (tc : TypeCells T) : List (Kind T) → List Held → Prop
  | nil : Many tc [] []
  | cons {a v as vs} : a.admits tc v → Many tc as vs → Many tc (a :: as) (v :: vs)

variable {as : List (Kind T)} {vs : List Held}

omit [Journal T] in
theorem Many.owned (h : Many tc as vs) {ts} (eq : Walk.valueTypes as = some ts) :
    ∃ vals, ownedAll vs = some vals ∧ allFit tc ts vals = true := by
  induction h generalizing ts with
  | nil => cases eq; exact ⟨[],rfl,rfl⟩
  | @cons a v as vs fit tail ih =>
    cases a <;> try cases eq
    obtain ⟨ty,small,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨vals,e,f⟩ := ih small
    obtain ⟨w,rfl,fw⟩ := Kind.admits_value fit
    exact ⟨w :: vals, by simp [ownedAll,e], by simp [allFit,fw,f]⟩

def parts {A : Type} (names : List (Option String)) (fields : List String) (xs : List A) :=
  fields.map fun f => ((names.zip xs).find? (·.1 == some f)).map (·.2)

omit [Journal T] in
theorem Many.fields (h : Many tc as vs) (names : List (Option String)) (fs : List String) :
    ((parts names fs as).any (·.isNone) = (parts names fs vs).any (·.isNone)) ∧
    Many tc ((parts names fs as).filterMap id) ((parts names fs vs).filterMap id) := by
  induction fs with
  | nil => exact ⟨rfl,.nil⟩
  | cons f fs ih =>
    have one : match ((names.zip as).find? (·.1 == some f)).map (·.2),
        ((names.zip vs).find? (·.1 == some f)).map (·.2) with
      | none, none => True
      | some a, some v => a.admits tc v
      | _, _ => False := by
        clear ih
        induction h generalizing names with
        | nil => simp
        | cons fit _ ih =>
          cases names with
          | nil => trivial
          | cons name names =>
            simp only [List.zip_cons_cons, List.find?_cons]
            by_cases c : (name == some f) = true <;> simp only [c]
            · exact fit
            · exact ih names
    unfold parts at *
    simp only [List.map_cons, List.any_cons, List.filterMap_cons, id_eq, ih.1]
    cases e : ((names.zip as).find? (·.1 == some f)).map (·.2) <;>
      cases d : ((names.zip vs).find? (·.1 == some f)).map (·.2) <;>
      rw [e,d] at one <;> first | exact ⟨rfl,ih.2⟩ | exact ⟨rfl,.cons one ih.2⟩ | contradiction

theorem operate (r : Rules tc act R) (sound : x.Sound tc prm src) (row : String) (args : List String)
    (h : Many tc as vs) :
    Gives R Q (Admits tc) (Walk.operate x row args as) (fun _ k =>
      match ownedAll vs with
      | some vals => fromResult (prm.operation row args vals) k
      | none => .outside "an operation on a reference") := by
  unfold Walk.operate
  split
  · rename_i ts e
    obtain ⟨vals,ev,fits⟩ := h.owned e
    simp only [ev,fromResult]
    split
    · rename_i t ht
      have op := sound.operation row args ts t vals ht fits
      cases eq : prm.operation row args vals <;> rw [eq] at op
      · exact Gives.halt r op
      · exact Gives.pure op
    · exact Gives.fault
  · exact Gives.wrong (by decide +kernel)

variable [DecidableEq T]

theorem atoms (r : Rules tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (here : Knows act before () Q) (scope : List (String × String)) (fuel : Nat) (args : List Tree) :
    Gives R Q (Many tc) (Walk.atoms x tc prm src scope before fuel args)
      (fun _ k => withAtoms prm src act scope fuel args k) := by
  induction args generalizing before Q with
  | nil => simp only [Walk.atoms]; exact Gives.pure .nil
  | cons a rest ih =>
    simp only [Walk.atoms]
    exact ((operands r sound law scope fuel).1 _ _ here a).bind fun _ _ fit =>
      (ih (by exact Knows.drop (here.and fun _ ran => ran))).bind fun _ _ tail => Gives.pure (.cons fit tail)

omit [DecidableEq T] in
theorem exchange (r : Rules tc act R) (h : Many tc as vs) :
    Gives R Q (Admits tc) (match (generalizing := false) as with
      | [.ref,.ref] => do Walk.skip; Walk.skip; Walk.literal x tc .unit
      | _ => .outside "the exchange takes two references")
      (fun _ k => match (generalizing := false) vs with
        | [.ref a _,.ref b _] => .exchange a b (k (.owned .unit))
        | _ => .outside "the exchange takes two references") := by
  split
  · cases h with
    | cons ha tail =>
      cases tail with
      | cons hb tail =>
        cases tail
        rename_i v w
        cases v <;> cases w <;> try contradiction
        simp only [Row.exchange]
        exact (Gives.skip r _).bind fun _ _ _ => (Gives.skip r _).bind fun _ _ _ =>
          Gives.write r _ _ (Gives.write r _ _ Gives.literal)
  · exact Gives.wrong (by decide +kernel)

theorem expr (r : Rules tc act R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (here : Knows act before () Q) (scope : List (String × String)) (fuel : Nat) (e : Tree) :
    Gives R Q (Admits tc) (Walk.expr x tc prm src scope before fuel e)
      (fun _ k => withExpr prm src act scope fuel e k) := by
  have many := atoms r sound law here scope fuel
  simp only [Walk.expr, withExpr]
  split <;> try simp only [*]
  · apply (many _).bind; intro _ _ h; exact operate r sound _ _ h
  · exact (operands r sound law scope fuel).1 _ _ here _
  · apply (many _).bind; intro _ _ h; exact operate r sound _ _ h
  · rename_i ck _
    split <;> try simp only [*]
    · apply (many _).bind; intro _ _ h; exact operate r sound _ _ h
    · rename_i tag fields resolved
      apply (many _).bind
      intro as vs h
      obtain ⟨missing,ordered⟩ := h.fields ((callArgs ck).map (·.1)) fields
      unfold parts at missing ordered
      rw [missing]
      split <;> try simp only [*]
      · exact Gives.stop r _ _
      · split
        · rename_i ts ty
          obtain ⟨vals,hv,fits⟩ := ordered.owned ty
          simp only [hv]
          split
          · rename_i t found
            split
            · rename_i shape
              exact Gives.pure ((law.construction _ _ _ _ _ resolved found shape).2 vals fits)
            · exact Gives.fault
          · exact Gives.fault
        · exact Gives.wrong (by decide +kernel)
    · apply (many _).bind; intro _ _ h; exact exchange (x := x) r h
    all_goals exact Gives.stop r _ _
  · exact Gives.stop r _ _

omit [DecidableEq T] in
theorem take (r : Rules tc act R) (p : Place) (copy : Option Bool) :
    Gives R Q (Admits tc) (Walk.takeOne copy) (fun _ k => takeOne p copy k) := by
  match copy with
  | some true => exact Gives.read r p
  | some false => exact Gives.consume r p
  | none => exact Gives.stop r _ "whether a held result's type has copy waits for part L3"

omit [DecidableEq T] in
theorem located {w : Walk T (Kind T)} {ev : Cps Held}
    (g : Gives R Q (Admits tc) w ev) (p : Option Place) :
    Gives R Q (fun a (v : Option Place × Held) => a.admits tc v.2) w
      (fun P k => ev P fun v => k (p,v)) :=
  g.rest (j := fun v _ k => k (p,v)) fun _ _ fit => Gives.pure fit

variable {code : SiteCode} {pt : SourcePt} {tape : Tape T}

theorem operand {S : WalkState T → List Held → (I → Row SourcePt) → Prop}
    (r : Rules tc act S) (sound : x.Sound tc code.base.params code.base.source)
    (law : RowTypeTables x tc code.base.params code.base.source) {s : WalkState T} {post : Kind T → WalkState T → Prop}
    (bound : Bounded post) (ok : Check (operandWalk x tc code pt) s post) (k : Option Place × Held → I → Row SourcePt)
    (cont : ∀ a t, post a t → ∀ v : Option Place × Held, a.admits tc v.2 → ∀ used, S t used (k v)) :
    S s [] (fun i => sourceOperand code pt act fun v => k v i) := by
  have go : ∀ {ev : Cps (Option Place × Held)},
      Gives S Fresh (fun a (v : Option Place × Held) => a.admits tc v.2) (operandWalk x tc code pt) ev →
      S s [] (fun i => ev SourcePt fun v => k v i) :=
    fun g => g bound ok k (fun a t yes v fit used _ => cont a t yes v fit used) [] rfl
  revert go
  simp only [operandWalk,sourceOperand]
  intro go
  split
  · rename_i eq
    simp only [eq] at go
    exact go (ev := fun _ k => k (none,.owned .unit)) (located Gives.literal none)
  · rename_i pt' pi eq
    simp only [eq] at go
    split
    · rename_i eq
      simp only [eq] at go
      exact go (ev := fun _ k => k (none,.owned .unit)) (located Gives.literal none)
    · rename_i isMatch e eq
      simp only [eq] at go
      split
      · rename_i phase
        simp only [phase,↓reduceIte] at go
        split
        · rename_i p eq
          simp only [eq] at go
          split
          · rename_i measured
            simp only [measured,↓reduceIte] at go
            exact go (ev := fun _ j => withExpr code.base.params code.base.source act pi.scope pi.fuel (dispatchedExpr e)
              fun h => j (none,h)) (located (expr r sound law Knows.start _ _ _) none)
          · rename_i measured
            simp only [measured,Bool.false_eq_true,↓reduceIte] at go
            exact go (ev := fun _ j => withPlace code.base.params code.base.source act pi.scope pi.fuel p
              fun q => .read q.place fun h => j (some q.place,h))
              (((operands r sound law _ _).2.1 _ _ Knows.start _).bind fun _ q _ =>
                located (Gives.read r q.place) (some q.place))
        · rename_i eq
          simp only [eq] at go
          exact go (ev := fun _ j => withExpr code.base.params code.base.source act pi.scope pi.fuel e
            fun h => j (none,h)) (located (expr r sound law Knows.start _ _ _) none)
      · rename_i phase
        simp only [phase,↓reduceIte] at go
        exact go (ev := fun _ j => takeOne (Place.binding act (hiddenName "result" pt'.pos))
          (resultCopy code.base.params code.base.source pt'.fn pi.stmt) fun h => j (none,h)) (located (take r _ _) none)

end Kernel.RowProgress
