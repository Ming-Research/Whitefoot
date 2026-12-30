import Whitefoot.RowOperands

/-! # Expression results and the kinds passed to continuations -/

namespace Kernel.RowProgress
variable {T P I : Type} [Journal T] {tc : TypeCells T} {R : WalkState T → (I → Row P) → Prop}
  {x : SourceTypes T} {prm : RowParams} {src : Source}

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

theorem skip {s : WalkState T} {post : Unit → WalkState T → Prop} (h : Check Walk.skip s post) :
    ∃ a t, s.rest = a :: t ∧ a ≠ some .keyByte ∧ post () (advance s t) := by
  obtain ⟨rest,off,sites⟩ := s
  match rest with
  | [] | some .keyByte :: _ => cases show TypeWalkEnd.fault = .stops from h.1
  | none :: _ | some (.value _) :: _ | some .ref :: _ | some (.run _) :: _ =>
    exact ⟨_,_,rfl,by simp,h⟩

theorem operate (r : Rules tc R) (sound : x.Sound tc prm src) (row : String) (args : List String)
    (h : Many tc as vs) :
    Gives R (Admits tc) (Walk.operate x row args as) (fun k =>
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
      · exact fun _ _ _ _ _ _ => r.outside _ _ op
      · exact fun _ _ _ h _ cont => cont _ _ h (.owned _) op
    · exact fun _ _ _ h => (untyped _ _ h).elim
  · exact fun _ _ _ h => absurd (by decide +kernel) ((outside ..).mp h).1

variable [DecidableEq T]

theorem atoms (r : Rules tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (args : List Tree) :
    Gives R (Many tc) (Walk.atoms x tc prm src scope fuel args) (withAtoms prm src act scope fuel args) := by
  induction args with
  | nil => simp only [Walk.atoms]; exact Gives.pure .nil
  | cons a rest ih =>
    simp only [Walk.atoms]
    exact ((operands r sound law act scope fuel).1 a).bind fun _ _ fit =>
      ih.bind fun _ _ tail => Gives.pure (.cons fit tail)

omit [DecidableEq T] in
theorem exchange (r : Rules tc R) (h : Many tc as vs) :
    Gives R (Admits tc) (match (generalizing := false) as with
      | [.ref,.ref] => do Walk.skip; Walk.skip; Walk.literal x tc .unit
      | _ => .outside "the exchange takes two references")
      (fun k => match (generalizing := false) vs with
        | [.ref a _,.ref b _] => .exchange a b (k (.owned .unit))
        | _ => .outside "the exchange takes two references") := by
  intro s post bound ok k cont
  split at ok
  · cases h with
    | cons ha tail =>
      cases tail with
      | cons hb tail =>
        cases tail
        rename_i v w
        cases v <;> cases w <;> try contradiction
        simp only [bind] at ok
        obtain ⟨a,t,e,ne,h⟩ := skip ok
        obtain ⟨b,u,d,nb,g⟩ := skip h
        obtain ⟨rest,o,ss⟩ := s
        change rest = _ at e
        change t = _ at d
        subst rest t
        simp only [Row.exchange]
        apply r.read _ _ _ _ _ _ ne
        intro _ _
        apply r.read _ _ _ _ _ _ nb
        intro _ _
        apply r.write
        apply r.write
        exact Gives.literal bound g k cont
  · exact absurd (by decide +kernel) ((outside ..).mp ok).1

theorem expr (r : Rules tc R) (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (e : Tree) :
    Gives R (Admits tc) (Walk.expr x tc prm src scope fuel e) (withExpr prm src act scope fuel e) := by
  have many := atoms r sound law act scope fuel
  change Gives _ _ _ (fun k => withExpr _ _ _ _ _ _ k)
  simp only [Walk.expr, withExpr]
  split <;> try simp only [*]
  · apply (many _).bind; intro _ _ h; exact operate r sound _ _ h
  · exact (operands r sound law act scope fuel).1 _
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
            · exact fun _ _ _ h => (untyped _ _ h).elim
          · exact fun _ _ _ h => (untyped _ _ h).elim
        · exact fun _ _ _ h => absurd (by decide +kernel) ((outside ..).mp h).1
    · apply (many _).bind; intro _ _ h; exact exchange (x := x) r h
    all_goals exact Gives.stop r _ _
  · exact Gives.stop r _ _

omit [DecidableEq T] in
theorem take (r : Rules tc R) (p : Place) (copy : Option Bool) :
    Gives R (Admits tc) (Walk.takeOne copy) (takeOne p copy) := by
  match copy with
  | some true => exact Gives.read r p
  | some false => exact Gives.consume r p
  | none => exact Gives.stop r _ "whether a held result's type has copy waits for part L3"

omit [DecidableEq T] in
theorem located {w : Walk T (Kind T)} {ev : (Held → Row P) → Row P}
    (g : Gives R (Admits tc) w ev) (p : Option Place) :
    Gives R (fun a (v : Option Place × Held) => a.admits tc v.2) w
      (fun k => ev fun v => k (p,v)) :=
  fun _ _ bound h k cont => g bound h (fun v => k (p,v)) fun a t ok v fit => cont a t ok (p,v) fit

variable {code : SiteCode} {pt : SourcePt} {act : ActId} {tape : Tape T}

theorem operand {S : WalkState T → (I → Row SourcePt) → Prop}
    (r : Rules tc S) (sound : x.Sound tc code.base.params code.base.source)
    (law : RowTypeTables x tc code.base.params code.base.source) :
    Gives S (fun a (v : Option Place × Held) => a.admits tc v.2) (operandWalk x tc code pt)
      (sourceOperand code pt act) := by
  change Gives _ _ _ (fun k => sourceOperand _ _ _ k)
  simp only [operandWalk,sourceOperand]
  split <;> try simp only [*]
  · exact located Gives.literal none
  · split <;> try simp only [*]
    · exact located Gives.literal none
    · split <;> try simp only [*]
      · split <;> try simp only [*]
        · split <;> try simp only [*]
          · exact located (expr r sound law act _ _ _) none
          · apply ((operands r sound law act _ _).2.1 _).bind
            intro _ q _
            exact located (Gives.read r q.place) (some q.place)
        · exact located (expr r sound law act _ _ _) none
      · exact located (take r _ _) none

end Kernel.RowProgress

