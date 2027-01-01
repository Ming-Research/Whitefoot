module

public import Whitefoot.SafetyProof.HostWriteReading
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.DescribeProof.WaysKept.Enters

/-! # Partial reading of host operands in the store left by a row -/

@[expose] public section

namespace Kernel.MemberEntry

/-- Evaluate just one operand, retaining the check of its passing mode. -/
def readHostAtom (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (store : Store)
    (p : String × PassMode) (atom : Tree) : Option Held :=
  let row : Row SourcePt := withAtom prm src act scope fuel atom fun v =>
    withPassed [p] [v] fun args => .finish (.call pt args [] pt)
  match execRow {} row store [] with
  | .ok _ _ (.call _ ((_, v) :: _) _ _) => some v
  | _ => none

private theorem atomMode {prm src pt act scope fuel store p atom v}
    (ok : readHostAtom prm src pt act scope fuel store p atom = some v) :
    v.targets.isSome = (p.2 != .owned) ∧ v.base.isSome = (p.2 == .rangeRef) := by
  let Q : Control SourcePt → Prop := fun ctl => match ctl with
    | .call _ ((_, h) :: _) _ _ =>
      h.targets.isSome = (p.2 != .owned) ∧ h.base.isSome = (p.2 == .rangeRef)
    | _ => False
  have good : RowFinishes Q (withAtom prm src act scope fuel atom fun h =>
      withPassed [p] [h] fun args => .finish (.call pt args [] pt)) := by
    apply RowFinishes.of_withAtom
    intro h
    obtain ⟨name, mode⟩ := p
    cases mode <;> cases h <;> first
      | exact .outside _
      | exact .finish _ ⟨rfl, rfl⟩
  unfold readHostAtom at ok
  dsimp only at ok
  split at ok
  · rename_i run
    cases ok
    exact own_execRow_finishes {} good run
  · contradiction

variable {σ : StateSetting}

def readHostEntries (sig : EntrySig σ) (t : CallTarget) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (scope : List (String × String)) (fuel : Nat) (store : Store)
    (args : List (Option String × Tree)) : List (RootEntry σ.toRelSetting) :=
  ((sig.params.zip t.params).zip args).filterMap fun (((x, ty, _), p), _, atom) =>
    (readHostAtom prm src pt act scope fuel store p atom).map fun v => ⟨x, .binding act x, v, ty⟩

private theorem zipSame {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (eq : xs.map f = ys.map g) :
    ∀ z ∈ xs.zip ys, f z.1 = g z.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨first, rest⟩ := List.cons.inj eq
      intro z mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact first
      · exact ih rest z tail

private theorem distinctParams {sig : EntrySig σ} (formed : sig.formed = true) :
    (sig.params.map Prod.fst).Nodup := by
  unfold EntrySig.formed at formed
  simp only [Bool.and_eq_true] at formed
  exact (List.nodup_append.1 (of_decide_eq_true formed.1.1.1.1.2)).1

private theorem keptKeys {A B C D : Type} (key : A → String) (name : D → String)
    (read : (A × B) × C → Option D)
    (keeps : ∀ p e, read p = some e → name e = key p.1.1)
    (ps : List A) (ts : List B) (args : List C) :
    ((((ps.zip ts).zip args).filterMap read).map name).Sublist (ps.map key) := by
  induction ps generalizing ts args with
  | nil => simp
  | cons p ps ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      cases args with
      | nil => simp
      | cons a args =>
        rw [List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons, List.map_cons]
        cases got : read ((p,t),a) with
        | none => exact .cons _ (ih ts args)
        | some e =>
          rw [List.map_cons, keeps _ _ got]
          exact .cons_cons _ (ih ts args)

/-- Use the same ordinal in the signature, machine parameters and source
arguments. Dropping an earlier operand does not shift this lookup. -/
theorem readHostAt {sig : EntrySig σ} {t : CallTarget} {prm src pt act scope fuel store}
    {args : List (Option String × Tree)} {k x ty flag p label atom v}
    (formed : sig.formed = true)
    (decl : sig.params[k]? = some (x, ty, flag))
    (param : t.params[k]? = some p)
    (arg : args[k]? = some (label, atom))
    (ok : readHostAtom prm src pt act scope fuel store p atom = some v) :
    (readHostEntries sig t prm src pt act scope fuel store args).find? (·.name == x) =
      some ⟨x, .binding act x, v, ty⟩ := by
  let e : RootEntry σ.toRelSetting := ⟨x, .binding act x, v, ty⟩
  have mem : e ∈ readHostEntries sig t prm src pt act scope fuel store args := by
    refine List.mem_filterMap.mpr ⟨(((x,ty,flag),p),label,atom), ?_, ?_⟩
    · exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_zip_eq_some.mpr ⟨decl,param⟩,arg⟩)
    · simp only [ok, Option.map_some, e]
  refine FormsProof.lookup_named (e := e) ((distinctParams formed).sublist ?_) mem
  unfold readHostEntries
  refine keptKeys _ _ _ ?_ _ _ _
  intro z entry got
  obtain ⟨⟨⟨y, u, b⟩, q⟩, l, a⟩ := z
  dsimp only at got
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp got
  rfl

/-- The reader can skip any failed operand. A surviving entry still has
the original name, type, reference flag and range flag. -/
theorem readHostLookups {sig : EntrySig σ} {t : CallTarget}
    (formed : sig.formed = true)
    (names : sig.params.map Prod.fst = t.params.map Prod.fst)
    (modes : sig.params.map (·.2.2) = t.params.map (·.2 != .owned))
    (ranges : ∀ p ∈ t.params, (sig.ranges.lookup p.1).isSome = (p.2 == .rangeRef))
    (prm src pt act scope fuel store args writes) :
    WriteLookups sig (readHostEntries sig t prm src pt act scope fuel store args) writes := by
  have unique := distinctParams formed
  intro x _ e found
  have name : e.name = x := by simpa using List.find?_some found
  subst x
  obtain ⟨⟨⟨⟨y, ty, flag⟩, p⟩, _, atom⟩, mem, got⟩ :=
    List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  have pair := (List.of_mem_zip mem).1
  have same : y = p.1 := zipSame names _ pair
  have mode : flag = (p.2 != .owned) := zipSame modes _ pair
  dsimp only at got
  obtain ⟨v, ok, rfl⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨ref, base⟩ := atomMode ok
  constructor
  · change sig.params.find? (·.1 == y) = some (y, ty, v.targets.isSome)
    rw [ref, ← mode]
    exact DescribeProof.WaysKept.find_param unique (List.of_mem_zip pair).1
  · change v.base.isSome = (sig.ranges.lookup y).isSome
    rw [same, ranges p (List.of_mem_zip pair).2, base]

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.readHostLookups
#print axioms Kernel.MemberEntry.readHostAt
