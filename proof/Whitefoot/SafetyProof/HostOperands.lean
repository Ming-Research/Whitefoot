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
    {args : List (Option String × Tree)} {k : Nat} {x ty flag p label atom v}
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

/-- The saved copies appended by boundArgs never precede an ordinary
argument. The lookup uses its original ordinal even with a suffix. -/
private theorem passedAt {ps : List (String × PassMode)} {hs : List Held}
    {actual : List (String × Held)} {k : Nat} {x mode v}
    (pass : passArgs ps hs = .ok actual) (unique : (ps.map Prod.fst).Nodup)
    (param : ps[k]? = some (x, mode)) (value : hs[k]? = some v)
    (suffix : List (String × Held)) : (actual ++ suffix).lookup x = some v := by
  induction ps generalizing hs actual k with
  | nil => simp at param
  | cons p ps ih =>
    obtain ⟨y, m⟩ := p
    cases hs with
    | nil => cases pass
    | cons h hs =>
      rw [passArgs] at pass
      cases tail : passArgs ps hs with
      | error => rw [tail] at pass; cases pass
      | ok rest =>
        rw [tail] at pass
        have eq : actual = (y,h) :: rest := by
          cases m <;> cases h <;> cases pass <;> rfl
        rw [eq, List.cons_append, List.lookup_cons]
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at param value
          cases param
          cases value
          simp
        | succ k =>
          rw [List.getElem?_cons_succ] at param value
          obtain ⟨apart, later⟩ := List.nodup_cons.mp unique
          have ne : x ≠ y := by
            intro same
            subst y
            exact apart (List.mem_map.mpr ⟨_, List.mem_of_getElem? param, rfl⟩)
          rw [beq_eq_false_iff_ne.mpr ne]
          exact ih tail later param value

/-- A read at each written ordinal suffices. Neither a second complete
HostPassed nor a separate equality of flattened writes is required. -/
theorem targetsOfReadAtoms {R : Reader} {program : SourceProgram} {Q : Type}
    {mk : SourcePt → List Passed → Q} {t : CallTarget} {hs : List Held} {dst : Place} {resume : Q}
    {reach : StrandReach} {store after : Store} {before events : List RowEvent}
    {fn names args waits dest writes next params targets sig ty written d}
    {prm src pt act scope fuel} {atoms : List (Option String × Tree)}
    (agrees : DeclarationAgrees R program t sig ty written d)
    (kind : t.kind = .host fn names false)
    (run : execRow reach (enterTarget mk t hs dst (some resume)) store before =
      .ok after events (.host fn args waits dest writes next))
    (passed : HostPassed (R.setting program) sig args writes params targets)
    (read : ∀ x ∈ names, ∀ (k : Nat) u, sig.params[k]? = some (x,u,true) →
      ∃ mode label atom v, t.params[k]? = some (x,mode) ∧ atoms[k]? = some (label,atom) ∧
        hs[k]? = some v ∧ readHostAtom prm src pt act scope fuel after (x,mode) atom = some v)
    (shape : names.Pairwise fun x _ => (sig.ranges.lookup x).isSome = false) :
    hostTargets? (R.setting program) (readHostEntries sig t prm src pt act scope fuel after atoms)
      names = some targets := by
  have order := (agrees.host fn names false kind).2.2.1
  rw [← agrees.name] at order
  subst names
  refine targetsAtHost kind run passed
    (readHostLookups agrees.formed agrees.params.1 agrees.modes agrees.ranges _ _ _ _ _ _ _ _ _) ?_ shape
  intro actual pass x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  rw [agrees.name] at hw
  obtain ⟨⟨x, u, flag⟩, mem, eq, ref⟩ := DescribeProof.HostCalls.written_parameters agrees w hw
  change x = w.1 at eq
  change flag = true at ref
  subst x flag
  obtain ⟨k, decl⟩ := List.mem_iff_getElem?.mp mem
  rw [← agrees.name] at hw
  obtain ⟨mode, label, atom, v, param, arg, value, ok⟩ :=
    read w.1 (List.mem_map_of_mem hw) k u decl
  have pair : ((w.1,u,true),(w.1,mode)) ∈ sig.params.zip t.params :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨decl,param⟩)
  have isRef : true = (mode != .owned) := zipSame agrees.modes _ pair
  refine ⟨_, readHostAt agrees.formed decl param arg ok, (atomMode ok).1.trans isRef.symm, ?_⟩
  have unique := distinctParams agrees.formed
  rw [agrees.params.1] at unique
  exact passedAt pass unique param value _

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.readHostLookups
#print axioms Kernel.MemberEntry.readHostAt
#print axioms Kernel.MemberEntry.targetsOfReadAtoms
