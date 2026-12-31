module

public import Whitefoot.StateProof.Header.Physical

/-! # Root placement and the plain target of a summary (REF-1, STATE-5) -/

@[expose] public section


namespace Kernel.HeaderPaths
open StateProof StateProof.HeaderSummary

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {w : SValuation}
  {act : ActId} {t : RefTarget} {x : Held} {ty : σ.Ty} {p : Place} {r : SRoot}

/-- Placement facts from the prefix of the activation. The parameter's
entry copy stays put even when the parameter itself is rebound. -/
def Placed (st : State σ) (a : ArrivalAt σ) (w : SValuation) (act : ActId)
    (root : String) : SRoot → Prop
  | .binding y => a.place root = some (Place.binding act y)
  | .constant c => st.formal? root = none ∧ a.place root = some ⟨.constant c, []⟩
  | .state y => ∃ o ks, a.place root = some ⟨.state o, []⟩ ∧
      a.store.root? (.binding act y) = some (.ref ⟨.state o, []⟩ ks)
  | .refParam y => ∀ d, st.formal? root = some d →
      a.store.root? (.binding act (entryName y)) = contentIn (evalAll σ w st) d.capture

theorem startOf (law : StateLaws σ) (cover : CoversUnder σ st a w)
    (matchRoot : r.isRootOf st t.root = true) (placed : Placed st a w act t.root r)
    (hp : w.place t.root = some p) {ver : String} (hr : st.rootVer t.root = some ver)
    {parent : Held} (par : parentIn (evalAll σ w st) (st.projectionOf t.root) p = some parent) :
    ∃ z ks, rootSel a.store act r = some z ∧ parent = z.capture ks ∧
      (∀ q, z = .one q → p = q) := by
  rw [cover.2.1] at hp
  have direct : st.formal? t.root = none → rootSel a.store act r = some (.one p) →
      ∃ z ks, rootSel a.store act r = some z ∧ parent = z.capture ks ∧
        (∀ q, z = .one q → p = q) := by
    intro hf atRoot
    have proj : st.projectionOf t.root = none := by simp [State.projectionOf, hf]
    rw [proj] at par
    exact ⟨.one p, [], atRoot, (Option.some.inj par).symm, fun _ h => Sel.one.inj h⟩
  cases r with
  | binding y =>
    simp only [SRoot.isRootOf, Bool.and_eq_true, Option.isNone_iff_eq_none] at matchRoot
    apply direct matchRoot.1.1.2
    rw [Option.some.inj (hp.symm.trans placed)]
    rfl
  | constant c =>
    apply direct placed.1
    rw [Option.some.inj (hp.symm.trans placed.2)]
    rfl
  | state y =>
    simp only [SRoot.isRootOf, Bool.and_eq_true, Option.isNone_iff_eq_none] at matchRoot
    obtain ⟨o, ks, loc, held⟩ := placed
    apply direct matchRoot.2
    rw [Option.some.inj (hp.symm.trans loc), rootSel, held]
  | refParam y =>
    obtain ⟨d, hd⟩ : ∃ d, st.formal? t.root = some d := by
      cases hf : st.formal? t.root with
      | some d => exact ⟨d, rfl⟩
      | none => simp [SRoot.isRootOf, hf] at matchRoot
    obtain ⟨p', hp', agree⟩ := cover.2.2.2.1 (t.root, ver) (mem_of_lookup _ hr)
    have eq : p = p' := Option.some.inj (hp.symm.trans hp')
    subst p'
    have got := versionOf_of_agreement law agree
    unfold VersionOf at got
    rw [hd] at got
    obtain ⟨held, _, hc, _, typed, _⟩ := got
    rw [rootSel, placed d hd, hc]
    rw [projection_of_formal hd] at par
    cases held with
    | owned => contradiction
    | ref q ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨mode, rfl⟩, _⟩ := typed
      rw [Option.isNone_iff_eq_none.mp mode] at par
      exact ⟨.one p, [], rfl, (Option.some.inj par).symm, fun _ h => Sel.one.inj h⟩
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      simp only [typed.1.1.1.1, ite_true, parentIn, hc, Option.some.injEq] at par
      exact ⟨.elems b es, ks, rfl, par.symm, fun _ h => by contradiction⟩

theorem plainSource (plain : t.capture = .plain) (hat : targetAt σ st w a.store t x ty = true) :
    ∃ p ver u parent q, w.place t.root = some p ∧ st.rootVer t.root = some ver ∧
      st.tyOf ver = some u ∧ parentIn (evalAll σ w st) (st.projectionOf t.root) p = some parent ∧
      selectedPlace σ a.store (contentIndex (evalAll σ w st)) u parent t.path = some q := by
  obtain ⟨p, ver, u, hp, hr, _, ht, src⟩ :=
    sourceAt_of_targetAt (v' := w) (memo := evalAll σ w st) hat (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  cases x with
  | owned => exact src.elim
  | ref q ks =>
    rcases src with ⟨_, _, par, hh, sel⟩ | ⟨saved, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, cap, _⟩
    · exact ⟨p, ver, u, par, q, hp, hr, ht, hh, sel⟩
    · rw [plain] at saved; cases saved
    · exact absurd plain hn
    · rw [plain] at cap; cases cap
  | range =>
    obtain ⟨run, _⟩ := src
    rw [plain] at run
    cases run

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T}
  {rt : Root → Option T} {path : RPlace T} {heads : Nat → Option String}

/-- Only typing of the bases at the state path's actual start is needed. -/
def FitsRoot (tc : TypeCells T) (own : σ.Ty → Option T) (rt : Root → Option T)
    (st : State σ) (a : ArrivalAt σ) (w : SValuation) (act : ActId) (r : SRoot) (t : RefTarget) : Prop :=
  ∀ z u, rootSel a.store act r = some z → st.versionType t.root [] = some u →
    StartBases σ tc own a.store rt (contentIndex (evalAll σ w st)) u t.path z

theorem describe (law : StateLaws σ) (slots : Slots σ tc own) (cover : CoversUnder σ st a w)
    (matchRoot : path.root.isRootOf st t.root = true) (placed : Placed st a w act t.root path.root)
    (fit : FitsRoot tc own rt st a w act path.root t)
    {u : σ.Ty} (ht : st.versionType t.root [] = some u) (sp : Spine σ tc own u t.path path.steps)
    (plain : t.capture = .plain) (hat : targetAt σ st w a.store t x ty = true)
    (names : ∀ e ∈ (path.steps.flatMap StepR.syms).zip t.path.subscripts, identityIn heads st e.1 = some e.2) :
    DescribesTarget tc heads st w a.store act t (.path path) ∧
      ∀ rest, (Loc.path path).knownTyped tc (identityVal heads st w rest) a.store rt act = true := by
  obtain ⟨p, ver, base, parent, q, hp, hr, hb, par, found⟩ := plainSource (a := a) plain hat
  obtain ⟨ver', hv, hu⟩ := version_of_type ht
  obtain rfl := Option.some.inj (hr.symm.trans hv)
  obtain rfl := Option.some.inj (hu.symm.trans hb)
  obtain ⟨z, ks, root, rfl, one⟩ := startOf (t := t) law cover matchRoot placed hp hr par
  have walk := fun val (f : Follows (evalAll σ w st) val ((path.steps.flatMap StepR.syms).zip t.path.subscripts)) =>
    (sp.fromCapture slots f (fit z u root ht) found).checks (p := path) root
  refine ⟨⟨path, rfl, plain, names, ?_⟩, fun rest =>
    (walk _ (fun e he _ hz => Identities.identityVal_of (names e he) w rest hz)).2.2⟩
  intro val follows q' stored
  obtain ⟨p', ver', u', par', hp', hr', hu', hpar, sel⟩ := stored
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain rfl := Option.some.inj (hu.symm.trans hu')
  have pe : parentIn (evalAll σ w st) (st.projectionOf t.root) p = some par' := by
    unfold parentIn
    cases h : st.projectionOf t.root <;> rw [h] at hpar <;> exact hpar
  obtain rfl := Option.some.inj (par.symm.trans pe)
  have eq : q' = q := by
    rcases sel with ⟨empty, rfl⟩ | selected
    · rw [empty] at found
      cases z with
      | elems => contradiction
      | one b => exact (one b rfl).trans (Option.some.inj found)
    · exact Option.some.inj (selected.symm.trans found)
  rw [eq]
  exact ⟨(walk val follows).1, (walk val follows).2.1⟩

end Kernel.HeaderPaths
