module

public import Whitefoot.DescribeProof.ReferentVersions.BindingOperands
public import Whitefoot.DescribeProof.HeldReferences.Acts

/-! # Operands read or formed on one edge

A read can reuse a value node. Its version and the name returned by
the read then have the same content and alternatives, in either direction.
No validity after the rest of the argument list is required. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs ClauseReads
  DescribeProof.HeldReferences DescribeProof.ReferencesSelect

variable {σ : StateSetting} {S T : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {name root ref : String} {path : SPath} {act : Act σ} {made : List String}

def OperandName (S : State σ) (u : SValuation) (x : String) : Prop :=
  S.has x = true ∧ ∀ t ty, S.tyOf x = some t → σ.referent t = some ty →
    S.placesKnown x = true → OperandAt S u x

def PlainBindings (S : State σ) : Prop :=
  ∀ r ver n old y, (r, ver) ∈ S.roots → S.node? ver = some n →
    n.kind ≠ .ver (.write old [] (.value y))

theorem OperandName.move (was : OperandName S u name) (wf : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (known : T.known = S.known)
    (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : ∀ r d, S.formal? r = some d → w.place r = u.place r) :
    OperandName T w name := by
  obtain ⟨n, mem, eq⟩ := node_of_has was.1
  refine ⟨eq ▸ has_of_mem (sub n mem), ?_⟩
  intro t ty typed refers places
  rw [tyOf_cases wf.wellFormed wt.wellFormed sub (.inl was.1)] at typed
  rw [known_in wf.wellFormed wt.wellFormed sub was.1] at places
  exact (was.2 t ty typed refers places).move wf wf wt (fun _ h => h) sub rfl known keeps took place was.1

theorem BindingOperands.read (was : BindingOperands S u) (laws : StateLaws σ) (wf : WF S)
    (formed : (Act.read name root path : Act σ).formedIn S = true)
    (output : ActOutput S (.read name root path) u w) (took : w.took = u.took)
    (place : w.place = u.place) :
    let T := S.perform (.read name root path)
    OperandName T w (T.canon name) := by
  obtain ⟨has, source⟩ := read_source_version laws wf.wellFormed formed output
  obtain ⟨q, wt⟩ := perform_quiet laws wf _ formed rfl
  refine ⟨has.1, ?_⟩
  intro t ty typed refers known h content
  obtain ⟨ver, hr, old, type, places, targets⟩ := source h t ty content typed refers known
  have hv := has_of_isVer (root_isVer wf hr)
  have before := was root ver t ty (mem_of_lookup _ hr) type refers places
  have after := before.move wf wf wt (fun _ h => h) q.adds.nodes rfl q.known output.1 took
    (fun _ _ _ => congrFun place _) hv
  dsimp only
  rw [targets]
  exact after h ((content_kept wf.wellFormed wt.wellFormed q.adds.nodes output.1 hv).trans old)

theorem BindingOperands.divided (was : BindingOperands S u) (laws : StateLaws σ) (wf : WF S)
    (plain : PlainBindings S) (temps : ∀ x ∈ made, OperandName S u x)
    (kept : ActKept S made act) (divides : ref ∈ act.divides)
    (reads : S.readsVal ref = true) (known : S.placesKnown ref = true)
    (isRef : ((S.tyOf (S.canon ref)).bind σ.referent).isSome = true) :
    OperandAt S u (S.canon ref) := by
  obtain ⟨ty, eq⟩ := Option.isSome_iff_exists.mp isRef
  obtain ⟨t, typed, refers⟩ := Option.bind_eq_some_iff.mp eq
  have places : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ (canon_of_has wf.wellFormed (has_of_isVal reads))]
    exact known
  rcases kept.divides ref divides isRef with held | mem
  · obtain ⟨⟨r, ver⟩, mem⟩ := List.exists_mem_of_ne_nil _ held
    obtain ⟨root, targets, same, types⟩ := holder_link_of_plain laws wf.wellFormed plain mem
    intro h content
    dsimp only
    rw [targets]
    apply was r ver t ty root (types.symm.trans typed) refers (same.symm.trans places) h
    rcases (holder_kind mem).2 with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
    · obtain ⟨among, named⟩ := node?_mem node
      rw [← named] at content
      have value := val_content wf.wellFormed among kind content
      unfold nodeContent at value
      rw [kind] at value
      exact value
    · obtain ⟨among, named⟩ := node?_mem node
      have value := node_content wf.wellFormed u among
      unfold evalNode nodeContent at value
      rw [kind] at value
      rw [← named]
      exact value.trans content
    · exact absurd kind (plain r ver n old _ root node)
  · exact (temps _ mem).2 t ty typed refers places

theorem OperandName.created (wt : WF T) (new : T.has name = true ∧ ChosenOperand T w name) :
    OperandName T w (T.canon name) := by
  rw [canon_of_has wt.wellFormed new.1]
  exact ⟨new.1, fun _ _ _ _ _ => new.2.atName⟩

theorem BindingOperands.makes (was : BindingOperands S u) (laws : StateLaws σ) (wf : WF S)
    (parameters : PlainParameters S) (plain : PlainBindings S)
    (temps : ∀ x ∈ made, OperandName S u x) (kept : ActKept S made act)
    (formed : act.formedIn S = true) (cover : CoversUnder σ S a u)
    (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (took : w.took = u.took) (place : w.place = u.place)
    (makes : act.makesReference? = some name) :
    OperandName (S.perform act) w ((S.perform act).canon name) := by
  have wt := (perform_addsWF laws wf act formed).2
  cases act <;> cases makes
  case read => exact was.read laws wf formed output took place
  case form => exact OperandName.created wt (ChosenOperand.form laws wf formed cover output took place)
  case formRange =>
    exact OperandName.created wt (ChosenOperand.formRange laws wf formed cover taken output took place parameters)
  case refPart =>
    exact OperandName.created wt (ChosenOperand.refPart laws wf formed cover taken output took place
      (was.divided laws wf plain temps kept List.mem_cons_self))
  case entries =>
    exact OperandName.created wt (ChosenOperand.entries laws wf formed cover taken output took place
      (was.divided laws wf plain temps kept List.mem_cons_self))
  case slice =>
    exact OperandName.created wt (ChosenOperand.slice laws wf formed cover taken output took place
      (was.divided laws wf plain temps kept List.mem_cons_self))

end Kernel.ReferentVersions
