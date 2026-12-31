module

public import Whitefoot.DescribeProof.Expressions.InstanceStarts

/-!
# What a supplied or host call retains of its operands (#2154)

The check of the modes leaves the operands in declaration order. A supplied
entry gets the bindings and their entry copies. A host gets the owned values
in order, and a returning host also gets the places its writes select.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments

def hostValues (args : List (String × Held)) : List Owned :=
  (args.map (·.2)).filterMap fun h => match h with
    | .owned v => some v
    | _ => none

def hostPlaces (t : CallTarget) (args : List (String × Held)) (writes : List String) : List Place :=
  writes.flatMap fun x => (((boundArgs t.referenceParams args).lookup x).bind (·.targets)).getD []

inductive TargetEnd (t : CallTarget) (args : List (String × Held)) : Control SourcePt → Prop
  | supplied {entry dest next} (kind : t.kind = .supplied entry) :
      TargetEnd t args (.call entry (boundArgs t.referenceParams args) [dest] next)
  | host {fn writes dest next} (kind : t.kind = .host fn writes false) :
      TargetEnd t args (.host fn (hostValues args) t.waits dest (hostPlaces t args writes) next)
  | ends {fn writes dest status} (kind : t.kind = .host fn writes true)
      (one : hostValues args = [status]) :
      TargetEnd t args (.endExecution fn (hostValues args) (.owned status) (some dest))

def TargetPassed (t : CallTarget) (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  passArgs t.params (args.map (·.2)) = .ok args ∧ TargetEnd t args c

private theorem zip_parts (args : List (String × Held)) :
    (args.map (·.1)).zip (args.map (·.2)) = args := by
  induction args with
  | nil => rfl
  | cons a as ih => cases a; simp only [List.map_cons, List.zip_cons_cons, ih]

/-- Choose the continuation only on the lists the walk actually produces. -/
def finishTarget (t : CallTarget) (dest : Place) (resume : Option SourcePt)
    (args : List (String × Held)) : Row SourcePt :=
  if args.map (·.1) = t.params.map (·.1) then
    enterTarget (fun q _ => q) t (args.map (·.2)) dest resume
  else .outside whyNormalExit

theorem finish_target {R : Reader} {src : SourceProgram} {r : StrandReach}
    (t : CallTarget) (dest : Place) (resume : Option SourcePt) (args : List (String × Held))
    (u : Store) (acc : List RowEvent) :
    FormsProof.Does r (fun v events c => v = u ∧ events = acc ∧ TargetPassed t args c)
      (R.SiteReached src) (finishTarget t dest resume args) u acc := by
  unfold finishTarget
  split
  · rename_i names
    unfold enterTarget withPassed
    have pairs := passed_pairs t.params (args.map (·.2))
    cases passed : passArgs t.params (args.map (·.2)) with
    | error why =>
      rw [passed] at pairs
      exact FormsProof.does_outside fun owner => absurd owner pairs
    | ok bindings =>
      rw [passed] at pairs
      change bindings = (t.params.map (·.1)).zip (args.map (·.2)) at pairs
      rw [← names, zip_parts] at pairs
      subst bindings
      cases resume with
      | none => exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart
      | some next =>
        cases kind : t.kind with
        | supplied entry => exact FormsProof.does_finish ⟨rfl, rfl, passed, .supplied kind⟩
        | host fn writes ends =>
          cases ends with
          | false => exact FormsProof.does_finish ⟨rfl, rfl, passed, .host kind⟩
          | true =>
            simp only [↓reduceIte]
            split
            · rename_i status one
              exact FormsProof.does_finish ⟨rfl, rfl, passed, .ends kind one⟩
            · exact FormsProof.does_outside fun owner => absurd owner (by decide +kernel)
  · exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart

/-- With one operand for each parameter, the pairs carry the entire walk. -/
theorem target_walk {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}
    {fuel : Nat} {t : CallTarget} {ts : List Tree} {dest : Place} {resume : Option SourcePt}
    (count : ts.length = t.params.length) :
    targetRow (fun q _ => q) prm source act names fuel t ts dest resume =
      withArgs prm source act names fuel ((t.params.map (·.1)).zip ts) (finishTarget t dest resume) := by
  unfold targetRow withArgs
  rw [List.map_snd_zip (by simp [count]), List.map_fst_zip (by simp [count])]
  apply atoms_continue
  intro hs len
  simp only [finishTarget, List.map_fst_zip (by simp [len, count] : (t.params.map (·.1)).length ≤ hs.length),
    List.map_snd_zip (by simp [len, count] : hs.length ≤ (t.params.map (·.1)).length), ↓reduceIte]

/-- The copies added for entry never shadow the binding for a write. -/
private theorem selected_binding {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} (extra : List (String × Held)) (x : String)
    (names : params.map (·.name) = args.map (·.1)) (held : params.map (·.held) = args.map (·.2))
    (mem : x ∈ args.map (·.1)) :
    (((args ++ extra).lookup x).bind (·.targets)).getD [] = selectedBy params x := by
  induction params generalizing args with
  | nil => cases args with
    | nil => cases mem
    | cons => cases names
  | cons e es ih =>
    cases args with
    | nil => cases names
    | cons a rest =>
      obtain ⟨key, h⟩ := a
      obtain ⟨head, tail⟩ := List.cons.inj names
      obtain ⟨value, more⟩ := List.cons.inj held
      change e.name = key at head
      change e.held = h at value
      by_cases same : key = x
      · rw [List.cons_append, List.lookup_cons]
        simp [selectedBy, head, same, value]
      · have there : x ∈ rest.map (·.1) := (List.mem_cons.1 mem).resolve_left (Ne.symm same)
        rw [List.cons_append, List.lookup_cons]
        have miss : (x == key) = false := by simpa using Ne.symm same
        rw [miss]
        simpa [selectedBy, head, same] using ih tail more there

/-- Both the owned subsequence and the host's written places are in
declaration order. A range contributes its targets in capture order. -/
theorem host_delivery {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} {t : CallTarget}
    (names : params.map (·.name) = args.map (·.1)) (once : (params.map (·.name)).Nodup)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args)
    (order : args.map (·.1) = t.params.map (·.1))
    (writes : List (String × RowRegion)) (rows : ∀ w ∈ writes, w.1 ∈ t.referenceParams) :
    HostValuesAgree params (hostValues args) ∧
      hostPlaces t args (writes.map (·.1)) = writes.flatMap (fun w => selectedBy params w.1) := by
  have held := ordered_values names once passed
  constructor
  · unfold HostValuesAgree hostValues
    rw [← held, List.filterMap_map]
    rfl
  · induction writes with
    | nil => rfl
    | cons w ws ih =>
      have mem : w.1 ∈ args.map (·.1) := by
        rw [order]
        obtain ⟨p, hp, eq⟩ := List.mem_map.1 (rows w List.mem_cons_self)
        exact List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, eq⟩
      unfold hostPlaces boundArgs
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, selected_binding _ _ names held mem]
      exact congrArg (_ ++ ·) (ih fun y hy => rows y (List.mem_cons_of_mem _ hy))

end Kernel.DescribeProof.CallTaken
