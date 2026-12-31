module

public import Whitefoot.FormedRows.Expressions

/-! # Arguments and entries selected by a call -/

@[expose] public section


namespace Kernel.FormedRows

variable {fuel : Nat} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}
  {scope : List (String × String)} {e : Tree} {g : SourceFn} {as : List (String × Tree)}
  {args : List Tree} {t : CallTarget} {caller : String} {marker : Option String}

structure SourceCall (src : Source) (fuel : Nat) (g : SourceFn) (as : List (String × Tree)) : Prop where
  found : src.fn? g.name = some g
  atoms : Atoms fuel (as.map (·.2))

private theorem source_call {ck : List Tree} (shape : CallShape fuel ck) {name : String}
    (found : src.fn? name = some g) :
    SourceCall src fuel g (((callArgs ck).zip g.params).map fun ((n, a), p) => (n.getD p, a)) := by
  unfold Source.fn? at found
  have hit := List.find?_some found
  have same : g.name = name := eq_of_beq hit
  refine ⟨by rw [same]; exact found, ?_⟩
  intro a mem
  obtain ⟨_, pair, rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨⟨n, arg⟩, p⟩, hit, rfl⟩ := List.mem_map.mp pair
  exact shape.args arg (List.mem_map.mpr ⟨_, (List.of_mem_zip hit).1, rfl⟩)

theorem Expression.call_shape (h : Expression fuel e) {ck : List Tree}
    (kids : e.kids = [.node "call" ck]) : CallShape fuel ck := by
  cases h with
  | call call => cases kids; exact call
  | _ => simp [Tree.kids] at kids

theorem Expression.call_of (h : Expression fuel e) (found : callOf prm src e = some (g, as)) :
    SourceCall src fuel g as := by
  unfold callOf at found
  split at found
  · next ck kids =>
    split at found
    · cases found
    split at found
    · obtain ⟨f, hf, eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      exact source_call (h.call_shape kids) hf
    · cases found
  · cases found

theorem Expression.spawn_of (h : Expression fuel e) (found : spawnOf prm src e = some (g, as)) :
    SourceCall src fuel g as := by
  unfold spawnOf at found
  split at found
  · next ck spawn =>
    have shape : CallShape fuel ck := by
      unfold spawnCall? at spawn
      split at spawn
      · next cs kids =>
        split at spawn
        · cases spawn; exact h.call_shape kids
        · cases spawn
      · cases spawn
    split at found
    · obtain ⟨f, hf, eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      exact source_call shape hf
    · cases found
  · cases found

theorem Expression.tail_args (h : Expression fuel e) (found : tailArgs prm src g e = some args) :
    Atoms fuel args := by
  unfold tailArgs at found
  split at found
  · next ck kids =>
    have shape := h.call_shape kids
    repeat' split at found
    all_goals cases found
    exact shape.args
  · cases found

theorem Expression.object_of (h : Expression fuel e) {op : ObjectOp}
    (found : objectOf prm src e = some (op, args)) : Atoms fuel args := by
  unfold objectOf at found
  split at found
  · next ck kids =>
    have shape := h.call_shape kids
    repeat' split at found
    all_goals cases found
    exact shape.args
  · cases found

def Supplied (t : CallTarget) : Prop :=
  ∀ entry, t.kind = .supplied entry → entry.fn = suppliedFn ∧ entry.caller = none

theorem Expression.instance_of (h : Expression fuel e) (formed : SourceFormed prm src)
    (found : instanceOf? prm src caller marker e = some (t, args)) :
    Atoms fuel args ∧ Supplied t := by
  unfold instanceOf? at found
  split at found
  · next ck kids =>
    split at found
    · cases found
    split at found
    · obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      unfold instanceAt at hu
      obtain ⟨tok, _, hit⟩ := Option.bind_eq_some_iff.mp hu
      exact ⟨(h.call_shape kids).args, fun entry => formed.supplied caller tok.start _ entry hit⟩
    · cases found
  · cases found

private theorem pass_other : ∀ {ps : List (String × PassMode)} {hs : List Held} {why : String},
    passArgs ps hs = .error why → Other why
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h; decide +kernel
  | _ :: _, [], _, h => by cases h; decide +kernel
  | (_, mode) :: ps, v :: hs, why, h => by
    rw [passArgs] at h
    split at h
    · rename_i rest
      cases h
      exact pass_other rest
    · split at h
      all_goals first | (cases h; done) | (cases h; decide +kernel)

variable {P : Type} {K : Control P → Prop}

theorem passed_ends {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (ok : ∀ vs, RowEnds K Other (k vs)) : RowEnds K Other (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact ok _
  · exact .outside _ (pass_other (by assumption))

theorem args_ends (h : Atoms fuel (as.map (·.2))) {k : List (String × Held) → Row P}
    (ok : ∀ vs, RowEnds K Other (k vs)) : RowEnds K Other (withArgs prm src act scope fuel as k) :=
  h.ends fun _ => ok _

theorem writes_ends {writes : List (Place × Held)} {next : Row P} (ok : RowEnds K Other next) :
    RowEnds K Other (writeAll writes next) := by
  induction writes with
  | nil => exact ok
  | cons p _ ih => cases p; exact .write _ _ _ ih

theorem exprs_ends (formed : SourceFormed prm src) (h : ∀ x ∈ args, Expression fuel x)
    {k : List Held → Row P} (ok : ∀ vs, RowEnds K Other (k vs)) :
    RowEnds K Other (withExprs prm src act scope fuel args k) := by
  induction args generalizing k with
  | nil => exact ok []
  | cons a rest ih =>
    rw [withExprs]
    exact (h _ List.mem_cons_self).ends formed fun v =>
      ih (fun x m => h _ (List.mem_cons_of_mem _ m)) fun vs => ok (v :: vs)

end Kernel.FormedRows
