import Whitefoot.TypeProof.Domains

/-! # A type's shape

A type with every function argument left out. The shape reader gives a
written type in this form, and no cell of the type table reads the difference. -/

namespace Kernel.L3

variable {inv : Inventory} {t : Ty}

def strip : Ty → Ty
  | .named d ts cs _ => .named d (ts.map strip) cs []
  | .run b t => .run b (strip t)
  | t => t

theorem strip_named (d : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    strip (.named d ts cs fs) = .named d (ts.map strip) cs [] := by
  rw [strip]

theorem strip_run (b : Bool) (t : Ty) : strip (.run b t) = .run b (strip t) := by
  rw [strip]

theorem strip_param {j : Nat} (h : strip t = .param j) : t = .param j := by
  cases t <;> simp only [strip, reduceCtorEq] at h
  exact h

/-- Only a nominal type's shape is nominal. -/
theorem named_of_strip {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (h : strip t = .named d ts cs fs) :
    ∃ us gs, t = .named d us cs gs ∧ us.map strip = ts ∧ fs = [] := by
  cases t <;> simp only [strip, reduceCtorEq] at h
  cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem run_of_strip {b : Bool} {u : Ty} (h : strip t = .run b u) :
    ∃ v, t = .run b v ∧ strip v = u := by
  cases t <;> simp only [strip, reduceCtorEq] at h
  cases h
  exact ⟨_, rfl, rfl⟩

private theorem noPlaceForms_strip_list {ts : List Ty}
    (each : ∀ t ∈ ts, noPlaceForms inv (strip t) = (noPlaceForms inv t).map strip) :
    noPlaceFormsList inv (ts.map strip) = (noPlaceFormsList inv ts).map strip := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, noPlaceFormsList, noPlaceFormsList, List.map_append,
      each t List.mem_cons_self, ih fun u hu => each u (List.mem_cons_of_mem _ hu)]

/-- TYPE-8 finds the same forms in a type and in its shape. -/
theorem noPlaceForms_strip (t : Ty) :
    noPlaceForms inv (strip t) = (noPlaceForms inv t).map strip := by
  induction t using tyInduction with
  | named d ts cs fs ih =>
    rw [strip_named, noPlaceForms, noPlaceForms, List.map_append, noPlaceForms_strip_list ih]
    have row : rowOf inv (.named d (ts.map strip) cs []) = rowOf inv (.named d ts cs fs) := rfl
    rw [row]
    split
    · rw [List.map_cons, List.map_nil, strip_named]
    · rfl
  | run b t ih => rw [strip_run, noPlaceForms, noPlaceForms, ih, List.map_cons, strip_run]
  | _ => simp only [strip, noPlaceForms, List.map_nil]

theorem argumentForms_strip (t : Ty) :
    argumentForms inv (strip t) = (argumentForms inv t).map strip := by
  cases t with
  | named d ts cs fs =>
    rw [strip_named, argumentForms, argumentForms]
    exact noPlaceForms_strip_list fun t _ => noPlaceForms_strip t
  | run b t => rw [strip_run, argumentForms, argumentForms, noPlaceForms_strip]
  | _ => simp only [strip, argumentForms, List.map_nil]

end Kernel.L3
