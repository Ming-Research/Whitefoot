import Fixtures.Modules
import Whitefoot.ViewsProof.Formed

/-!
# Formed references whose source has a reading (#2065)

`FormationsRead` asks for one type of chapter 7 for each source type, a run
reference's element being the run's (`RunCells`). The cells here are chapter
6's own and each type stands for itself, so such a reading exists. Each
program with the type the specification gives its variable [TYPE-8, REF-4, OWN-13] has
one, and the same program with another type has none.
-/

namespace FormedTypes

open Kernel Kernel.ViewsProof Kernel.Modules

local instance : DecidableEq Ty := Ty.decEq

def tc : TypeCells Ty := L3.actualCells (Inventory.of []) (fun _ => none)

theorem runs : RunCells tc id where
  element paged _ := by cases paged <;> rfl
  entry paged _ := by cases paged <;> rfl

def slots : Ty := Ty.prelude "Slots" [Ty.u64]
def option : Ty := Ty.prelude "Option" [Ty.u64]

/-- The parameters `b: u64`, `a: Slots<u64>` and `o: Option<u64>`, at a
statement of a body. -/
def cx : TCtx where
  sc :=
    { pr := Fixtures.fixtureParams, l3 := Fixtures.l3Fixture, p := default, m := default, f := default
      d := { kind := .func, name := "f", site := default }
      locals := ["b", "a", "o"].map fun x =>
        { name := x, cls := .value, sort := .param, scope := .header, region := .body, point := none, site := default } }
  inv := Inventory.of []
  bounds := []
  locals := [(("b", none, .header), ⟨.owned Ty.u64⟩), (("a", none, .header), ⟨.owned slots⟩),
    (("o", none, .header), ⟨.owned option⟩)]

/-- `&b`, `&a[0_u64..1_u64]` and `&o`. -/
def borrowB : PlaceW := { base := "b", site := default }
def borrowA : PlaceW :=
  { base := "a", steps := [.range (.lit "0" [.prim "u64"] default) (.lit "1" [.prim "u64"] default)], site := default }
def borrowO : PlaceW := { base := "o", site := default }

def formed (w : PlaceW) : Option MT := ((atomTy cx (some 0) (.borrow w)).run {}).1

def oneOf (t : Ty) : Option MT → Bool
  | some (.ref (.one u)) => Ty.beq u t
  | _ => false

def runOf (t : Ty) : Option MT → Bool
  | some (.ref (.run false u)) => Ty.beq u t
  | _ => false

theorem oneOf_eq {t : Ty} {o : Option MT} (h : oneOf t o = true) : o = some (.ref (.one t)) := by
  unfold oneOf at h
  split at h
  · rw [(Ty.beq_iff _ _).mp h]
  · cases h

theorem runOf_eq {t : Ty} {o : Option MT} (h : runOf t o = true) : o = some (.ref (.run false t)) := by
  unfold runOf at h
  split at h
  · rw [(Ty.beq_iff _ _).mp h]
  · cases h

theorem formedB : formed borrowB = some (.ref (.one Ty.u64)) := oneOf_eq (by decide +kernel)
theorem formedA : formed borrowA = some (.ref (.run false Ty.u64)) := runOf_eq (by decide +kernel)
theorem formedO : formed borrowO = some (.ref (.one option)) := oneOf_eq (by decide +kernel)

def place (x : String) : RPlace Ty := ⟨.binding x, []⟩

/-- A body with one event, whose reference variable `r` has type `t`. -/
def one (t : Ty) (e : Ev Ty) : Body Ty :=
  { locals := [("b", Ty.u64, .own), ("a", slots, .own), ("o", option, .own), ("r", t, .ref)],
    nodes := [{ evs := [e], succ := [] }] }

def borrowed : Ev Ty := .formRef "r" (place "b")
def ranged : Ev Ty := .formRange "r" (place "a") 0 1
def selected : Ev Ty := .selectRef (place "o") 1 [("r", 0)]

theorem read_one {t : Ty} {e : Ev Ty} (h : e.readFormation id tc (one t e)) : FormationsRead tc [one t e] := by
  refine ⟨id, runs, fun b hb node hn e' he => ?_⟩
  obtain rfl := List.mem_singleton.mp hb
  obtain rfl := List.mem_singleton.mp hn
  obtain rfl := List.mem_singleton.mp he
  exact h

theorem event_read {t : Ty} {e : Ev Ty} (h : FormationsRead tc [one t e]) :
    ∃ ty, RunCells tc ty ∧ e.readFormation ty tc (one t e) := by
  obtain ⟨ty, cells, read⟩ := h
  exact ⟨ty, cells, read _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self⟩

/-! ## `let r = &b;` -/

theorem borrowed_read : FormationsRead tc [one Ty.u64 borrowed] :=
  read_one ⟨cx, some 0, borrowB, .ref (.one Ty.u64), .ref (.one Ty.u64), Ty.u64, formedB, by decide +kernel,
    ⟨by decide +kernel, by
      show (place "b").formsRange = false ∧ (one Ty.u64 borrowed).placeTy tc (place "b") = some Ty.u64
      decide +kernel⟩, by decide +kernel, ⟨by decide +kernel, rfl⟩⟩

theorem borrowed_refused : ¬ FormationsRead tc [one Ty.u8 borrowed] := fun h => by
  obtain ⟨_, cells, read⟩ := event_read h
  have typed := formation_typed (bodies := [one Ty.u8 borrowed]) (fn := 0) cells read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/-! ## `let r = &a[0..1];` -/

theorem ranged_read : FormationsRead tc [one (.run false Ty.u64) ranged] :=
  read_one ⟨slots, by decide +kernel, cx, some 0, borrowA, .ref (.run false Ty.u64), .ref (.run false Ty.u64),
    .run false Ty.u64, formedA, by decide +kernel,
    ⟨by decide +kernel, by
      show ∃ t, (one (.run false Ty.u64) ranged).placeTy tc ((place "a").extend [.range slots 0 1]) = some t ∧
        tc.elem t = some Ty.u64
      exact ⟨slots, by decide +kernel, by decide +kernel⟩⟩, by decide +kernel, ⟨by decide +kernel, rfl⟩⟩

theorem ranged_refused : ¬ FormationsRead tc [one (.run false Ty.u8) ranged] := fun h => by
  obtain ⟨_, cells, read⟩ := event_read h
  have typed := range_typed (bodies := [one (.run false Ty.u8) ranged]) (fn := 0) cells read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/- A slice is no reference to its base's type. -/
theorem ranged_base_refused : ¬ FormationsRead tc [one slots ranged] := fun h => by
  obtain ⟨_, cells, read⟩ := event_read h
  have typed := range_typed (bodies := [one slots ranged]) (fn := 0) cells read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/-! ## `match &o { Some(value: r) => .. }` -/

theorem field_read : fieldOf cx.inv option "value" (some "Some") = some (Ty.u64, false, .prelude "Option") := rfl

theorem selected_read : FormationsRead tc [one Ty.u64 selected] := by
  refine read_one ⟨cx, some 0, .atom (.borrow borrowO), option, ?_, by decide +kernel, ?_⟩
  · show (formed borrowO).bind (selection cx.inv (.atom (.borrow borrowO))) = some (option, true)
    rw [formedO]
    rfl
  · intro x i mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨"Some", "value", _, Ty.u64, field_read, by decide +kernel, by decide +kernel, by
      have mode : fieldMode cx.inv option "value" (some "Some") Ty.u64 = .owned Ty.u64 := rfl
      rw [mode]
      exact ⟨by decide +kernel, rfl⟩⟩

theorem selected_refused : ¬ FormationsRead tc [one Ty.u8 selected] := fun h => by
  obtain ⟨_, _, read⟩ := event_read h
  have typed := selection_typed (bodies := [one Ty.u8 selected]) (fn := 0) read (by decide +kernel)
  exact absurd typed (by decide +kernel)

#print axioms borrowed_read
#print axioms ranged_read
#print axioms selected_read

end FormedTypes
