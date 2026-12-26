import Whitefoot.Ownership

/-!
# Values with every part

A read of a copied place gives the row the value the place holds. The premise
`CopiedPlacesWhole` says that this value has no part missing, so the acts'
store, which has each complete value of the row's (`KeepsComplete`), has it.
-/

namespace Kernel

mutual
/-- Whether a value has every part, no part of it consumed. A map's entry that
was consumed has a cell with no payload (`Sparse`). -/
def Owned.complete : Owned → Bool
  | .agg _ _ ps => Parts.complete ps
  | .keyed s => Sparse.complete s
  | _ => true

def Parts.complete : Parts → Bool
  | .nil => true
  | .vacant _ => false
  | .full v r => Owned.complete v && Parts.complete r

def Sparse.complete : Sparse → Bool
  | .nil _ => true
  | .cell _ ps r => (ps.length != 0 && Parts.complete ps) && Sparse.complete r
end

/-- Whether each value of the shape of `t` has every part, where `t` is copied.
A window keeps empty slots, so a table that let a window be copied would make
this false of it [TYPE-12, WIN-1]. -/
def CopiedWhole {Ty : Type} (tc : TypeCells Ty) (t : Ty) : Prop :=
  tc.copy t = true → ∀ v, fitsTy tc t v = true → v.complete = true

/-- Each type of a place of the bodies is `CopiedWhole`. The types are those of
places: the type table answers of a type no source can write too, as one with
more const arguments than its declaration has, and says there that a window is
copied. -/
def CopiedPlacesWhole {Ty : Type} (tc : TypeCells Ty) (prog : List (Body Ty)) : Prop :=
  ∀ b ∈ prog, ∀ p t, b.placeTy tc p = some t → CopiedWhole tc t

end Kernel
