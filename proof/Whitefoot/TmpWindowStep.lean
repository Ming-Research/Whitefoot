module

public import Whitefoot.Interfaces

@[expose] public section

namespace Whitefoot

-- `filled` and `free` give a run; these are the steps l3Step takes below a run.
example (inv : Inventory) (p : Bool) (e : Ty) : l3Step inv (.run p e) (.index "at") = some e := rfl
example (inv : Inventory) (p : Bool) (e : Ty) : l3Step inv (.run p e) (.measure "len") = some Ty.u64 := rfl
example (inv : Inventory) (p : Bool) (e : Ty) : l3Step inv (.run p e) (.field "x") = none := rfl
example (inv : Inventory) (p : Bool) (e : Ty) : l3Step inv (.run p e) (.payload "A" "h") = none := rfl
example (inv : Inventory) (p : Bool) (e : Ty) :
    l3Step inv (.run p e) (.range "at" "to") = rangeReference inv (.run p e) := rfl

end Whitefoot
