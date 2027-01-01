import Whitefoot.CalleeLedger
import Whitefoot.ConcurrencyProof.JoinLaunch

open Kernel in
example {name : String} {a : ActId} {xs : List (String × ActId)}
    (hit : xs.lookup name = some a) : (name, a) ∈ xs :=
  RelSubst.mem_of_lookup hit
