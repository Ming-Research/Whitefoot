import Fixtures.ChapterSetting
import Fixtures.StatementInstances
import Whitefoot.StateTypesProof

/-! # Actual source checks and scoped page bounds -/

namespace ChapterSettingCases.Measured

open Kernel ObligationProblem StatementInstances

local instance : DecidableEq σ.Ty := inferInstanceAs (DecidableEq MT)

def takes (s : State σ) (v : SValuation) (a : ArrivalAt σ) (act : Act σ) : Bool :=
  (takeAct (fun _ _ _ h => h) v s v a act).isSome

-- Only the old source changes. The store and the fresh integer agree on 2.
def oldRead (w : Owned) (ok : Bool) : Bool :=
  let v := vals w
  let after := reused.perform step
  let x := (reused.readMeasured (reused.measuredName "k") "p^" [] "len").canon (reused.measuredName "k")
  let memo := evalAll σ v after
  covered reused w && step.formedIn reused && formalValid reused arrival "p^" &&
    reused.measureKnown "p^" [] "len" && newNodesB reused v step &&
    x == "old" && contentValue memo x == some w &&
    contentValue memo (after.canon "k") == some (.int 64 false 2) &&
    measuredSourceB after v x == ok && takes reused v arrival step == ok

#guard oldRead window true
#guard oldRead bad false

-- The actual store can change an unobserved word after entry. Test
-- extentAt separately since an independent read also checks the object.
def formation (w : Owned) (ok : Bool) : Bool :=
  let a := { arrival with store := { roots := [(p.root, .ref obj), (obj.root, .owned w)] } }
  let v := { vals window with own := fun _ => some (.owned window) }
  let ty := MT.ref (.one slotsT)
  let e := number 2
  let act : Act σ := .form "r" "p^" [] ty (some e)
  let f := frameOf σ current (evalAll σ v current) a.entry a.store a.history
  (checkCovers σ current a v fun _ => "").problems.isEmpty &&
    act.formedIn current && formalValid current a "p^" && newNodesB current v act &&
    placeUnder σ current v "p^" [] == some obj && formalPlace σ current v a "p^" [] == some obj &&
    sameHeld (a.store.get? obj) (some (.owned w)) && decide (σ.referent ty = some (.owned slotsT)) &&
    σ.measure (.owned slotsT) "len" w == some 2 && evalInt σ.toRelSetting f e == some 2 &&
    extentAt σ current v a "p^" [] ty none &&
    typed slotsT w == ok && extentAt σ current v a "p^" [] ty (some e) == ok &&
    takes current v a act == ok

#guard formation window true
#guard formation bad false

def page64 := Ty.prelude "Paged" [Ty.u64]
def direct64 := entryRoots σ
  { fn := "pages", params := [("p", .ref (.one page64), true), ("q", .ref (.one page64), true)], ctx := {},
    contract := { params := ["p", "q"], result := "result", requires := [], ensures := [] } }

#guard direct64.WellFormed && !derivesStated direct64 [] [] (pageBound "p")
#guard derivesHeld direct64 [] (pageBound "p") && !derivesHeld direct64 [] (pageBound "q")

-- The binder alone cannot put i inside the run. Each element owns two
-- independent windows. Only the guarded element's selected field supplies len.
def shelfInput := { input with
  inv := Inventory.of [("Shelf", { fields := [
    { name := "first", ty := page64 }, { name := "second", ty := page64 }] })] }

def shelves := entryRoots shelfInput.chapterSetting
  { fn := "shelves", params := [("s", .ref (.run false (ownTy "Shelf")), true)], ctx := {},
    ranges := [("s", .contiguous)],
    contract := { params := ["s"], result := "result", requires := [], ensures := [] } }

def runBaseAt (entry : Bool) := Term.deref (if entry then .entry (.name "s") else .name "s")
def shelfAt (entry : Bool) := Term.index (runBaseAt entry) (.name "i")
def shelfGoal (entry guarded : Bool) (field : String) : Stated :=
  let base := shelfAt entry
  .range {
    name := "bound", binders := [{ var := "i", lo := number 0, hi := number 4 }],
    guards := if guarded then [.cmp .lt (.name "i") (.measure (runBaseAt entry) "len")] else [],
    concl := [.cmp .le (.measure (.field base "first") "pages.len") (.measure (.field base field) "cap")] }

def shelfReads (entry guarded : Bool) : Bool :=
  let g := shelfGoal entry guarded "first"
  let us := g.readUses
  let hs := heldIn shelves us (fun hs ks => asks shelves us [] (hs ++ ks)) [] g
  let reads := hs.flatMap Stated.readUses
  let target := Term.field (shelfAt entry) "first"
  let has := fun t => reads.any fun u => u.term.beq t
  reads.all (sourced shelves us) && has (.measure target "len") == guarded &&
    !has target && !has (shelfAt entry) && !has (runBaseAt entry) &&
    !has (.measure (.field (shelfAt (!entry)) "first") "len") &&
    !has (.measure (.field (shelfAt entry) "second") "len")

#guard shelves.WellFormed
#guard shelfReads false true
#guard shelfReads true true
#guard shelfReads false false && shelfReads true false
#guard derivesHeld shelves [] (shelfGoal false true "first")
#guard derivesHeld shelves [] (shelfGoal true true "first")
#guard [false, true].all fun entry =>
  !derivesStated shelves [] [] (shelfGoal entry true "first") &&
    !derivesHeld shelves [] (shelfGoal entry false "first") &&
    !derivesHeld shelves [] (shelfGoal entry true "second")

-- Observe only the three descriptor words. The goal omits len. Check the
-- joint map of the generated clauses and goal against either selected arm.
def joinedPages : State σ :=
  let words := ["pages.len", "len", "cap"].map fun m => Stated.rel (.paired (byRef m) (byRef m))
  let st := entryRoots σ { sig with
    params := [("p", .ref (.one page64), true)], contract := { sig.contract with requires := words } }
  let st := { st with joins := [([], "J", [0, 1])] }
  let st := (st.addNode "l" (.ver .base) (.owned page64)).addNode "r" (.ver .base) (.owned page64)
  (st.addNode "j" (.ver (.joined "J" ["l", "r"])) (.owned page64)).setRoot "p^" "j"

def joinedSelection (choice : Nat) (inactive : Option Owned) : Bool :=
  let g := pageBound "p"
  let us := g.readUses
  let hs := heldIn joinedPages us (fun hs ks => asks joinedPages us [] (hs ++ ks)) [] g
  let reads := (hs ++ [g]).flatMap Stated.readUses
  let (st, m) := joinedPages.valuesFor (reads.map (·.root)) (entryVersion joinedPages) (some reads)
  let selected := if choice == 0 then "l" else "r"
  let w := storage 1 1 0 [some (.int 64 false 7)]
  let v : SValuation := {
    base := fun x => if x == selected then some w else inactive,
    own := fun _ => none, took := fun _ => some choice, place := fun x => some (place x) }
  let memo := evalAll σ v st
  typed page64 w && !joinedPages.versionRead "p^" [] && reads.any (fun u => u.term.beq (byRef "len")) &&
    reads.all (sourced joinedPages us) && !reads.any (fun u => u.term.beq (.deref (.name "p"))) &&
    m.inputs.isEmpty && (m.deref "p").any fun x =>
      !(mappedTyped joinedPages st m reads).contains x && contentValue memo x == some w

#guard derivesHeld joinedPages [] (pageBound "p") && !derivesStated joinedPages [] [] (pageBound "p")
#guard [0, 1].all fun choice => [none, some (byte 7)].all (joinedSelection choice)

end ChapterSettingCases.Measured
