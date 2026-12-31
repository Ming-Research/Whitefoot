import Fixtures.ParallelRuntime
import Fixtures.Review2391Return
import Fixtures.Review2391Copy

namespace Review2391.Second
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def triple := bundle "fn triple() -> (x: u64, y: u64, z: u64) pure {
  return 1_u64, 2_u64, 3_u64;
}

fn main() -> result: u64 pure {
  let (a, b, c) = triple();
  return b;
}
"

def loop (expr : String) (seed : String) := bundle ("fn main() -> result: u64 pure {
  let s = " ++ seed ++ "_u64;
  for (
    i in 1_u64..4_u64
  ) {
    set s = " ++ expr ++ ";
  }
  return s;
}
")

def num : Held → Option Int
  | .owned (.int 64 false n) => some n
  | _ => none

open Kernel.CellWriteValues
def checkedReturn (code : Started SiteCode) (env : Env) (m : Machine SourcePt) (y : StrandId) :
    Option (List (String × Option Int)) := do
  match step : stepBy code env m y with
  | none => none
  | some next =>
    match look : m.strand? y with
    | none => none
    | some st =>
      match idle : st.pending, mode : st.mode, frames : st.frames with
      | [], .run, f :: g :: fs =>
        match row : execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
        | .ok store events (.ret results) =>
          let q := Place.binding g.act "a@[0]"
          guard ((f.dests.map st.reached).head? == some q)
          if live : g.act ∈ next.store.acts then
            let pairs : {xs // ReturnOrder st f results store xs next.store ∧
                FrameStep.Edits (Returned st f results) q.root store next.store} :=
              ⟨_, returnPuts (q := q) step look idle mode frames row (by
                intro a name eq
                cases eq
                exact live)⟩
            return pairs.val.map fun (p, h) =>
              (match p.root with | .binding _ name => name | _ => "", num h)
          none
        | _ => none
      | _, _, _ => none

open Kernel.Varied Kernel.CellDelivery

theorem usesTable {p : SourceProgram} {r : Parallel} (read : readParallel given p = .ok r) :
    r.code.base.params.operation = tableOperation := by
  unfold readParallel at read
  dsimp only at read
  cases calls : readCallsChecked (builtOf given p) (outerOf (builtOf given p))
      (programSites (builtOf given p) (outerOf (builtOf given p))) with
  | error _ => rw [calls] at read; cases read
  | ok call =>
    rw [calls] at read
    cases read
    change call.points.code.base.params.operation = _
    generalize builtOf given p = b at calls
    generalize outerOf b = o at calls
    unfold readCallsChecked at calls
    cases pts : readPointsChecked b o (programSites b o) with
    | error _ => rw [pts] at calls; cases calls
    | ok ps =>
      rw [pts] at calls
      have keep : call.points = ps := by
        simp only [bind, Except.bind] at calls
        split at calls <;> cases calls
        rfl
      rw [keep]
      unfold readPointsChecked at pts
      dsimp only at pts
      split at pts <;> try contradiction
      simp only [bind, Except.bind] at pts
      split at pts <;> cases pts
      rfl

def rightOld (c : SiteCode) (table : c.base.params.operation = tableOperation)
    (m : Machine SourcePt) (y : StrandId) : Option (String × Option Int × Option Int × Option Int) := do
  let st ← m.strand? y
  let f ← st.frames.head?
  let pt := f.point
  guard st.pending.isEmpty
  match role : pt.caller with
  | some (.member w) =>
    match found : c.base.source.fn? pt.fn with
    | some fn =>
      match info : posInfo fn pt.pos with
      | some pi =>
        match stmt : wholeSet? pi.stmt with
        | some (x,e) =>
          match binary : binaryRow? c.base.params c.base.source e with
          | some (key,atom,old) =>
            match binding : pi.scope.lookup x with
            | some name =>
              match hb : old with
              | .node "atom" [.node "place" [.node "pbase" [.leaf t]]] =>
                match spelled : OpFamily.ofSpelling? key with
                | some (.op o) =>
                  match fam : (CellBy.op o (.int 64 false)).family? with
                  | some (.op identity combine) =>
                    let a : Assignment := ⟨false, c.base.params.operation key [], c.operandRow pt f.act pi atom,
                      w.place f.act (.binding f.act name), w.place f.act (.binding f.act name), .binding f.act displacedName, w.held f.act⟩
                    let q := st.reached a.target
                    match get : m.store.get? q with
                    | some (.owned (.int 64 false v)) =>
                      match operand : execRow st.reach a.operand m.store [] with
                      | .ok _ es (.goto _) =>
                        match run : execRow st.reach (Code.rowAt c pt f.act) m.store [] with
                        | .ok out _ ctl =>
                          if hp : pt.phase = 0 then
                           if hw : c.hasMember w = true then
                            if hl : (c.siteAt pt).isNone = true then
                             if hm : (partMove? pi.scope pi.stmt).isNone = true then
                              if hs : pi.scope.lookup t.text = some name then
                               if ho : w.isOuter displacedName = false then
                                if hh : w.home f.act displacedName = f.act then
                                  if hv : inRange 64 false v = true then
                                   if ha : ((Place.binding f.act displacedName).redirectBy st.reach.redirect).overlaps q = false then
                                    if hf : (RowEvent.accesses es).all (fun ac => !(ac.place.overlaps q)) = true then
                                     match displaced : c.base.params.displaced c.base.source {pt with caller := none} f.act with
                                     | some (.held _) =>
                                       have point : SetPoint c w pt fn pi x e :=
                                         ⟨Option.isNone_iff_eq_none.mp hl, role, hw, hp, found, info, stmt, Option.isNone_iff_eq_none.mp hm⟩
                                       have law := family_lawful (t := .int 64 false) fam (by intro op ty eq; cases eq; rfl)
                                       have rule := combines_table (eval := c.base.params.operation key []) spelled fam
                                         (by intro vs; rw [table]) false
                                       have free : ∀ mid events val, execRow st.reach a.operand m.store [] = .ok mid events (.goto val) →
                                           ∀ ac ∈ RowEvent.accesses events, ac.place.overlaps q = false ∧ ac.place.overlaps q = false := by
                                         intro mid events val run ac mem
                                         have same := (RowResult.ok.inj (operand.symm.trans run)).2.1
                                         rw [← same] at mem
                                         have off : ac.place.overlaps q = false := by simpa using (List.all_eq_true.mp hf ac mem)
                                         exact ⟨off, off⟩
                                       have proofOf := memberOperation (act := f.act) (left := false) (atom := atom) (row := key)
                                         (tok := t) (q := q) (u := .int 64 false v) (T := CellTy.Values (.int 64 false))
                                         point binding (by rw [binary, hb]; rfl) hs (by rw [displaced]; nofun)
                                         ho hh rfl get get (HasType.int _ _ _ hv) law rule ha free run
                                       let checked : {d : Assignment // d.Matches st.reach (Code.rowAt c pt f.act) ctl false
                                           (c.base.params.operation key []) a.operand q q (st.reached a.temporary)} := ⟨a, proofOf.2.1⟩
                                       let .ok _ _ (.goto supplied) := execRow st.reach checked.val.operand m.store [] | none
                                       return (key, num supplied, (m.store.get? q).bind num, (out.get? q).bind num)
                                     | _ => none
                          none
                        | _ => none
                      | _ => none
                    | _ => none
                  | _ => none
                | _ => none
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def observe (p : SourceProgram) (take : Bool)  :
    Option (Nat × List SPos × List Bool × Option (List (Option Int)) × List (String × Option Int) ×
      List (String × Option Int) × List (String × Option Int × Option Int × Option Int)) :=
  match read : readParallel given p with
  | .error _ => none
  | .ok r => some <| Id.run do
    let code : Started SiteCode := ⟨r.code, {}, EntryStart.formed_empty⟩
    let env : Env := { overlap := fun _ _ => take }
    let mut m := Machine.start code
    let mut edits := []
    let mut pairs := []
    let mut ops := []
    for _ in [:120] do
      if m.ended.isSome then break
      let some (y, n) := (strandSteps code env m).head? | break
      if let some xs := checkedReturn code env m y then pairs := pairs ++ xs
      if let some op := rightOld r.code (usesTable read) m y then ops := ops ++ [op]
      for e in stepEvents m n do
        if let .access a := e.kind then
          if a.writes then
            if let .binding _ name := a.place.root then
              edits := edits ++ [(name,(n.store.get? a.place).bind num)]
      m := n
    return (r.unread.length,r.code.sites.map (·.first),m.members.map (·.2.taken),m.ended.map (·.map num), edits, pairs, ops)



def actualResults := [("a@[0]", some (1 : Int)), ("b@[0]", some 2), ("c@[0]", some 3)]
#guard match observe triple false with
  | some (0, [], [], some [some 2], writes, pairs, []) =>
    pairs == actualResults && writes.take 3 == pairs
  | _ => false

def probe (expr seed key : String) (take : Bool) (ans : Int) :=
  match observe (loop expr seed) take with
  | some (0, [[1]], choices, some [some result], writes, [], ops) =>
    let expected := ([1,2,3] : List Int).flatMap fun i =>
      let old : Int := if !take then ans else if key == "imax" then 0 else 1
      let v := if take then i else ans
      let first := (key, some i, some old, some v)
      [first]
    let copy := writes.filter (fun (w : String × Option Int) => w.1 == "%copy0" && w.2.isSome)
    result == ans && choices == List.replicate 3 take && ops == expected &&
      copy.map Prod.snd == (if take then expected.map fun (t : String × Option Int × Option Int × Option Int) => t.2.2.2 else [])
  | _ => false

#guard probe "imax(i, s)" "7" "imax" false 7
#guard probe "imax(i, s)" "7" "imax" true 7
#guard probe "i *wrap s" "0" "*wrap" false 0
#guard probe "i *wrap s" "0" "*wrap" true 0

-- The reader reports an unread call body for two adjacent copies of the statement.
-- Use the iteration value through a local as the second operand.
def separate := loop "imax(i, s);\n    let j = i;\n    set s = imax(j, s)" "7"

def nested (take : Bool) :=
  match observe separate take with
  | some (0, [[1], [1,0,0]], choices, some [some 7], writes, [], ops) =>
    let expected := ([1,2,3] : List Int).flatMap fun i =>
      let v := if take then i else 7
      [("imax", some i, some (if take then 0 else 7), some v), ("imax", some i, some v, some v)]
    let copy := writes.filter (fun (w : String × Option Int) => w.1 == "%copy0" && w.2.isSome)
    choices == List.replicate 9 take && ops == expected &&
      copy.map Prod.snd == (if take then ([1,2,3] : List Int).flatMap (fun i => List.replicate 3 (some i)) else [])
  | _ => false
#guard nested false
#guard nested true
end Review2391.Second
