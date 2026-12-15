import Fixtures.FirstCase

/-!
# A reading for item #1221's research, not a check

Lists, for one execution of the first concurrent case's code
(`firstCaseCode`, the construct table's rows over the source), each distinct
row a strand runs: its point, its accesses in order and the control it ends
with; and, for each begun atomic statement, what its guard's test reads. It
reports the list as an error, so one run of the proof check returns it. The
research compares the list with what part L4's realization relation
(`RealizesProgram`) asks of a node's step. It is removed once the list is in
`research/investigations/spec-redesign/LEAN-L4.md`.
-/

namespace RealizesRowsProbe

open Kernel Lean Elab Command

def rootS : Root → String
  | .binding a n => s!"{a.1}.{a.2}:{n}"
  | .state o => s!"state{o.1}.{o.2}"
  | .constant n => s!"const:{n}"
  | .frozen _ => "frozen"
  | .word _ => "word"

def placeS (p : Place) : String := rootS p.root ++ (if p.path.isEmpty then "" else toString p.path)

def kindS : AccessKind → String
  | .read => "r"
  | .write => "w"
  | .consume => "c"

def ctlS : Control SourcePt → String
  | .goto _ => "goto"
  | .call _ args dest _ => s!"call(args {args.map (·.1)}, dest {dest.map placeS})"
  | .ret r => s!"ret({r.isSome})"
  | .start _ args dest _ => s!"start(args {args.map (·.1)}, dest {dest.map placeS})"
  | .join _ => "join"
  | .joinOne d _ => s!"joinOne({placeS d})"
  | .overlap .. => "overlap"
  | .create _ _ _ d _ => s!"create({placeS d})"
  | .share _ d _ => s!"share({placeS d})"
  | .close .. => "close"
  | .scopeExit ends rel _ => s!"scopeExit(ends {ends.map rootS}, rel {rel.map fun x => placeS x.1})"
  | .atomicBegin _ h _ => s!"atomicBegin(readOnly {h.readOnly}, words {h.words.length})"
  | .atomicEnd _ => "atomicEnd"
  | .host .. => "host"
  | .hostNow .. => "hostNow"
  | .input .. => "input"
  | .endExecution _ => "endExecution"

def ptS (p : SourcePt) : String := s!"{p.fn}{p.pos}/{p.phase}"

/-- The row each strand of a machine is about to run, or the guard it tests. -/
def rowsOf (m : Machine SourcePt) : List (String × String) :=
  m.strands.filterMap fun st =>
    if st.completed || !st.pending.isEmpty then none else
    match st.mode, st.frames with
    | .run, f :: _ =>
      match execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store [] with
      | .ok _ evs ctl =>
        some (ptS f.point, toString ((RowEvent.accesses evs).map fun a => kindS a.kind ++ " " ++ placeS a.place) ++
          " -> " ++ ctlS ctl)
      | .stuck why => some (ptS f.point, s!"stuck: {why}")
    | .atomic o h seen _, f :: _ =>
      match evalTest [o] (h.test (seen.map (·.1))) m.store [] with
      | .ok (b, reads) =>
        some ("guard at " ++ ptS f.point, toString (reads.map fun a => kindS a.kind ++ " " ++ placeS a.place) ++
          s!" -> {b}")
      | .error why => some ("guard at " ++ ptS f.point, s!"undefined: {why}")
    | _, _ => none

/-- The distinct rows of the execution, in the order first met. -/
def distinctRows : List String :=
  let all := FirstCaseProbe.firstMachines.flatMap rowsOf
  (all.foldl (fun (acc : List (String × String)) x => if acc.contains x then acc else acc ++ [x]) []).map
    fun x => x.1 ++ ": " ++ x.2

#eval show CommandElabM Unit from do
  let rows ← IO.lazyPure fun _ => distinctRows
  throwError ("first case rows:\n" ++ "\n".intercalate rows)

end RealizesRowsProbe
