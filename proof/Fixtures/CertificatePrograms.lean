import Fixtures.DerivedSites

/-!
# Programs whose loops carry certificates

The parts the programs of `SiteCertificates.lean` are written from and how a verdict is
listed, for the fixtures that use them too.
-/

namespace SiteCertificates

open Kernel

open DerivedSites (params)

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `first` stand before the loop, `clause` is one more
line of the contract, `header` are the invariants the loop's header states before
its certificate, `second` adds a parameter `b` that the row reads, and `range` is
the end of the loop's range. `of` names the type of `a`. The lines `last` follow the loop. -/
def fill (steps body : List String) (before after first clause header : List String := []) (second : Bool := false)
    (range : String := "count") (last : List String := []) (of : String := "&Array<u64, 64>") : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
    "fn fill(a: " ++ of ++ ", " ++ (if second then "b: &Array<u64, 64>, " else "") ++
      "words: u64, count: u64) -> result: unit " ++ (if second then "reads(b), " else "") ++ "writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;"] ++ clause ++ [
    "} {"] ++ first ++ [
    "  for (",
    s!"    i in 0_u64..{range},"] ++ header.map ("    invariant " ++ · ++ ",") ++ [
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {"] ++ body.map ("    " ++ ·) ++ [
    "  }"] ++ last ++ [
    "  return unit;",
    "}"] ++ after))))

def row : List String := ["use words times (p + 1_u64 <= q);"]

def guarded (x : String) (r : String := "a") : List String :=
  ["if " ++ x ++ " < 64_u64 {", "  set " ++ r ++ "^[" ++ x ++ "] = i;", "}"]

/-- `r` leads to an array that is no parameter's. -/
def outer : List String := ["  let c = array_filled::<u64, 64>(value: 0_u64);", "  let r = &c;"]

/-- An access as the source writes it: whether it writes, the binding it goes
to and what it indexes that by. -/
def accessText (a : FootAccess SitePlace) : String :=
  let named := fun (x : String) => ((x.splitOn "@").head?).getD x
  let place := match a.place with
    | none => "no place"
    | some p =>
      let root := match p.place.root with
        | .binding x | .refParam x | .constant x | .state x => named x
      let offsets := p.offsets.map fun
        | .lit n => toString n
        | .value x _ | .captured x .. => named x
        | .header _ x _ n => s!"{named x} {n}"
      root ++ String.join (offsets.map fun o => "[" ++ o ++ "]")
  (if a.use.writes then "write " else "read ") ++ place

/-- The two accesses a [PAR-3] rejection names, the lower iteration's first. -/
def pairNamed (src : Source) (l : CertifiedAt) (r : PermissionRejection) : List String :=
  let accesses := ((l.view params src).map (·.iteration.accesses)).getD []
  accesses.zipIdx.flatMap fun (a, i) => accesses.zipIdx.filterMap fun (b, j) =>
    if r.payload == s!"the accesses {i} and {j} of two iterations are left overlapping: unproved" then
      some (accessText a ++ ", " ++ accessText b)
    else none

/-- Whether everything a verdict needs is formed, and it is withheld only for
what the reading leaves out (`CertifiedAt.leavesOut`). -/
def onlyLeftOut (src : Source) (l : CertifiedAt) : Bool :=
  let l := l.alone params src
  match l.view params src, l.judge params src with
  | some v, some _ => v.iteration.accesses.all (·.place.isSome) && (l.unfollowed params src).isEmpty &&
      l.leavesOut params src v
  | _, _ => false

/-- A range requirement that places the binder, and the lines of a loop that reads
the element after all it places. -/
def small : List String := ["  requires forall small(k in 0_u64..count): k < words;"]

def limit (steps : List String) (before after : List String := []) : Source :=
  fill steps (guarded "i" ++ ["if words < 64_u64 {", "  let seen = a^[words];", "}"]) before after (clause := small)

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict params src with
      | .unread => if onlyLeftOut src l then "left out" else "none"
      | .holds => "holds"
      | .rejected r => if r.rule == "PAR-3" then "PAR-3: " ++ "; ".intercalate (pairNamed src l r) else r.rule,
     (sitesOf params src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

/-- The programs of a list whose certificates have another verdict than the one
listed. -/
def differing (listed : List (String × Source × List (String × Bool))) : List String :=
  listed.filterMap fun (what, src, verdicts) =>
    let got := outcome src
    if got == verdicts then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict params src)
      let gaps := (certifiedOf src).map fun l => (l.alone params src).unfollowed params src
      some s!"{what}: {got}, {full}, {gaps}"

end SiteCertificates
