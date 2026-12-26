import Fixtures.DeclaredPlaces

/-!
# The result of a call that a row makes in place, where no root keeps it whole

The declarations here give three rows of the operation table a signature, so
that a call of each is a call [CALL-6] which the row of its statement carries
out (`declaredCall?`). A statement can take such a call's result apart, test it
or drop it: a propagation binds a success's payload alone and returns a failure
in a value of its own [ERR-3], a conditional and a `match` go by the result, an
assignment can put it below a root, and an expression statement leaves it. No
root's place holds the result then. Each run is compared with its symbolic code
at every step, as `DeclaredPlaces.lean` does.
-/

namespace InPlaceResults

open Kernel Fixture DeclaredPlaces

/-- The rows given a signature, each by the name a program calls it by. -/
def rows : List (String × String) := [("added", "+checked"), ("wrapped", "+wrap"), ("below", "<")]

def params : RowParams :=
  { DeclaredPlaces.releasing ["keep"] with
    callee := fun src path =>
      match path with
      | [x] => match rows.lookup x with
        | some row => .operation row
        | none => DeclaredPlaces.params.callee src path
      | _ => DeclaredPlaces.params.callee src path }

/-- The reading of a tree, with a declaration for each row of `rows`: two
`u64`, a result of the type `ty`, and the postcondition that a word is at least
0. -/
def reading (tree : Tree) : SourceStateParams (sourceStateSettingOf (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  let word := Whitefoot.Ty.int .u64
  let made := fun (ty : Whitefoot.Ty) (ensures : List Ensures) =>
    ({ params := ["a", "b"], contract := { params := ["a", "b"], result := "r", requires := [], ensures },
       resultTy := ty, ctx := { params := [("a", word), ("b", word)], results := [("r", ty)] } } :
      DeclaredFn (sourceStateSettingOf (typeDeclsOf tree)))
  { sp with declared := fun name =>
      if name == "+checked" then some (made (.named ["Sum"]) [])
      else if name == "+wrap" then
        some (made word [{ route := none, body := .rel (.cmp .le (.lit 64 false 0) (.name "r")) }])
      else if name == "<" then some (made .bool [])
      else sp.declared name }

/-- What fails of a program's run, and of its code. -/
def failures (text : String) : List String :=
  match treeOf text with
  | none => ["no tree"]
  | some tree =>
    let c := Kernel.srcCode params (reading tree) (readSource tree)
    (runProblems tree c params).take 3 ++ codeProblems params (readSource tree) c srcDerives

def attempt (n : Nat) (body : List String) : String :=
  program (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n")
    [s!"  let r = attempt(n: {n}_u64);", "  let k = 1_u64;"]

def most : Nat := 18446744073709551615

def programs : List (String × String) :=
  let taken := ["let v = propagate added(a: n, b: 1_u64);", "let w = v;", "return Ok(value: w);"]
  [("success", attempt 6 taken), ("failure", attempt most taken),
   ("success, with a release", attempt 6 ("let keep = 1_u64;" :: taken)),
   ("failure, with a release", attempt most ("let keep = 1_u64;" :: taken)),
   ("bound", program "" ["  let x = wrapped(a: 1_u64, b: 2_u64);", "  let y = x;"]),
   ("condition", program "" ["  let k = 1_u64;", "  if below(a: k, b: 2_u64) {", "    let y = k;", "  } else {", "    let z = k;", "  }"]),
   ("scrutinee", program sumDecl ["  let k = 1_u64;", "  match added(a: k, b: 2_u64) {", "    Ok(value: v) => {", "      let y = v;",
     "    }", "    Err(..) => {", "      let z = k;", "    }", "  }"]),
   ("dropped", program "" ["  wrapped(a: 1_u64, b: 2_u64);", "  let y = 1_u64;"]),
   ("below a root", program pairDecl ["  let p = make_pair(first: 1_u64);", "  set p.left = wrapped(a: 1_u64, b: 2_u64);",
     "  let y = p.left;"]),
   ("a root", program "" ["  let k = 1_u64;", "  set k = wrapped(a: 1_u64, b: 2_u64);", "  let y = k;"])]

/-- Where a program's run stops, and why. -/
def stops (text : String) : String :=
  match treeOf text with
  | none => "no tree"
  | some tree =>
    let c : SourceCode := { source := readSource tree, params }
    match (machines c).getLast? with
    | none => "no machine"
    | some m =>
      let at_ := (m.strand? []).bind fun st => st.frames.head?.map fun f => (f.point.fn, f.point.pos, f.point.phase)
      let why := match stepStrand c {} m [] with
        | .stop (.stuck why) => why
        | _ => "not stuck"
      s!"{at_.map fun x => x.1} {at_.map fun x => x.2.1} {at_.map fun x => x.2.2}: {why}"

def arms (scrutinee : String) (okFirst : Bool) (used : String) : String :=
  let ok := ["    Ok(value: v) => {", s!"      set k = {used};", "    }"]
  let err := ["    Err(..) => {", "      set k = 0_u64;", "    }"]
  program sumDecl (["  let k = 1_u64;", s!"  match {scrutinee} \{"] ++ (if okFirst then ok ++ err else err ++ ok) ++ ["  }", "  let e = k;"])

#eval show IO Unit from do
  let texts := (programs.filter (·.1 == "scrutinee")) ++
    ["k +checked 2_u64", "added(a: k, b: 2_u64)"].flatMap fun s => [true, false].map fun o => (s!"{s} {o}", arms s o "v")
  throw (IO.userError (" || ".intercalate (texts.map fun (what, text) => s!"{what}: {stops text}; {failures text}")))

/-! ## What the values of a call made in place say of its references -/

variable {σ : StateSetting}

theorem values_owned {params : List (RootEntry σ.toRelSetting)} {ws : List Owned}
    (h : params.map (·.held) = ws.map Held.owned) : ∀ e ∈ params, ∃ w, e.held = .owned w := by
  intro e he
  have mem : e.held ∈ ws.map Held.owned := h ▸ List.mem_map_of_mem he
  obtain ⟨w, _, eq⟩ := List.mem_map.mp mem
  exact ⟨w, eq.symm⟩

theorem writes_none {st : State σ} {info : CallInfo σ} (refs : info.refs = []) : callWrites σ info st.canon = [] := by
  unfold callWrites
  rw [List.filterMap_eq_nil_iff]
  intro w _
  simp [CallInfo.actualWrite, refs]

theorem places_none {st : State σ} {info : CallInfo σ} (refs : info.refs = []) (v : SValuation) (s : Store) :
    callPlaces σ st info v s = [] := by
  simp [callPlaces, writes_none refs]

end InPlaceResults
