import Fixtures.DeclaredPlaces

/-!
# What a header says of the references each input brings [REF-1]

A header's summaries are settled over the states of an earlier pass, and its
formation asks that they describe the references of the states it is formed
from (`HeaderInfo.describesInput`). Four loops rebind a reference: through
another reference, in the inner of two loops, at an offset a call returned,
since no call returns a reference [REF-3], and by exchanging two references.
Each is formed, and none is with a location taken from a summary. A loop that
binds a run again shows that the locations are asked to take in those of what the
reference was taken of too, which the target of a run does not have.
-/

namespace DeclaredPlaces.SummaryCover

open Kernel Fixture

private def lines (body : List String) : List String := body.map ("  " ++ ·)
private def twice (body : List String) (i : String := "i") : List String :=
  [s!"for ({i} in 0_u64..2_u64) \{"] ++ lines body ++ ["}"]
private def words := ["let a = 1_u64;", "let b = 2_u64;", "let c = 3_u64;"]
private def reads := ["let e = a;", "let o = b;", "let g = o;"]

private def throughAlias := program "" (lines (words ++ ["let x = &a;"] ++
  twice ["let q = &b;", "set x^ = 9_u64;", "set x = &q^;"] ++ reads))
private def nested := program "" (lines (words ++ ["let x = &a;"] ++
  twice (twice ["set x^ = 9_u64;", "set x = &b;"] "j" ++ ["set x = &c;"]) ++ reads))
private def offsetReturned := program "fn offset(count: u64) -> made: u64 pure {\n  return 1_u64;\n}\n\n"
  (lines (words ++ ["let v = array_filled::<u64, 3>(value: 1_u64);", "let x = &a;"] ++
    twice ["set x^ = 9_u64;", "let k = offset(count: i);", "set x = &v[k];"] ++ reads))
private def exchanged := program "" (lines (words ++ ["let x = &a;", "let y = &b;"] ++
  twice ["set x^ = 9_u64;", "let t = &x^;", "set x = &y^;", "set y = &t^;"] ++ reads))
private def fields := program pairDecl (lines (["let p = Pair(left: 1_u64, right: 2_u64);", "let x = &p.left;"] ++
  twice ["set x^ = 9_u64;", "set x = &p.right;"] ++ ["let e = p.left;", "let g = e;"]))
private def runs := program "" (lines (["let v = array_filled::<u64, 4>(value: 1_u64);", "let x = &v[0_u64..2_u64];"] ++
  twice ["set x^[0_u64] = 9_u64;", "set x = &v[1_u64..3_u64];"] ++ ["let e = v[2_u64];", "let g = e;"]))

/-- What `ask` answers of each header that has a summary, with the state on
entering the loop and its next-header inputs. -/
private def atHeaders {α : Type} (text : String)
    (ask : ∀ {σ : StateSetting}, HeaderInfo → State σ → List (State σ) → α) : List α :=
  (treeOf text).toList.flatMap fun tree =>
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    c.table.filterMap fun (q, i) => match i with
      | .header e acts h => do
        guard !h.summaries.isEmpty
        let st ← states.lookup e
        return ask h (st.applyAll acts) ((SymCode.nextInputs c q).filterMap fun (p, back) =>
          (states.lookup p).map (·.applyAll back))
      | _ => none

private def describes {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (nexts : List (State σ)) : Bool :=
  (entering :: nexts).all h.describesInput

/-- The header with the locations of its summary `k` changed. -/
private def changed (h : HeaderInfo) (k : Nat) (f : List HeaderLoc → List HeaderLoc) : HeaderInfo :=
  { h with summaries := h.summaries.zipIdx.map fun ((r, ls), i) => (r, if i == k then f ls else ls) }

/-- Each header less one location of one of its summaries. -/
private def lessOne (h : HeaderInfo) : List HeaderInfo :=
  h.summaries.zipIdx.flatMap fun ((_, ls), k) =>
    (List.range ls.length).map fun i => changed h k (·.eraseIdx i)

#eval show IO Unit from do
  let bad := [("through a reference", throughAlias), ("nested loops", nested), ("an offset a call returned", offsetReturned),
      ("two references exchanged", exchanged), ("two fields", fields), ("a run", runs)].flatMap fun (what, text) =>
    problems what text ++ unfinished what text
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

-- The headers of each program with their summaries' numbers of locations.
#guard atHeaders throughAlias (fun h _ _ => h.summaries.map (·.2.length)) == [[2]]
#guard atHeaders nested (fun h _ _ => h.summaries.map (·.2.length)) == [[2], [3]]
#guard atHeaders offsetReturned (fun h _ _ => h.summaries.map (·.2.length)) == [[2]]
#guard atHeaders exchanged (fun h _ _ => h.summaries.map (·.2.length)) == [[2, 2]]

#guard [throughAlias, nested, offsetReturned, exchanged, fields, runs].all fun text => (atHeaders text describes).all id

-- A location taken from a summary leaves an input's reference undescribed, and
-- nothing else the formation of a header asks of its summaries.
#guard [throughAlias, nested, offsetReturned, exchanged].all fun text =>
  (atHeaders text fun h entering nexts => (lessOne h).all fun g =>
    !describes g entering nexts && g.formedIn entering nexts).all id

-- So is one with a prefix that not every input's place is below, a plain place
-- where the inputs give several, and a run where they give single places.
#guard [fun (l : HeaderLoc) => { l with steps := [.place (.field "left")] }, fun l => { l with cover := false },
    fun l => { l with mode := some .contiguous }].all fun f =>
  atHeaders fields (fun h entering nexts => describes (changed h 0 (·.map f)) entering nexts) == [false]

-- The target of a run ends at the place the run lies in, so a location with
-- another step after the run describes it, and does not take in the run's own.
#guard atHeaders runs (fun h entering nexts =>
  let further := changed h 0 (·.map fun l => { l with steps := l.steps ++ [.run .range] })
  ((entering :: nexts).all fun s => further.summaries.all fun (r, ls) => (s.rootVer r).any fun ver =>
      (s.targetsOf s.nodes.length ver).all fun t => ls.any (·.describes t),
    describes further entering nexts)) == [(true, false)]

-- The transfer into a header with a location less is not formed.
#guard (treeOf exchanged).any fun tree =>
  let c := symOf tree
  let less := { c with table := c.table.map fun (q, i) => (q, match i with
    | .header e acts h => .header e acts (changed h 0 (·.take 1))
    | i => i) }
  let unformed := fun c => (unformedSteps c srcDerives (Kernel.statesOf c srcDerives)).map fun q => (q.pos, q.tag)
  (unformed c).isEmpty && (unformed less).contains ([5], "header")

end DeclaredPlaces.SummaryCover
