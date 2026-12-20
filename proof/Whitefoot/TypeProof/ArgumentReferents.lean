import Whitefoot.TypeProof.ArgumentReaders
import Whitefoot.TypeProof.ArgumentSignatureForms

/-! # The elements of reference parameters

A contiguous wrapper has one written element. For the prelude Run the
number of written items is immaterial. FN-2 determines the expanded
width and TYPE-8 applies to the element at its own written position. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (Site TyW WTok)
open SourceRecord (arguments)
variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
  {q : Modules.Path} {ws : List TyW} {dom : Modules.Domain} {cls : DeclClass}

def Referent (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Prop :=
  ∃ xs, Tracked sc pt s (referentItems sc pt s w) xs ∧
    ∀ u, elabTy sc pt s w = .ok (.run true u) → ∃ a, xs = [a] ∧ typePart a = some u

/-- A name that already expanded as a whole cannot denote the prelude
wrapper. This also covers a literal suffix with no written children. -/
theorem Tracked.name_referent {k : Nat} {rest : TyW} {xs : List Argument}
    (tr : Tracked sc pt s [.name q k :: rest] xs) :
    Referent sc pt s (.name q k :: rest) := by
  have absent {dom cls}
      (hit : lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls)) :
      False := by
    obtain ⟨t, ok, other⟩ := tr.read.name_type (PartTypes.ordinary_target hit)
    obtain ⟨f, args, eq, rfl⟩ := elabTy_name ok
    rw [hit] at eq
    cases eq
    exact other true _ rfl
  refine ⟨xs, ?_, ?_⟩
  · rw [referentItems]
    split
    · exact (absent (by assumption)).elim
    · exact tr
  · intro u ok
    obtain ⟨f, args, hit, eq⟩ := elabTy_name ok
    unfold namedTy at eq
    split at eq <;> try contradiction
    exact (absent hit).elim

theorem Tracked.referent {xs : List Argument} (tr : Tracked sc pt s [w] xs)
    (full : arguments 1 w = true) : Referent sc pt s w := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok with
    | run => contradiction
    | name => exact tr.name_referent
    | fnArg q n a => exact ⟨xs, tr, fun _ ok => (elabTy_fnArg_ne_ok sc pt s q n a rest _ ok).elim⟩
    | const c =>
      simp only [arguments, Bool.and_eq_true, List.isEmpty_iff] at full
      obtain ⟨_, rfl⟩ := full
      exact ⟨xs, tr, fun _ ok => (elabTy_const_ne_ok sc pt s c _ ok).elim⟩
    | prim kw =>
      simp only [arguments, Bool.and_eq_true, List.isEmpty_iff] at full
      obtain ⟨known, rfl⟩ := full
      obtain ⟨t, hit⟩ := Option.isSome_iff_exists.mp known
      refine ⟨xs, tr, ?_⟩
      intro u ok
      have read : elabTy sc pt s [.prim kw] = .ok t := by
        simp only [elabTy, elabArgs, List.length_cons, List.length_nil, elabItems, hit]
        all_goals rfl
      rw [read] at ok
      cases ok
      unfold primTy at hit
      obtain ⟨entry, _, eq⟩ := Option.bind_eq_some_iff.mp hit
      split at eq <;> cases eq

private theorem run_position {as : List XArg}
    (hit : lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls))
    (read : (expandArgs sc pt s ws).1 = some as)
    (ok : typeApplicationFault sc pt s q ws = none) : as.map XArg.kindOf = [.ty] := by
  have form : namedTy (.target (.prelude "Run" dom) cls) [] sc = .run true .unit := rfl
  simp only [typeApplicationFault, hit, read, Option.bind_eq_bind, Option.bind_some,
    form, Bool.false_and, Bool.or_false, kindsAgree] at ok
  split at ok
  · rename_i eq
    exact (eq_of_beq eq).symm
  · contradiction

private theorem TypeInputs.paged {ts : List Ty} (inputs : TypeInputs sc pt s ws ts)
    (columns : TypeColumns)
    (hit : lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls)) :
    elabTy sc pt s (.name q ws.length :: ws.flatten) = .ok (.run true (ts.headD .unit)) := by
  obtain ⟨args, read, eq⟩ := inputs.named columns hit
  rw [← eq]
  exact read

/-- Keep the parent read and a child path together. The signature walk
uses the path to find the report in the original token stream. -/
def Below (sc : NameScope) (s : Site) (w : TyW) : Prop :=
  ∀ t, elabTy sc none s w = .ok t → NestedRun sc w →
    argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = []

private theorem sole_type {ts : List Ty} {t : Ty} (le : ts.length ≤ 1) (mem : t ∈ ts) :
    ts = [t] := by
  cases ts with
  | nil => contradiction
  | cons x xs =>
    have empty : xs.length = 0 := by rw [List.length_cons] at le; omega
    rw [List.length_eq_zero_iff.mp empty] at mem ⊢
    rw [List.mem_singleton.mp mem]

private theorem Readers.paged (r : Readers sc) (columns : TypeColumns)
    (src : Slice sc.d none s (.name q ws.length :: ws.flatten))
    (each : ∀ v ∈ ws, arguments 1 v = true)
    (hit : lookup sc (typeNameUse q none s) = .ok (.target (.prelude "Run" dom) cls))
    (below : Below sc s (.name q ws.length :: ws.flatten)) :
    Referent sc none s (.name q ws.length :: ws.flatten) := by
  obtain ⟨root, pre, _, _, pos, cut⟩ := src.name (sc := sc) each
  have ok := (pos.ordinary r.clean r.names (PartTypes.ordinary_target hit) cut).2
  let site := (sc.d.sitesAt root pre.length s).argument
  have atSite : lookup sc (typeNameUse q none site) = .ok (.target (.prelude "Run" dom) cls) := hit
  have children := r.children src each
  rcases children.inspect with ⟨xs, tr⟩ | ⟨p, k, rest, t, mem, plain, read, path, bad⟩
  · obtain ⟨_, enc⟩ := r.encoding
    obtain ⟨as, success, kinds⟩ := enc.expandedKinds (expansion_at tr.read site)
    have single : xs.map Argument.kind = [.ty] :=
      kinds.symm.trans (run_position atSite (congrArg Prod.fst success) ok)
    obtain ⟨a, rfl, kind⟩ := List.map_eq_singleton_iff.mp single
    have present : ∃ t, typePart a = some t := by
      cases a <;> first | exact ⟨_, rfl⟩ | cases kind
    obtain ⟨t, part⟩ := present
    have projected := (TypeInputs.expanded tr.read).paged columns hit
    simp only [typeParts, part, Option.toList_some, List.append_nil] at projected
    refine ⟨[a], ?_, ?_⟩
    · rw [referentItems, hit, Prefix.whole each]
      exact tr
    · intro u actual
      have same : t = u := (Ty.run.inj (Except.ok.inj (projected.symm.trans actual))).2
      exact ⟨a, rfl, same ▸ part⟩
  · obtain ⟨as, ts, success, inputs, contains, bound, _⟩ := children.project r.encoding site
    have count := congrArg List.length (run_position atSite success ok)
    simp only [List.length_map, List.length_cons, List.length_nil] at count
    have eq := sole_type (by rw [count] at bound; exact bound) (contains p k rest mem plain t read)
    have projected := inputs.paged columns hit
    rw [eq] at projected
    exact (bad (below _ projected ⟨ws, rfl, each, _, mem, path⟩)).elim

private theorem contiguous {t : Ty} (read : elabTy sc pt s w = .ok t) :
    elabTy sc pt s (.run :: w) = .ok (.run false t) := by
  have arg : elabArgs sc pt s false 1 w = .ok ([.ty t], []) := by
    unfold elabTy at read
    split at read <;> cases read
    assumption
  simp only [elabArgs] at arg
  simp only [elabTy, elabArgs, List.length_cons, elabItems, StateT.run_bind]
  let binding := fun r b => bindingItems (declCount sc.p) sc r b
  cases step : (elabItems binding sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [step] at arg; cases arg
  | ok pair =>
    obtain ⟨⟨es, rest⟩, memo⟩ := pair
    rw [step] at arg
    cases arg
    rfl

private theorem not_paged {u : Ty} (ok : elabTy sc pt s (.run :: w) = .ok (.run true u)) :
    False := by
  unfold elabTy at ok
  split at ok <;> try contradiction
  rename_i t read
  cases ok
  simp only [elabArgs, elabItems, List.length_cons, StateT.run_bind] at read
  let binding := fun r b => bindingItems (declCount sc.p) sc r b
  cases step : (elabItems binding sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [step] at read; cases read
  | ok pair =>
    obtain ⟨⟨es, tail⟩, memo⟩ := pair
    rw [step] at read
    rcases es with _ | ⟨x, es⟩
    · cases read
    cases x <;> cases es <;> cases read

theorem Readers.contiguous (r : Readers sc)
    (src : Slice sc.d none s (.run :: w)) (full : arguments 1 w = true)
    (below : Below sc s (.run :: w)) : Referent sc none s (.run :: w) := by
  rcases r.item src.contiguous full with ⟨xs, tr⟩ | ⟨_, _, _, _, _, _, _, read, path, bad⟩
  · exact ⟨xs, tr, fun _ hit => (not_paged hit).elim⟩
  · have nested : NestedRun sc (.run :: w) :=
      ⟨[w], by simp, by simpa using full, w, List.mem_cons_self, path⟩
    exact (bad.unplaced (below _ (ArgumentExpansion.contiguous read) nested)).elim

theorem Readers.typeRow (r : Readers sc) (columns : TypeColumns)
    (src : Slice sc.d none s w) (shape : TypeRowShape w) (below : Below sc s w) :
    Referent sc none s w := by
  rcases shape with full | ⟨ts, rfl, full⟩
  · rcases r.item src full with ⟨xs, tr⟩ | ⟨p, k, rest, t, rfl, _, _, read, path, bad⟩
    · exact tr.referent full
    cases path with
    | here ok =>
      obtain ⟨found, args, hit, eq⟩ := elabTy_name (ok s)
      unfold namedTy at eq
      split at eq <;> try contradiction
      simp only [arguments, Bool.and_eq_true, Nat.zero_add] at full
      obtain ⟨items, rfl, rfl, each⟩ := Prefix.children_of full.2
      exact r.paged columns src each hit below
    | child each mem path =>
      have clear := below _ read ⟨_, rfl, each, _, mem, path⟩
      rcases bad with ⟨b, u, rfl⟩ | bad
      · obtain ⟨found, args, hit, eq⟩ := elabTy_name read
        unfold namedTy at eq
        split at eq <;> try contradiction
        exact r.paged columns src each hit below
      · exact (bad clear).elim
  · exact r.contiguous src full below

end Kernel.L3.ArgumentExpansion
