module

public import Whitefoot.ReadProgram.BodyProof
public import Whitefoot.ReadProgram.InventoryExtension
public import Whitefoot.ReadProgram.Table

@[expose] public section


namespace Kernel.ReadProgram
open Modules (Inst ModId FileId DeclView)
attribute [local irreducible] project
local instance signatureEq : DecidableEq Ty := Ty.decEq

def heldParam (x : String × MT) :=
  (ReadBodies.held x.2).map fun (t,mode) => (x.1,t,mode)

def heldResult : MT → Option Ty
  | .owned t => some t
  | t => (ReadBodies.held t).map Prod.fst

private theorem held_params (ps : List (BoundaryParam Ty)) :
    (ps.map boundaryType).mapM heldParam =
      some (ps.map fun p => (p.name,p.type,if p.mode == .owned then BindMode.own else .ref)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.mapM_cons,ih]
    rcases p with ⟨x,m,t⟩
    cases m <;> cases t <;> rfl

private theorem held_results (rs : List Ty) :
    (rs.map MT.owned).mapM heldResult = some rs := by
  induction rs with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,List.mapM_cons,ih]; rfl

private theorem collect_results (ps : List (String × MT)) :
    ps.mapM (fun p => heldResult p.2) = (ps.map Prod.snd).mapM heldResult := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih]

private theorem signature_fields {b : Built} {I : ChapterInput} (inv : I.inv = b.inv)
    {i : Inst} {m : ModId} {f : FileId} {d : DeclView} {body : Bool} {tree : Option Tree}
    {c : Callable} {decl : Tree} {sig : Body Ty}
    (defn : Modules.definitionOf b.parts.raw i.fn = some (m,f,d))
    (made : callableAt b.parts i m f d body tree = some c)
    (read : ReadBodies.signatureOf b.parts.given.modules b.parts.given.types b.parts.raw I i decl = some sig) :
    c.params.mapM heldParam = some sig.params ∧ c.results.mapM (fun p => heldResult p.2) = some sig.results := by
  unfold callableAt at made
  split at made
  · rename_i σ ρ φ types fns
    have types' := args_extended b types
    have fns' := fns_extended b fns
    cases made
    unfold ReadBodies.signatureOf at read
    obtain ⟨⟨_,_,_⟩,hd,tail⟩ := Option.bind_eq_some_iff.mp read
    rw [defn] at hd
    cases hd
    obtain ⟨⟨_,_⟩,ht,tail⟩ := Option.bind_eq_some_iff.mp tail
    rw [inv,types'] at ht
    cases ht
    obtain ⟨_,hf,tail⟩ := Option.bind_eq_some_iff.mp tail
    rw [inv,fns'] at hf
    cases hf
    obtain ⟨_,params,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,results,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    refine ⟨params,?_⟩
    dsimp only
    rw [List.mapM_map]
    exact results
  · contradiction

variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

private theorem signature_of_instance {b : Built} {I : ChapterInput} (inv : I.inv = b.inv)
    {i : Inst} {m : ModId} {f : FileId} {d : DeclView} {body : Bool} {tree : Option Tree}
    {c : Callable} {decl : Tree} {sig : Body Ty} {bd : Boundary Ty RelClause}
    (origin : declarationOf b.parts.raw i.fn = some (m,f,d))
    (made : callableAt b.parts i m f d body tree = some c)
    (boundary : b.boundary? c = some bd)
    (read : ReadBodies.signatureOf b.parts.given.modules b.parts.given.types b.parts.raw I c.inst decl = some sig) :
    sig.params = bd.bodyParams ∧ sig.results = bd.results := by
  have id : c.inst = i := by
    unfold callableAt at made
    split at made <;> cases made
    rfl
  rw [id] at read
  have defn : Modules.definitionOf b.parts.raw i.fn = some (m,f,d) := by
    unfold declarationOf at origin
    cases found : Modules.definitionOf b.parts.raw i.fn with
    | some v => rw [found] at origin; exact origin
    | none =>
      unfold ReadBodies.signatureOf at read
      rw [found] at read
      cases read
  obtain ⟨params,results⟩ := signature_fields inv defn made read
  obtain ⟨ps,rs,_⟩ := boundary_parameters boundary
  rw [ps,held_params] at params
  rw [collect_results,rs,held_results] at results
  exact ⟨(Option.some.inj params).symm,(Option.some.inj results).symm⟩

theorem source_signature (ok : (reader g std).Accepts p) {I : ChapterInput}
    (inv : I.inv = (project g p).built.inv)
    {c : Callable} {decl : Tree} {sig : Body Ty} {bd : Boundary Ty RelClause}
    (member : c ∈ (project g p).built.callables)
    (boundary : (project g p).built.boundary? c = some bd)
    (read : let b := (project g p).built
            ReadBodies.signatureOf b.parts.given.modules b.parts.given.types b.parts.raw I c.inst decl = some sig) :
    sig.params = bd.bodyParams ∧ sig.results = bd.results := by
  rw [(parallelSource (projected ok).1).1] at member inv boundary read
  unfold builtOf assembledOf Built.binding calledOf at member
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨m,f,d⟩,origin,made⟩ := Option.bind_eq_some_iff.mp found
  exact signature_of_instance inv origin made boundary read

theorem boundary_lookup (ok : (reader g std).Accepts p) {c : Callable}
    {v : String → Option (BodyView Ty)} {fn : Fn Ty RelClause}
    (mem : fn ∈ functionsOf (project g p).built (project g p).outer v)
    (found : (project g p).built.callable? fn.name = some c) :
    (project g p).built.boundary? c = some fn.boundary := by
  have src := parallelSource (projected ok).1
  have unique : ((project g p).built.callables.map Callable.name).Nodup := by
    rw [src.1]
    exact callable_unique _ _
  rcases List.mem_append.mp mem with real | formal
  case inr =>
    obtain ⟨h, listed, got⟩ := List.mem_filterMap.mp formal
    obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨n, _, hit⟩ := List.mem_filterMap.mp listed
    have eq : h.name = n := by simpa using List.find?_some hit
    change (project g p).built.callable? h.name = some c at found
    rw [eq, hit] at found
    cases found
    exact read
  rcases List.mem_append.mp real with own | app
  · obtain ⟨h,listed,got⟩ := List.mem_filterMap.mp own
    have atName := Built.own_lookup (listed_find unique listed)
    unfold Built.hostFn at got
    split at got <;> obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp got <;>
      have same : h = c := Option.some.inj (atName.symm.trans found) <;>
      subst c <;> exact read
  · obtain ⟨⟨a,s⟩,used,rfl⟩ := List.mem_map.mp app
    have applied : Applied (project g p).built a s := by
      apply outer_application
      rw [← src.2.1]
      exact used
    rw [src.2.1, src.1] at used
    rw [src.1, applied.name] at found
    have hit : (outerOf (builtOf g p)).app? a.id = some (a,s) := by
      unfold Outer.app?
      rw [List.find?_append, show (outerOf (builtOf g p)).apps.find? (·.1.id == a.id) = some (a,s)
        from listed_find (freshApps _) used]
      rfl
    rw [(applicationOrigin hit).2] at found
    contradiction

private theorem grouped {A B C : Type} {xs : List A} {ys : List B} {f : A → Option B}
    (read : xs.mapM f = some ys) (left : A → C) (right : B → C)
    (same : ∀ x ∈ xs, ∀ y, f x = some y → right y = left x) :
    ys.map right = xs.map left := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y,atHead,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [List.map_cons,List.map_cons,same x List.mem_cons_self y atHead,
      ih rest (fun z hz => same z (List.mem_cons_of_mem x hz))]

def fnFields (f : Fn Ty RelClause) := (f.boundary.bodyParams,f.boundary.results)
def bodyFields (b : Body Ty) := (b.params,b.results)

private theorem input_fields (ok : (reader g std).Accepts p) {prm : RowParams} {I : ChapterInput}
    (inv : I.inv = (project g p).built.inv) {inp : ReadBodies.Inputs Ty}
    (read : bodyInputs (project g p).built (project g p).outer prm I = some inp) :
    let r := project g p
    inp.sigs.map Prod.fst = (functionsOf r.built r.outer (fun _ => none)).map Fn.name ∧
    inp.sigs.map (fun x => bodyFields x.2) = (functionsOf r.built r.outer (fun _ => none)).map fnFields := by
  unfold bodyInputs at read
  obtain ⟨_,signatures,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  constructor
  · refine grouped signatures Fn.name Prod.fst ?_
    intro f _ y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, _, hy⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hy
      cases eq
      rfl
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hy
      cases eq
      rfl
  · refine grouped signatures fnFields (fun x => bodyFields x.2) ?_
    intro f mem y hy
    dsimp only at hy
    split at hy
    · obtain ⟨c, found, hy⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨sig, read, eq⟩ := Option.bind_eq_some_iff.mp hy
      cases eq
      have bd := boundary_lookup ok mem (Built.own_lookup found)
      have same := source_signature ok inv (List.mem_of_find?_eq_some found) bd read
      exact Prod.ext same.1 same.2
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hy
      cases eq
      rfl

private theorem body_fields {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} (unique : (inp.sigs.map Prod.fst).Nodup)
    (ok : ReadBodies.readBodies inp place = .ok bs) :
    bs.prog.map bodyFields = inp.sigs.map (fun x => bodyFields x.2) := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [List.map_map]
    apply List.map_congr_left
    rintro ⟨n,sig⟩ h
    simp only [Function.comp_apply]
    cases src : inp.src.fn? n with
    | none => rfl
    | some f =>
      have name : f.name = n := by simpa using List.find?_some src
      simp only [Option.map_some]
      cases read : ReadBodies.readBody inp f place with
      | error => rfl
      | ok part =>
        obtain ⟨s,found,same⟩ := body_header read
        rw [name] at found
        have eq := Option.some.inj ((listed_find unique h).symm.trans found)
        cases eq
        exact congrArg (fun x => (x.1,x.2.1)) same
  · cases ok

private theorem unchanged_fields (b : Built) (o : Outer) (views : String → Option (BodyView Ty)) :
    (functionsOf b o views).map fnFields = (functionsOf b o (fun _ => none)).map fnFields := by
  unfold functionsOf
  simp only [List.map_append]
  apply congrArg (· ++ _)
  apply congrArg (· ++ _)
  rw [List.map_filterMap, List.map_filterMap]
  congr 2
  funext c
  cases c.bodied <;> simp [Function.comp_def,fnFields]

set_option maxHeartbeats 1200000 in
theorem signature_table (ok : (reader g std).Accepts p) :
    let r := project g p
    r.calls.points.bodies.prog.map bodyFields = r.calls.functions.map fnFields := by
  let r := project g p
  have reads := functions_read (calls_read ok)
  dsimp only
  rw [reads.1,unchanged_fields]
  have unique : ((functionsOf r.built r.outer (fun _ => none)).map Fn.name).Nodup := by
    have src := parallelSource (projected ok).1
    unfold r
    rw [src.2.1,src.1]
    exact function_unique _ _ _
  have ready (ps : Points) (ss : List SourceSite)
      (read : readPointsChecked r.built r.outer ss = .ok ps) :
      ps.bodies.prog.map bodyFields = (functionsOf r.built r.outer (fun _ => none)).map fnFields := by
    unfold readPointsChecked at read
    dsimp only at read
    split at read
    · rename_i inp eq
      obtain ⟨names,fields⟩ := input_fields ok rfl eq
      have nd : (inp.sigs.map Prod.fst).Nodup := names.symm ▸ unique
      rw [← fields]
      split at read
      · cases h : ReadBodies.readBodies inp with
        | error => rw [h] at read; cases read
        | ok => rw [h] at read; cases read; exact body_fields nd h
      · cases h : ReadBodies.readLaunched inp ss with
        | error => rw [h] at read; cases read
        | ok =>
          rw [h] at read
          cases read
          unfold ReadBodies.readLaunched at h
          have same := body_fields (ok := h) (by exact nd)
          exact same
    · cases read
  exact ready _ _ reads.2.1

theorem signature_at (ok : (reader g std).Accepts p) {i : Nat} {body : Body Ty} {f : Fn Ty RelClause}
    (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (fn : (project g p).calls.functions.fn? ((project g p).mapping.name i) = some f) :
    body.params = f.boundary.bodyParams ∧ body.results = f.boundary.results := by
  let r := project g p
  have table := signature_table ok
  have fields : r.calls.functions[i]?.map fnFields = some (bodyFields body) := by
    rw [← List.getElem?_map, ← table, List.getElem?_map,get]
    rfl
  obtain ⟨x,atI,same⟩ := Option.map_eq_some_iff.mp fields
  have names := mapped_names ok
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have name : x.name = r.mapping.name i := by
    have eq := congrArg (fun xs => xs[i]?) names
    simpa [List.getElem?_map,List.getElem?_range,lt, atI,r] using eq.symm
  have nd := (function_match ok).mp (functions_agree ok)
  have found := listed_find nd (List.mem_of_getElem? atI)
  rw [name] at found
  have eq := Option.some.inj (found.symm.trans fn)
  subst x
  exact Prod.mk.inj same.symm

theorem signatures_of_names (ok : (reader g std).Accepts p)
    (names : namesFormed (project g p).calls.points.bodies.prog = true) :
    let r := project g p
    signaturesAgree r.calls.points.bodies.prog r.calls.functions r.mapping = true := by
  let r := project g p
  apply List.all_eq_true.mpr
  intro i _
  dsimp only
  split
  · rename_i b f get fn
    obtain ⟨params,results⟩ := signature_at ok get fn
    have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp names b (List.mem_of_getElem? get))).1
    have nd := (List.nodup_append.mp bound).1
    rw [params,Boundary.bodyParams,List.map_map] at nd
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true nd,decide_eq_true params⟩,decide_eq_true results.symm⟩
  · rfl

end Kernel.ReadProgram
