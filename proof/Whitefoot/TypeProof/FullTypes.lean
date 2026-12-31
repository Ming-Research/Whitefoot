module

public import Whitefoot.TypeProof.FullArguments
public import Whitefoot.TypeProof.ArgumentStream

/-! # Reading a written type in full

A type's elaboration takes its head from the shape reader and its arguments
from the complete reader. The two agree on the head, and neither depends on
the site a rejection names. -/

@[expose] public section


namespace Kernel.L3

variable {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {t : Ty}

open Modules (Site TyW DeclRef DeclView)

namespace PartTypes

/-! ## Sites on written types

Lookup ignores the site but a rejection can retain it. Compare successes,
including the memo returned by a successful binding expansion. -/


theorem const_site (lr : LookupByRoleOnly) (sc : NameScope) (pt : Point)
    (s t : Site) (c : Modules.ConstW) :
    (elabConst sc pt s c).toOption = (elabConst sc pt t c).toOption := by
  have term (a : Modules.CTerm) :
      (elabCTerm sc pt s a).toOption = (elabCTerm sc pt t a).toOption := by
    cases a with
    | num => rfl
    | name n =>
      rw [elabCTerm, elabCTerm, lr sc (constNameUse n pt s) (constNameUse n pt t) rfl rfl rfl rfl]
      cases lookup sc (constNameUse n pt t) with
      | error => rfl
      | ok x =>
        cases x with
        | «local» => rfl
        | target dst _ => cases dst <;> rfl
  have left := term c.left
  unfold elabConst
  cases a : elabCTerm sc pt s c.left <;> cases b : elabCTerm sc pt t c.left <;>
    simp [a, b, Except.toOption] at left <;> try rfl
  subst_vars
  cases c.op with
  | none => rfl
  | some pair =>
    obtain ⟨o, mode, r⟩ := pair
    have right := term r
    dsimp only
    cases x : elabCTerm sc pt s r <;> cases y : elabCTerm sc pt t r <;>
      simp [x, y, Except.toOption] at right <;> subst_vars <;> rfl

def Same {α : Type} (a b : ItemElab α) : Prop :=
  ∀ memo, (a.run memo).toOption = (b.run memo).toOption

private theorem same {α : Type} (a : ItemElab α) : Same a a := fun _ => rfl

private theorem same_bind {α β : Type} {a b : ItemElab α} {f g : α → ItemElab β}
    (head : Same a b) (tail : ∀ x, Same (f x) (g x)) : Same (a >>= f) (b >>= g) := by
  intro memo
  have eq := head memo
  change (a.run memo >>= fun x => (f x.1).run x.2).toOption =
    (b.run memo >>= fun y => (g y.1).run y.2).toOption
  cases x : a.run memo <;> cases y : b.run memo <;>
    simp [x, y, Except.toOption] at eq <;> try rfl
  subst_vars
  exact tail _ _

private theorem items_site (lr : LookupByRoleOnly)
    (binding : DeclRef → DeclView → ItemElab (List TArg)) (sc : NameScope) (pt : Point)
    (s t : Site) (inside : Bool) (fuel n : Nat) (w : TyW) :
    Same (shapeItems binding sc pt s inside fuel n w)
      (shapeItems binding sc pt t inside fuel n w) := by
  induction fuel generalizing inside n w with
  | zero => cases n <;> exact same _
  | succ fuel ih =>
    cases n with
    | zero => exact same _
    | succ n =>
      cases w with
      | nil => exact same _
      | cons tok rest =>
        rw [shapeItems.eq_def binding sc pt s, shapeItems.eq_def binding sc pt t]
        cases tok with
        | const c =>
          dsimp only
          have eq := const_site lr sc pt s t c
          cases x : elabConst sc pt s c <;> cases y : elabConst sc pt t c <;>
            simp [x, y, Except.toOption] at eq <;> subst_vars
          · exact fun _ => rfl
          · exact same_bind (same _) (fun _ => same_bind (ih _ _ _) (fun _ => same _))
        | prim kw =>
          dsimp only
          cases primTy kw
          · exact same _
          · exact same_bind (ih _ _ _) (fun _ => same _)
        | run =>
          dsimp only
          apply same_bind (ih _ _ _)
          rintro ⟨es, r⟩
          exact same_bind (ih _ _ _) (fun _ => same _)
        | fnArg q k a =>
          dsimp only
          split
          · split
            · exact ih _ _ _
            · exact same _
          · exact same _
        | name q k =>
          have group : groupTarget sc pt s q = groupTarget sc pt t q := by
            unfold groupTarget
            rw [lr sc (groupUse q pt s) (groupUse q pt t) rfl rfl rfl rfl]
          dsimp only
          rw [group, lr sc (typeNameUse q pt s) (typeNameUse q pt t) rfl rfl rfl rfl]
          split
          · split
            · exact same _
            · apply same_bind (same _)
              intro xs
              exact same_bind (ih _ _ _) (fun _ => same _)
          · split
            · split
              · exact same _
              · exact same_bind (ih _ _ _) (fun _ => same _)
            · exact same _
          · split
            · exact fun _ => rfl
            · apply same_bind (ih _ _ _)
              rintro ⟨as, r⟩
              exact same_bind (ih _ _ _) (fun _ => same _)

theorem shape_site (lr : LookupByRoleOnly) (sc : NameScope) (pt : Point)
    (s t : Site) (w : TyW) :
    (shapeTy sc pt s w).toOption = (shapeTy sc pt t w).toOption := by
  have args (binding : DeclRef → DeclView → ItemElab (List TArg)) :
      let read := fun site => (shapeItems binding sc pt site false (w.length + 1) 1 w).run []
      ((read s).map Prod.fst).toOption = ((read t).map Prod.fst).toOption := by
    have eq := items_site lr binding sc pt s t false (w.length + 1) 1 w []
    dsimp only
    cases x : (shapeItems binding sc pt s false (w.length + 1) 1 w).run [] <;>
      cases y : (shapeItems binding sc pt t false (w.length + 1) 1 w).run [] <;>
      simp [x, y, Except.toOption] at eq <;> subst_vars <;> rfl
  have eq : (shapeArgs sc pt s false 1 w).toOption = (shapeArgs sc pt t false 1 w).toOption := by
    unfold shapeArgs
    apply args
  unfold shapeTy
  cases x : shapeArgs sc pt s false 1 w <;> cases y : shapeArgs sc pt t false 1 w <;>
    simp [x, y, Except.toOption] at eq <;> subst_vars <;> rfl

theorem bind_result {α β : Type} {a : ItemElab α} {b : α → ItemElab β} {y : β}
    (ok : ((a >>= b).run []).map Prod.fst = .ok y) :
    ∃ v memo, ((b v).run memo).map Prod.fst = .ok y := by
  change ((a.run [] >>= fun x => (b x.1).run x.2).map Prod.fst) = .ok y at ok
  cases h : a.run [] with
  | error => rw [h] at ok; cases ok
  | ok pair =>
    rw [h] at ok
    exact ⟨pair.1, pair.2, ok⟩

private theorem primitive {kw : String} (eq : primTy kw = some (.named id ts cs fs)) : False := by
  unfold primTy at eq
  obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.mp eq
  split at e <;> cases e

/-- The identity a type name's target gives the nominal type it
elaborates (`namedTy`). -/
def TargetNames (sc : NameScope) (id : DeclId) : Modules.Target → Prop
  | .decl r _ => id = DeclId.ofRef sc.p.stdRoot r
  | .prelude n _ => id = .prelude n
  | _ => False

theorem namedTy_target {dst : Modules.Target} {cls : DeclClass} {args : List TArg} {sc : NameScope}
    (h : namedTy (.target dst cls) args sc = .named id ts cs fs) : TargetNames sc id dst := by
  cases dst with
  | decl r d =>
    show id = DeclId.ofRef sc.p.stdRoot r
    first
    | (simp only [namedTy, Ty.named.injEq] at h; exact h.1.symm)
    | exact (Ty.named.inj h).1.symm
  | prelude n dom =>
    show id = .prelude n
    by_cases hn : n = "Run"
    · subst hn
      first | (simp [namedTy] at h; done) | cases h
    · simp only [namedTy, Ty.named.injEq] at h
      exact h.1.symm
  | module n => first | (simp [namedTy] at h; done) | cases h
  | variant r d n => first | (simp [namedTy] at h; done) | cases h

/-- A nominal field starts with a name of a target, and is not one of
the two run spellings whose wrapper referentItems removes. The target
gives the type's identity. -/
theorem shape_head {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    (read : shapeTy sc pt s w = .ok (.named id ts cs fs)) :
    ∃ q k rest dst cls, w = .name q k :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target dst cls) ∧ referentItems sc pt s w = [w] ∧
      TargetNames sc id dst := by
  have arg : shapeArgs sc pt s false 1 w = .ok ([.ty (.named id ts cs fs)], []) := by
    unfold shapeTy at read
    split at read <;> cases read
    assumption
  let P := ∃ q k rest dst cls, w = Modules.WTok.name q k :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target dst cls) ∧ referentItems sc pt s w = [w] ∧
      TargetNames sc id dst
  suffices ∀ binding : DeclRef → DeclView → ItemElab (List TArg),
      ((shapeItems binding sc pt s false (w.length + 1) 1 w).run []).map Prod.fst =
        .ok ([.ty (.named id ts cs fs)], []) → P by
    unfold shapeArgs at arg
    exact this _ arg
  intro binding ok
  unfold P
  cases w with
  | nil => cases ok
  | cons tok rest =>
    rw [shapeItems.eq_def] at ok
    cases tok <;> dsimp only at ok
    case const c =>
      split at ok <;> cases ok
    case prim kw =>
      cases hp : primTy kw <;> rw [hp] at ok
      · cases ok
      · cases ok
        exact (primitive hp).elim
    case fnArg =>
      split at ok <;> cases ok
    case run =>
      obtain ⟨⟨es, tail⟩, memo, out⟩ := bind_result ok
      cases es with
      | nil => cases out
      | cons a es => cases es <;> cases a <;> cases out
    case name q k =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      cases e : lookup sc (typeNameUse q pt s) <;> rw [e] at ok
      · cases ok
      rename_i found
      obtain ⟨⟨as, tail⟩, memo, out⟩ := bind_result ok
      change Except.ok ([TArg.ty (namedTy found as sc)], tail) =
        (Except.ok ([TArg.ty (.named id ts cs fs)], []) : Except (Option Modules.Rejection) _) at out
      simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, TArg.ty.injEq] at out
      cases found with
      | «local» => cases out.1.1
      | target dst cls =>
        refine ⟨q, k, rest, dst, cls, rfl, e, ?_, namedTy_target out.1.1⟩
        rw [referentItems, e]
        split <;> try rfl
        have eq := out.1.1
        simp_all [namedTy]

/-! ## Group names and type names -/

theorem candidate_mem (x : Found) (xs acc : List Found)
    (mem : x ∈ xs.foldl (fun a y => if a.any (·.key == y.key) then a else a ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => exact .inl mem
  | cons y ys ih =>
    rw [List.foldl_cons] at mem
    rcases ih _ mem with here | rest
    · split at here
      · exact .inl here
      · rcases List.mem_append.mp here with old | last
        · exact .inl old
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp last)))
    · exact .inr (List.mem_cons_of_mem _ rest)

private theorem nominal_candidate {sc : NameScope} {n : String} {dst : Modules.Target} {c : DeclClass}
    (mem : Found.target dst c ∈ moduleCandidates sc .nominal n) :
    Modules.resolveName sc.pr sc.p sc.m sc.f .typeName n = some dst ∧
      c ∈ targetClasses sc.pr sc.l3 dst := by
  simp only [moduleCandidates, NameDomain.moduleDomains, List.append_nil] at mem
  have orig := (candidate_mem _ _ [] mem).resolve_left (by simp)
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp orig
  obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
  cases he
  obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
  obtain rfl := List.mem_singleton.mp hm
  exact ⟨found, (List.mem_filter.mp hcl).1⟩

def resolved (sc : NameScope) (q : Modules.Path) : Option Modules.Target :=
  match q.single? with
  | some n => Modules.resolveName sc.pr sc.p sc.m sc.f .typeName n
  | none => Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName q

theorem single_nonlabel {sc : NameScope} {u : NameUse} {n : String} {x : Found}
    (dom : (u.domain == .label) = false) (hs : u.path.single? = some n)
    (get : lookup sc u = .ok x) : sc.candidates u = [x] := by
  unfold lookup at get
  simp only [hs, dom, Bool.false_eq_true, ↓reduceIte] at get
  split at get
  · cases get
    assumption
  · split at get <;> cases get

theorem single_nominal {sc : NameScope} {u : NameUse} {n : String} {x : Found}
    (dom : u.domain = .nominal) (hs : u.path.single? = some n)
    (get : lookup sc u = .ok x) : sc.candidates u = [x] :=
  single_nonlabel (by rw [dom] <;> rfl) hs get

theorem target_source {sc : NameScope} {u : NameUse}
    (dom : u.domain = .nominal) {dst : Modules.Target} {c : DeclClass}
    (get : lookup sc u = .ok (.target dst c)) :
    resolved sc u.path = some dst ∧ c ∈ targetClasses sc.pr sc.l3 dst ∧ c ∈ u.admits := by
  unfold resolved
  cases hs : u.path.single? with
  | none =>
    unfold lookup at get
    simp only [hs, dom, NameDomain.moduleDomains] at get ⊢
    split at get <;> cases get
    rename_i eq
    have mem : Found.target dst c ∈ [Found.target dst c] := List.mem_cons_self
    rw [← eq] at mem
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨cl, hcl, he⟩ := List.mem_map.mp hc
    cases he
    obtain ⟨md, hm, found⟩ := List.mem_filterMap.mp ht
    obtain rfl := List.mem_singleton.mp hm
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hcl
    exact ⟨found, h1, by simpa using h2⟩
  | some n =>
    have alone := single_nominal dom hs get
    have mem : Found.target dst c ∈ sc.candidates u := by rw [alone]; simp
    simp only [NameScope.candidates, hs, dom] at mem
    obtain ⟨cand, adm⟩ := List.mem_filter.mp mem
    rcases List.mem_append.mp cand with loc | moduleCand
    · obtain ⟨l, _, he⟩ := List.mem_map.mp loc
      cases he
    · have valid := nominal_candidate moduleCand
      exact ⟨valid.1, valid.2, by simpa [Found.cls] using adm⟩

/-- A type and a group read the same nominal target. A declaration
cannot have both an ordinary type class and a group class. -/
theorem ordinary_target {sc : NameScope}
    {q : Modules.Path} {pt : Point} {s : Site} {dst : Modules.Target} {c : DeclClass}
    (get : lookup sc (typeNameUse q pt s) = .ok (.target dst c)) :
    groupTarget sc pt s q = none := by
  have type := target_source rfl get
  unfold groupTarget
  cases h : lookup sc (groupUse q pt s) with
  | error => rfl
  | ok found =>
    cases found with
    | «local» => rfl
    | target t cls =>
      have group := target_source rfl h
      have same : dst = t := Option.some.inj (type.1.symm.trans group.1)
      subst dst
      cases t with
      | decl r d =>
        have ct : c ∈ kindClasses d.kind := type.2.1
        have cg : cls ∈ kindClasses d.kind := group.2.1
        have atype : c ∈ [DeclClass.genericType, .nominalType] := type.2.2
        have agroup : cls ∈ [DeclClass.interface, .binding] := group.2.2
        cases hd : d.kind <;> simp [hd, kindClasses] at ct cg <;>
          simp_all <;> rfl
      | _ => rfl

end PartTypes

/-! ## Expansions at another site -/

section Sites

variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ws : List TyW} {xs : List Argument}

theorem group_site (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) :
    groupTarget sc pt s q = groupTarget sc pt default q := by
  rfl

theorem elabConst_at_site {c : Modules.ConstW} {a : CArg}
    (h : elabConst sc pt s c = .ok a) (t : Site) : elabConst sc pt t c = .ok a := by
  have same := PartTypes.const_site lookupByRoleOnly sc pt s t c
  rw [h] at same
  cases e : elabConst sc pt t c <;> rw [e] at same <;> cases same
  rfl

theorem shapeTy_at_site {ty : Ty} (ok : shapeTy sc pt s w = .ok ty) (t : Site) :
    shapeTy sc pt t w = .ok ty := by
  have same := PartTypes.shape_site lookupByRoleOnly sc pt s t w
  rw [ok] at same
  cases h : shapeTy sc pt t w <;> rw [h] at same <;> cases same
  rfl

-- A binding's expansion uses its argument span. SuppliesConst.binding
-- follows the same list at the declaration span, including earlier
-- siblings read by SuppliesConst.later.
theorem expansion_at (e : Expands sc pt s ws xs) (t : Site) :
    Expands sc pt t ws xs := by
  induction e with
  | nil => exact .nil _ _ _
  | append _ _ _ _ _ _ _ _ _ ih more => exact .append _ _ _ _ _ _ _ ih more
  | const _ _ _ _ _ ok => exact .const _ _ _ _ _ (elabConst_at_site ok t)
  | atom sc pt s w ty a plain read ne part =>
    refine .atom _ _ _ _ _ _ ?_ (shapeTy_at_site read t) ne part
    intro q k ts head
    rw [group_site, ← group_site sc pt s]
    exact plain q k ts head
  | nominal sc pt s q n rest _ _ _ _ _ _ plain take read _ ih =>
    rw [group_site] at plain
    exact .nominal _ _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans plain) take (shapeTy_at_site read t) ih
  | formal _ _ _ _ _ _ _ _ take found => exact .formal _ _ _ _ _ _ _ _ take found
  | function _ _ _ _ _ _ _ _ _ _ found ref valid take _ ih =>
    exact .function _ _ _ _ _ _ _ _ _ _ found ref valid take ih
  | boundMember _ _ _ _ _ _ _ _ _ _ found src _ selected kind ih =>
    exact .boundMember _ _ _ _ _ _ _ _ _ _ found src ih selected kind
  | binding _ _ _ _ _ _ _ _ _ _ _ _ group scope target dst nested kinds members entries _ _ =>
    rw [group_site] at group
    exact .binding _ _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group)
      scope target dst nested kinds members entries
  | group _ _ _ _ _ _ _ _ _ _ _ group take found =>
    rw [group_site] at group
    exact .group _ _ _ _ _ _ _ _ _ _ _ ((group_site _ _ _ _).trans group) take found

theorem read_site (sc : NameScope) (pt : Point) (s t : Site) (ws : List TyW) :
    FullArguments.read sc pt s ws = FullArguments.read sc pt t ws := by
  cases h : FullArguments.read sc pt t ws with
  | some xs =>
    rw [FullArguments.reads.exactly] at h ⊢
    exact expansion_at h s
  | none =>
    rw [FullArguments.absent] at h ⊢
    rintro ⟨xs, ex⟩
    exact h ⟨xs, expansion_at ex t⟩

theorem referent_site (sc : NameScope) (pt : Point) (s t : Site) (w : TyW) :
    referentItems sc pt s w = referentItems sc pt t w := by
  cases w with
  | nil => rfl
  | cons tok rest =>
    cases tok with
    | name q k =>
      simp only [referentItems]
      rw [lookupByRoleOnly sc (typeNameUse q pt s) (typeNameUse q pt t) rfl rfl rfl rfl]
    | _ => rfl

end Sites

/-! ## The shape of a full type -/

section Elaboration

variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {ws : List TyW} {xs : List Argument}

/-- A type that reads in full has a shape. -/
theorem elab_shape (read : elabTy sc pt s w = .ok t) :
    ∃ sh, shapeTy sc pt s w = .ok sh ∧ readTy sc pt s w sh = some t := by
  unfold elabTy at read
  cases hs : shapeTy sc pt s w with
  | error => simp only [hs] at read; cases read
  | ok sh =>
    simp only [hs] at read
    cases hr : readTy sc pt s w sh with
    | none => simp only [hr] at read; cases read
    | some u =>
      simp only [hr] at read
      cases read
      exact ⟨sh, rfl, hr⟩

theorem elab_of_shape {sh : Ty} (shape : shapeTy sc pt s w = .ok sh)
    (read : readTy sc pt s w sh = some t) : elabTy sc pt s w = .ok t := by
  simp only [elabTy, shape, read]

theorem elab_fails {e : Option Modules.Rejection} (shape : shapeTy sc pt s w = .error e) :
    elabTy sc pt s w = .error e := by
  simp only [elabTy, shape]

/-- A failed lookup is the shape reader's. -/
theorem elab_error {r : Modules.Rejection} :
    elabTy sc pt s w = .error (some r) ↔ shapeTy sc pt s w = .error (some r) := by
  unfold elabTy
  cases hs : shapeTy sc pt s w with
  | error e => simp only
  | ok sh =>
    simp only
    cases readTy sc pt s w sh <;> simp

private theorem readTy_site (sc : NameScope) (pt : Point) (s t : Site) (w : TyW) (sh : Ty) :
    readTy sc pt s w sh = readTy sc pt t w sh := by
  induction w generalizing sh with
  | nil => cases sh <;> simp only [readTy, read_site sc pt s t, referent_site sc pt s t]
  | cons tok rest ih =>
    cases tok <;> cases sh <;> simp only [readTy, read_site sc pt s t, referent_site sc pt s t, ih]

/-- A written type reads alike in two scopes that read each of its lists
alike. -/
theorem readTy_congr {a b : NameScope} (good : TyW → Prop)
    (keep : ∀ rest, good (.run :: rest) → good rest)
    (single : ∀ w, good w → FullArguments.read a pt s [w] = FullArguments.read b pt s [w])
    (inner : ∀ w, good w → FullArguments.read a pt s (referentItems a pt s w) =
      FullArguments.read b pt s (referentItems b pt s w)) (w : TyW) (sh : Ty) (ok : good w) :
    readTy a pt s w sh = readTy b pt s w sh := by
  induction w generalizing sh with
  | nil => cases sh <;> simp only [readTy, single _ ok, inner _ ok]
  | cons tok rest ih =>
    cases tok with
    | run => cases sh <;> simp only [readTy, single _ ok, ih _ (keep _ ok)]
    | _ => cases sh <;> simp only [readTy, single _ ok, inner _ ok]

theorem elabTy_at_site {ty : Ty} (ok : elabTy sc pt s w = .ok ty) (t : Site) :
    elabTy sc pt t w = .ok ty := by
  obtain ⟨sh, shape, read⟩ := elab_shape ok
  exact elab_of_shape (shapeTy_at_site shape t) ((readTy_site sc pt t s w sh).trans read)

theorem PartTypes.type_site (sc : NameScope) (pt : Point) (s t : Site) (w : TyW) :
    (elabTy sc pt s w).toOption = (elabTy sc pt t w).toOption := by
  cases h : elabTy sc pt s w with
  | ok => rw [elabTy_at_site h t]
  | error =>
    cases h' : elabTy sc pt t w with
    | error => rfl
    | ok =>
      have back := elabTy_at_site h' s
      rw [h] at back
      cases back

theorem elabTy_const_ne_ok (sc : NameScope) (pt : Point) (s : Site) (c : Modules.ConstW) (t : Ty) :
    elabTy sc pt s [.const c] ≠ .ok t := by
  intro h
  obtain ⟨_, shape, _⟩ := elab_shape h
  exact shapeTy_const_ne_ok _ _ _ _ _ shape

theorem elabTy_fnArg_ne_ok (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path)
    (n a : Nat) (rest : TyW) (t : Ty) : elabTy sc pt s (.fnArg q n a :: rest) ≠ .ok t := by
  intro h
  obtain ⟨_, shape, _⟩ := elab_shape h
  exact shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ shape

/-- No argument gives a run [TYPE-8]. -/
theorem typeParts_no_run {p : Bool} {e : Ty} : .run p e ∉ typeParts xs := by
  induction xs with
  | nil => simp [typeParts]
  | cons a xs ih =>
    rw [typeParts, List.mem_append]
    rintro (here | later)
    · cases a <;> simp [typePart] at here
    · exact ih later

private theorem one_type {t : Ty} {o : Option (List Argument)} {f : Ty → Ty}
    (h : (o.bind fun xs => match typeParts xs with
      | [e] => some (f e)
      | _ => none) = some t) :
    ∃ xs e, o = some xs ∧ typeParts xs = [e] ∧ f e = t := by
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i e eq
    cases h
    exact ⟨xs, e, hx, eq, rfl⟩
  · cases h

private theorem readTy_named {us : List Ty} {ds : List CArg} {gs : List FnTy}
    (full : readTy sc pt s w (.named id us ds gs) = some t) :
    ∃ xs, Expands sc pt s [w] xs ∧ typeParts xs = [t] := by
  have eq : readTy sc pt s w (.named id us ds gs) =
      (FullArguments.read sc pt s [w]).bind fun xs => match typeParts xs with
        | [e] => some e
        | _ => none := by
    cases w with
    | nil => rw [readTy]; rfl
    | cons tok rest => cases tok <;> rw [readTy] <;> rfl
  rw [eq] at full
  obtain ⟨xs, e, hx, one, rfl⟩ := one_type (f := fun t => t) full
  exact ⟨xs, FullArguments.reads.1 _ _ _ _ _ hx, one⟩

private theorem readTy_run {p : Bool} {e' : Ty} (full : readTy sc pt s w (.run p e') = some t) :
    ∃ b e, t = .run b e := by
  have paged {o : Option (List Argument)} (h : (o.bind fun xs => match typeParts xs with
      | [e] => some (Ty.run p e)
      | _ => none) = some t) : ∃ b e, t = .run b e := by
    obtain ⟨_, e, _, _, eq⟩ := one_type (f := fun e => .run p e) h
    exact ⟨p, e, eq.symm⟩
  cases w with
  | nil => simp only [readTy] at full; exact paged full
  | cons tok rest =>
    cases tok with
    | run =>
      rw [readTy] at full
      obtain ⟨e, _, eq⟩ := Option.map_eq_some_iff.mp full
      exact ⟨false, e, eq.symm⟩
    | _ => simp only [readTy] at full; exact paged full

private theorem readTy_atom {sh : Ty} (named : ∀ d us ds gs, sh ≠ .named d us ds gs)
    (run : ∀ p e, sh ≠ .run p e) : readTy sc pt s w sh = some sh := by
  cases sh with
  | named => exact (named _ _ _ _ rfl).elim
  | run => exact (run _ _ rfl).elim
  | _ =>
    cases w with
    | nil => rw [readTy] <;> simp
    | cons tok rest => cases tok <;> rw [readTy] <;> simp

/-- A nominal type is the application its name and its written items give. -/
theorem elab_named (read : elabTy sc pt s w = .ok (.named id ts cs fs)) :
    ∃ q n rest items xs, w = .name q n :: rest ∧ groupTarget sc pt s q = none ∧
      takeItems (rest.length + 1) n rest = some (items, []) ∧
      (∃ us ds gs, shapeTy sc pt s w = .ok (.named id us ds gs)) ∧
      Expands sc pt s items xs ∧ ts = typeParts xs ∧ cs = constants xs ∧ fs = fnParts xs := by
  obtain ⟨sh, shape, full⟩ := elab_shape read
  cases sh with
  | named d us ds gs =>
    obtain ⟨q, k, rest, dst, cls, rfl, get, _, _⟩ := PartTypes.shape_head shape
    have plain := PartTypes.ordinary_target get
    obtain ⟨xs, ex, one⟩ := readTy_named full
    rcases ex.name_inv plain with ⟨u, a, shape', atom, part, rfl⟩ |
        ⟨items, d', us', ds', gs', args, take, shape', inner, rfl⟩
    · cases shape.symm.trans shape'
      exact (atom _ _ _ _ rfl).elim
    · cases shape.symm.trans shape'
      simp only [typeParts, typePart, Option.toList_some, List.append_nil, List.cons.injEq,
        and_true, Ty.named.injEq] at one
      obtain ⟨rfl, rfl, rfl, rfl⟩ := one
      exact ⟨q, k, rest, items, args, rfl, plain, take, ⟨us, ds, gs, shape⟩, inner, rfl, rfl, rfl⟩
  | run p e =>
    obtain ⟨_, _, eq⟩ := readTy_run full
    cases eq
  | _ =>
    rw [readTy_atom (by simp) (by simp)] at full
    cases full

/-- A type with no arguments of its own is its shape. -/
theorem elab_atom (named : ∀ d us ds gs, t ≠ .named d us ds gs) (run : ∀ p e, t ≠ .run p e) :
    elabTy sc pt s w = .ok t ↔ shapeTy sc pt s w = .ok t := by
  constructor
  · intro read
    obtain ⟨sh, shape, full⟩ := elab_shape read
    cases sh with
    | named d us ds gs =>
      obtain ⟨xs, ex, one⟩ := readTy_named full
      obtain ⟨q, k, rest, dst, cls, rfl, get, _, _⟩ := PartTypes.shape_head shape
      rcases ex.name_inv (PartTypes.ordinary_target get) with ⟨u', a, shape', atom, part, rfl⟩ |
          ⟨items, d', us', ds', gs', args, take, shape', inner, rfl⟩
      · cases shape.symm.trans shape'
        exact (atom _ _ _ _ rfl).elim
      · simp only [typeParts, typePart, Option.toList_some, List.append_nil, List.cons.injEq,
          and_true] at one
        exact (named _ _ _ _ one.symm).elim
    | run p e =>
      obtain ⟨_, _, eq⟩ := readTy_run full
      exact (run _ _ eq).elim
    | _ =>
      rw [readTy_atom (by simp) (by simp)] at full
      cases full
      exact shape
  · intro shape
    exact elab_of_shape shape (readTy_atom named run)

theorem elab_param {j : Nat} : elabTy sc pt s w = .ok (.param j) ↔ shapeTy sc pt s w = .ok (.param j) :=
  elab_atom (by intros; simp) (by intros; simp)

/-- An atom's argument gives its type. -/
theorem elab_of_atom {a : Argument} (named : ∀ d us ds gs, t ≠ .named d us ds gs)
    (part : typePart a = some t) (shape : shapeTy sc pt s w = .ok t) : elabTy sc pt s w = .ok t := by
  refine (elab_atom named ?_).mpr shape
  rintro p e rfl
  cases a <;> cases part

/-- A contiguous run and its element elaborate together. -/
theorem elab_contiguous {e : Ty} {rest : TyW} (read : elabTy sc pt s rest = .ok e) :
    elabTy sc pt s (.run :: rest) = .ok (.run false e) := by
  obtain ⟨sh, shape, full⟩ := elab_shape read
  refine elab_of_shape (Scope.contiguous_shape shape) ?_
  rw [readTy, full]
  rfl

/-- The contiguous spelling elaborates only with the unpaged tag. -/
theorem elab_contiguous_inv {rest : TyW} (read : elabTy sc pt s (.run :: rest) = .ok t) :
    ∃ e, t = .run false e ∧ elabTy sc pt s rest = .ok e := by
  obtain ⟨sh, shape, full⟩ := elab_shape read
  obtain ⟨e', rfl, inner⟩ := Scope.contiguous shape
  rw [readTy] at full
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp full
  exact ⟨e, eq.symm, elab_of_shape inner he⟩

/-- The paged spelling is the prelude's `Run`, over the one type its items
give. -/
theorem elab_run {p : Bool} {e : Ty} (read : elabTy sc pt s w = .ok (.run p e)) :
    (∃ rest, w = .run :: rest) ∨
    ∃ q n rest items dom cls xs e', p = true ∧ w = .name q n :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls) ∧
      takeItems (rest.length + 1) n rest = some (items, []) ∧ referentItems sc pt s w = items ∧
      shapeTy sc pt s w = .ok (.run true e') ∧
      Expands sc pt s items xs ∧ typeParts xs = [e] := by
  obtain ⟨sh, shape, full⟩ := elab_shape read
  obtain ⟨p', e', rfl⟩ : ∃ p e', sh = .run p e' := by
    cases sh with
    | run p' e' => exact ⟨p', e', rfl⟩
    | named d us ds gs =>
      obtain ⟨xs, _, one⟩ := readTy_named full
      exact (typeParts_no_run (xs := xs) (by rw [one]; exact List.mem_cons_self)).elim
    | _ => rw [readTy_atom (by simp) (by simp)] at full; cases full
  cases w with
  | nil => cases shape
  | cons tok rest =>
    cases tok with
    | run => exact .inl ⟨rest, rfl⟩
    | const c =>
      have one := Scope.oneType shape
      simp only [shapeArgs, List.length_cons, shapeItems] at one
      split at one <;> cases one
    | fnArg q n a => exact (shapeTy_fnArg_ne_ok _ _ _ _ _ _ _ _ shape).elim
    | prim kw =>
      have one := Scope.oneType shape
      cases hp : primTy kw with
      | none =>
        simp [shapeArgs, shapeItems, hp] at one
        cases one
      | some u =>
        simp [shapeArgs, shapeItems, hp] at one
        unfold primTy at hp
        obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp hp
        split at hx <;> cases hx <;> cases one
    | name q n =>
      obtain ⟨found, args, get, eq⟩ := shapeTy_name shape
      obtain ⟨dom, cls, rfl, rfl⟩ : ∃ dom cls, found = .target (.prelude "Run" dom) cls ∧ p' = true := by
        unfold namedTy at eq
        split at eq <;> cases eq
        exact ⟨_, _, rfl, rfl⟩
      simp only [readTy] at full
      obtain ⟨xs, u, hx, one, eq'⟩ := one_type (f := fun e => .run true e) full
      cases eq'
      have ex := FullArguments.reads.1 _ _ _ _ _ hx
      have plain : groupTarget sc pt s q = none := PartTypes.ordinary_target get
      cases take : takeItems (rest.length + 1) n rest with
      | some pair =>
        obtain ⟨items, tail⟩ := pair
        cases tail with
        | nil =>
          have same : referentItems sc pt s (.name q n :: rest) = items := by
            simp only [referentItems, get, take]
          rw [same] at ex
          exact .inr ⟨q, n, rest, items, dom, cls, xs, e', rfl, rfl, get, take, same, shape, ex, one⟩
        | cons x tail =>
          have same : referentItems sc pt s (.name q n :: rest) = [.name q n :: rest] := by
            simp only [referentItems, get, take]
          rw [same] at ex
          rcases ex.name_inv plain with ⟨u, a, shape', _, part, rfl⟩ |
              ⟨_, _, _, _, _, _, _, shape', _, _⟩
          · cases shape.symm.trans shape'
            cases a <;> cases part
          · cases shape.symm.trans shape'
      | none =>
        have same : referentItems sc pt s (.name q n :: rest) = [.name q n :: rest] := by
          simp only [referentItems, get, take]
        rw [same] at ex
        rcases ex.name_inv plain with ⟨u, a, shape', _, part, rfl⟩ |
            ⟨_, _, _, _, _, _, _, shape', _, _⟩
        · cases shape.symm.trans shape'
          cases a <;> cases part
        · cases shape.symm.trans shape'

theorem elab_paged {e : Ty} (read : elabTy sc pt s w = .ok (.run true e)) :
    ∃ q n rest items dom cls xs e', w = .name q n :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target (.prelude "Run" dom) cls) ∧
      takeItems (rest.length + 1) n rest = some (items, []) ∧ referentItems sc pt s w = items ∧
      shapeTy sc pt s w = .ok (.run true e') ∧
      Expands sc pt s items xs ∧ typeParts xs = [e] := by
  rcases elab_run read with ⟨_, rfl⟩ | ⟨q, n, rest, items, dom, cls, xs, e', _, data⟩
  · obtain ⟨_, eq, _⟩ := elab_contiguous_inv read
    cases eq
  · exact ⟨q, n, rest, items, dom, cls, xs, e', data⟩

/-- A nominal's written items give its arguments. -/
theorem elab_nominal {q : Modules.Path} {n : Nat} {rest : TyW} {items : List TyW}
    {us : List Ty} {ds : List CArg} {gs : List FnTy}
    (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) n rest = some (items, []))
    (shape : shapeTy sc pt s (.name q n :: rest) = .ok (.named id us ds gs))
    (inner : Expands sc pt s items xs) :
    elabTy sc pt s (.name q n :: rest) = .ok (.named id (typeParts xs) (constants xs) (fnParts xs)) := by
  refine elab_of_shape shape ?_
  have ex : Expands sc pt s [.name q n :: rest] [.nominal id xs] :=
    .nominal _ _ _ _ _ _ _ _ _ _ _ _ plain take shape inner
  rw [readTy, (FullArguments.reads.exactly _ _ _ _ _).mpr ex]
  simp only [Option.bind_some, typeParts, typePart, Option.toList_some, List.append_nil]

/-- The one element of the prelude `Run`'s written items gives its referent. -/
theorem elab_referent {q : Modules.Path} {n : Nat} {rest : TyW} {p : Bool} {e e' : Ty}
    (shape : shapeTy sc pt s (.name q n :: rest) = .ok (.run p e'))
    (inner : Expands sc pt s (referentItems sc pt s (.name q n :: rest)) xs) (one : typeParts xs = [e]) :
    elabTy sc pt s (.name q n :: rest) = .ok (.run p e) := by
  refine elab_of_shape shape ?_
  simp only [readTy, (FullArguments.reads.exactly _ _ _ _ _).mpr inner, Option.bind_some, one]

/-- A written type whose item expands to one type argument is that type. -/
theorem elab_item {a : Argument} (ex : Expands sc pt s [w] [a]) (part : typePart a = some t)
    (plain : ∀ q n rest, w = .name q n :: rest → groupTarget sc pt s q = none) :
    elabTy sc pt s w = .ok t := by
  rcases ex.typed_inv part plain with ⟨shape, atom⟩ |
      ⟨q, n, rest, items, d, us, ds, gs, args, rfl, take, shape, inner, rfl⟩
  · exact elab_of_atom atom part shape
  · cases part
    exact elab_nominal (plain q n rest rfl) take shape inner

/-- The head of a type name fixes its shape and its type alike. -/
theorem elabTy_name {q : Modules.Path} {k : Nat} {rest : TyW}
    (h : elabTy sc pt s (.name q k :: rest) = .ok t) :
    ∃ found args, lookup sc (typeNameUse q pt s) = .ok found ∧
      shapeTy sc pt s (.name q k :: rest) = .ok (namedTy found args sc) := by
  obtain ⟨sh, shape, _⟩ := elab_shape h
  obtain ⟨found, args, get, rfl⟩ := shapeTy_name shape
  exact ⟨found, args, get, shape⟩

/-- A nominal field starts with a name of a target, and is not one of
the two run spellings whose wrapper referentItems removes. The target
gives the type's identity. -/
theorem PartTypes.named_head (read : elabTy sc pt s w = .ok (.named id ts cs fs)) :
    ∃ q k rest dst cls, w = .name q k :: rest ∧
      lookup sc (typeNameUse q pt s) = .ok (.target dst cls) ∧ referentItems sc pt s w = [w] ∧
      TargetNames sc id dst := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, shape⟩, _⟩ := elab_named read
  exact shape_head shape

end Elaboration

end Kernel.L3
