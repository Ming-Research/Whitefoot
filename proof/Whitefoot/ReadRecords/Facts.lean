module

public import Whitefoot.ReadRecords.Derived
public import Whitefoot.ReadRecords.Types

/-!
# What a reader leaves behind, and the paths it writes

`Fine` is what holds of everything a reader met: its uses are paths of its
own file, each name it met is one word or a use, and what it reports unread
is one of the three forms the view has no place for. `Within` puts the uses
in a record, where the source format looks for them.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof
open Modules (FileId RecordView Site Role WTok TyW ArgumentSites)
open L3.SourceRecord (token covered roleCovered tokensCovered covered_of_emitted typePath pathShape callablePath)

/-! ## What was met -/

/-- The forms the view has no place for. -/
def Reported : Form → Prop
  | .atomicStmt | .spawnCall | .entryPlace => True
  | _ => False

structure Fine (f : FileId) (m : Met) : Prop where
  uses : ∀ u ∈ m.uses, u.site.file = f ∧ u.kind.path?.isSome = true
  names : ∀ u ∈ m.names, ∀ dom q, u.kind = .path dom q → q.single?.isSome = true ∨ u ∈ m.uses
  unread : ∀ u ∈ m.unread, Reported u.form

theorem append_uses (a b : Met) : (a ++ b).uses = a.uses ++ b.uses := rfl
theorem append_names (a b : Met) : (a ++ b).names = a.names ++ b.names := rfl
theorem append_unread (a b : Met) : (a ++ b).unread = a.unread ++ b.unread := rfl

theorem fine_roots (f : FileId) (rs : List TypeRoot) : Fine f { roots := rs } :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem fine_empty (f : FileId) : Fine f {} := fine_roots f []

theorem fine_report {f : FileId} {u : Unread} (h : Reported u.form) : Fine f { unread := [u] } :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ m => by rw [List.mem_singleton.mp m]; exact h⟩

theorem Fine.append {f : FileId} {a b : Met} (ha : Fine f a) (hb : Fine f b) : Fine f (a ++ b) := by
  refine ⟨fun u h => ?_, fun u h dom q e => ?_, fun u h => ?_⟩
  · rw [append_uses] at h
    rcases List.mem_append.mp h with h | h
    · exact ha.uses u h
    · exact hb.uses u h
  · rw [append_names] at h
    rw [append_uses]
    rcases List.mem_append.mp h with h | h
    · exact (ha.names u h dom q e).imp id (List.mem_append_left _)
    · exact (hb.names u h dom q e).imp id (List.mem_append_right _)
  · rw [append_unread] at h
    rcases List.mem_append.mp h with h | h
    · exact ha.unread u h
    · exact hb.unread u h

theorem fine_join {f : FileId} {ms : List Met} (h : ∀ m ∈ ms, Fine f m) : Fine f (Met.join ms) := by
  refine ⟨fun u hu => ?_, fun u hu dom q e => ?_, fun u hu => ?_⟩
  · obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
    exact (h m hm).uses u hu
  · obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
    exact ((h m hm).names u hu dom q e).imp id fun x => List.mem_flatMap.mpr ⟨m, hm, x⟩
  · obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
    exact (h m hm).unread u hu

/-- The uses of what a reader met are uses of the record. -/
def Within (r : RecordView) (m : Met) : Prop := ∀ u ∈ m.uses, u ∈ r.uses

theorem within_append {r : RecordView} {a b : Met} : Within r (a ++ b) ↔ Within r a ∧ Within r b := by
  unfold Within
  rw [append_uses]
  constructor
  · exact fun h => ⟨fun u m => h u (List.mem_append_left _ m), fun u m => h u (List.mem_append_right _ m)⟩
  · rintro ⟨x, y⟩ u m
    rcases List.mem_append.mp m with m | m
    · exact x u m
    · exact y u m

theorem within_join {r : RecordView} {ms : List Met} : Within r (Met.join ms) ↔ ∀ m ∈ ms, Within r m := by
  constructor
  · exact fun h m hm u hu => h u (List.mem_flatMap.mpr ⟨m, hm, hu⟩)
  · intro h u hu
    obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
    exact h m hm u hu

/-! ## Lists of readings -/

/-- A list of nodes each of which gives a value: the values are theirs, and
what was met is what each met. -/
theorem gather_all {α : Type} {read : Tree → Got (Option α)} {ns : List Tree} {f : FileId}
    {P : α → Prop} {C : RecordView → α → Prop}
    (h : ∀ n ∈ ns, ∃ v, (read n).1 = some v ∧ Fine f (read n).2 ∧ P v ∧ ∀ r, Within r (read n).2 → C r v) :
    Fine f (gather read ns).2 ∧ (∀ v ∈ (gather read ns).1, P v) ∧
      ∀ r, Within r (gather read ns).2 → ∀ v ∈ (gather read ns).1, C r v := by
  refine ⟨fine_join fun m hm => ?_, fun v hv => ?_, fun r w v hv => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, fine, _⟩ := h n hn
    exact fine
  · obtain ⟨n, hn, e⟩ := List.mem_filterMap.mp hv
    obtain ⟨v', e', _, p, _⟩ := h n hn
    rw [e'] at e
    cases e
    exact p
  · obtain ⟨n, hn, e⟩ := List.mem_filterMap.mp hv
    obtain ⟨v', e', _, _, c⟩ := h n hn
    rw [e'] at e
    cases e
    exact c r (within_join.mp w _ (List.mem_map.mpr ⟨n, hn, rfl⟩))

theorem gather_nonempty {α : Type} {read : Tree → Got (Option α)} {ns : List Tree} {n : Tree} (hn : n ∈ ns)
    {v : α} (e : (read n).1 = some v) : (gather read ns).1 ≠ [] := by
  intro empty
  have : v ∈ (gather read ns).1 := List.mem_filterMap.mpr ⟨n, hn, e⟩
  rw [empty] at this
  cases this

/-! ## The spelling of a path -/

def Root (t : Tok) : Prop := t.text = "pkg" ∨ t.text = "std" ∨ Word t .ident

/-- What stands before a path's last name: nothing, or a root and lowercase
names [GRAM-3, GRAM-5]. -/
def Front : List Tok → Prop
  | [] => True
  | r :: rest => Root r ∧ ∀ y ∈ rest, Word y .ident

theorem Root.notTypeId {t : Tok} (h : Root t) : Modules.isTypeId t.text = false := by
  rcases h with e | e | h
  · rw [e]; decide +kernel
  · rw [e]; decide +kernel
  · exact h.notTypeId

theorem pathOf_front {r x : Tok} {rest : List Tok} (h : Root r) :
    pathOf (r :: rest ++ [x]) = rootedPath r (rest ++ [x]) := by
  cases rest <;> simp [pathOf, h.notTypeId]

theorem rooted_comps (r x : Tok) (rest : List Tok) :
    (rootedPath r (rest ++ [x])).comps = rest.map (·.text) ++ [x.text] := by
  simp [rootedPath]

theorem rooted_root {r : Tok} (h : Root r) (ts : List Tok) :
    (rootedPath r ts).root = .pkg ∨ (rootedPath r ts).root = .std ∨
      ∃ s, (rootedPath r ts).root = .ident s ∧ token [.ident] s = true := by
  unfold rootedPath
  dsimp only
  by_cases p : (r.text == "pkg") = true
  · rw [ite_eq_left p]; exact .inl rfl
  · rw [ite_eq_right p]
    by_cases s : (r.text == "std") = true
    · rw [ite_eq_left s]; exact .inr (.inl rfl)
    · rw [ite_eq_right s]
      rcases h with e | e | w
      · simp [e] at p
      · simp [e] at s
      · exact .inr (.inr ⟨_, rfl, token_of w (by simp)⟩)

theorem rooted_single {r : Tok} (h : Root r) (ts : List Tok) : (rootedPath r ts).single? = none := by
  unfold Modules.Path.single?
  rcases rooted_root h ts with e | e | ⟨s, e, _⟩ <;> rw [e]

theorem rooted_shape {r x : Tok} {rest : List Tok} (h : Root r) (mid : ∀ y ∈ rest, Word y .ident)
    (last : Word x .ident ∨ Word x .typeid) : pathShape (rootedPath r (rest ++ [x])) = true := by
  have tail : ((rootedPath r (rest ++ [x])).comps.dropLast.all (token [.ident]) &&
      (rootedPath r (rest ++ [x])).comps.getLast?.any (token [.ident, .typeid])) = true := by
    rw [rooted_comps, List.dropLast_concat, List.getLast?_concat]
    simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun s hs => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
      exact token_of (mid y hy) (by simp)
    · rcases last with w | w <;> exact token_of w (by simp)
  unfold pathShape
  rcases rooted_root h (rest ++ [x]) with e | e | ⟨s, e, t⟩ <;> rw [e]
  · simpa using tail
  · simpa using tail
  · simp only [t, Bool.true_and]
    exact tail

theorem pathOf_single (x : Tok) : (pathOf [x]).single? = some x.text := rfl

theorem front_shape {pre : List Tok} {x : Tok} (h : Front pre) (last : Word x .ident ∨ Word x .typeid) :
    pathShape (pathOf (pre ++ [x])) = true := by
  cases pre with
  | nil =>
    have : token [.ident, .typeid, .opname] x.text = true := by
      rcases last with w | w <;> exact token_of w (by simp)
    simpa [pathOf, pathShape, Modules.Path.single?] using this
  | cons r rest =>
    rw [pathOf_front h.1]
    exact rooted_shape h.1 h.2 last

theorem front_last {pre : List Tok} {x : Tok} (h : Front pre) :
    (pathOf (pre ++ [x])).comps.getLast? = some x.text := by
  cases pre with
  | nil => rfl
  | cons r rest => rw [pathOf_front h.1, rooted_comps, List.getLast?_concat]

theorem front_type {pre : List Tok} {x : Tok} (h : Front pre) (last : Word x .typeid) :
    typePath (pathOf (pre ++ [x])) = true := by
  unfold typePath
  rw [front_shape h (.inr last), front_last h]
  simpa using last.typeId

/-- An ordinary function's path has no group before its name. -/
theorem front_ordinary {pre : List Tok} {x : Tok} (h : Front pre) :
    (pathOf (pre ++ [x])).memberQualifier? = none := by
  cases pre with
  | nil => rfl
  | cons r rest =>
    rw [pathOf_front h.1]
    unfold Modules.Path.memberQualifier?
    rw [rooted_comps, List.dropLast_concat]
    split
    · rfl
    · split
      · rename_i t
        cases hl : (rest.map (·.text)).getLast? with
        | none => rw [hl] at t; cases t
        | some s =>
          rw [hl] at t
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hl)
          rw [Option.any_some, (h.2 y hy).notTypeId] at t
          cases t
      · rfl

/-- A member written after a group's name leaves the group's path. -/
theorem front_member {pre : List Tok} {x m : Tok} (h : Front pre) (g : Word x .typeid) :
    (pathOf (pre ++ [x, m])).memberQualifier? = some (pathOf (pre ++ [x])) ∧
      (pathOf (pre ++ [x, m])).comps.getLast? = some m.text := by
  cases pre with
  | nil =>
    have e : pathOf ([] ++ [x, m]) = ⟨.here, [x.text, m.text]⟩ := by simp [pathOf, g.typeId]
    rw [e]
    refine ⟨?_, rfl⟩
    simp [Modules.Path.memberQualifier?, g.typeId, pathOf]
  | cons r rest =>
    have e : pathOf (r :: rest ++ [x, m]) = rootedPath r ((rest ++ [x]) ++ [m]) := by
      have := pathOf_front (x := m) (rest := rest ++ [x]) h.1
      simpa using this
    rw [e, pathOf_front h.1]
    constructor
    · unfold Modules.Path.memberQualifier?
      rw [rooted_comps, List.dropLast_concat]
      simp [g.typeId, rootedPath]
    · rw [rooted_comps, List.getLast?_concat]

/-! ## Uses of paths -/

theorem pathUse_fine (w : Where) (dom : Modules.Domain) (q : Modules.Path) {site : Site} (hs : site.file = w.file) :
    Fine w.file (pathUse w dom q site) := by
  unfold pathUse
  cases hq : q.single?.isSome with
  | true =>
    refine ⟨fun _ h => (by simp at h), fun u h dom' q' e => ?_, fun _ h => (by cases h)⟩
    rw [List.mem_singleton.mp h] at e
    cases e
    exact .inl hq
  | false =>
    refine ⟨fun u h => ?_, fun u h _ _ _ => ?_, fun _ h => (by cases h)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h
      rw [h]
      exact ⟨hs, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact .inr h

theorem nameUse_fine (w : Where) (dom : Modules.Domain) (t : Tok) : Fine w.file (nameUse w dom t) :=
  pathUse_fine w dom _ rfl

theorem covered_single {f : FileId} {r : RecordView} {dom : Modules.Domain} {q : Modules.Path}
    (h : q.single?.isSome = true) : covered f r dom q = true := by
  unfold covered
  rw [h, Bool.true_or]

theorem pathUse_covered {w : Where} {dom : Modules.Domain} {q : Modules.Path} {site : Site} {r : RecordView}
    (hs : site.file = w.file) (h : Within r (pathUse w dom q site)) : covered w.file r dom q = true := by
  cases hq : q.single?.isSome with
  | true => exact covered_single hq
  | false =>
    refine covered_of_emitted (uses := (pathUse w dom q site).uses)
      (u := { kind := .path dom q, role := w.role, site }) h ?_ hs rfl
    simp [pathUse, hq]

theorem Fine.covers {f : FileId} {m : Met} (h : Fine f m) {r : RecordView} (w : Within r m) {u : Modules.Use}
    (hu : u ∈ m.names) {dom : Modules.Domain} {q : Modules.Path} (e : u.kind = .path dom q) :
    covered f r dom q = true := by
  rcases h.names u hu dom q e with s | s
  · exact covered_single s
  · exact covered_of_emitted w s (h.uses u s).1 e

theorem role_type (f : FileId) (r : RecordView) (q : Modules.Path) :
    roleCovered f r (typeNameUse q none default) = covered f r .typeName q := by
  simp [roleCovered, typeNameUse, NameDomain.qualifiedDomains, NameDomain.moduleDomains]

theorem role_group (f : FileId) (r : RecordView) (q : Modules.Path) :
    roleCovered f r (groupUse q none default) = covered f r .typeName q := by
  simp [roleCovered, groupUse, NameDomain.qualifiedDomains, NameDomain.moduleDomains]

theorem role_function (f : FileId) (r : RecordView) (q : Modules.Path) :
    roleCovered f r (fnArgUse q none default) = covered f r .callable q := by
  have a : ([DeclClass.function, .fnParam].any fun c => c.useClass == .callable) = true := by decide
  have b : ([DeclClass.function, .fnParam].any fun c => c.useClass == .value) = false := by decide
  simp only [roleCovered, fnArgUse, NameDomain.qualifiedDomains, NameDomain.moduleDomains, List.filter, a, b,
    List.all_cons, List.all_nil, Bool.and_true]

/-! ## The parts of a callee -/

/-- What the names of a callee are [GRAM-5]: a path to a group's or a type's
own name, with a member after it or none; or a function's path; or an
operation's name alone. -/
inductive Parts (c : CalleeParts) : Prop where
  | group {k : Tree} {x : Tok} : c.pack = some k → Good k → k.prod = "pack_use" → packName k = [x] →
      Word x .typeid → Front c.names → (∀ m ∈ c.member, Word m .ident ∨ Word m .typeid) → Parts c
  | function {pre : List Tok} {x : Tok} : c.pack = none → c.member = none → c.names = pre ++ [x] → Front pre →
      Word x .ident → Parts c
  | operation {x : Tok} : c.pack = none → c.member = none → c.names = [x] → Word x .opname → Parts c

/-- A callee's path as a function argument and a binding entry read it. -/
theorem Parts.callable {c : CalleeParts} (h : Parts c) {n : Nat} (none' : c.pack = none → n = 0) :
    callablePath (pathOf c.whole) n = true := by
  cases h with
  | @group k x pk _ _ name word front member =>
    have hp : c.path = c.names ++ [x] := by simp [CalleeParts.path, pk, name]
    cases hm : c.member with
    | none =>
      have hw : c.whole = c.names ++ [x] := by simp [CalleeParts.whole, hp, hm]
      rw [hw]
      unfold callablePath
      rw [front_ordinary front, front_shape front (.inr word), front_last front]
      simp [word.typeId]
    | some m =>
      have hw : c.whole = c.names ++ [x, m] := by simp [CalleeParts.whole, hp, hm]
      obtain ⟨q, last⟩ := front_member (m := m) front word
      rw [hw]
      unfold callablePath
      rw [q, last]
      simp only [front_type front word, Bool.true_and, Option.any_some]
      rcases member m (by simp [hm]) with w | w <;> exact token_of w (by simp)
  | @function pre x pk hm names front word =>
    have hw : c.whole = pre ++ [x] := by simp [CalleeParts.whole, CalleeParts.path, pk, hm, names]
    rw [hw, none' pk]
    unfold callablePath
    rw [front_ordinary front, front_shape front (.inl word)]
    rfl
  | @operation x pk hm names word =>
    have hw : c.whole = [x] := by simp [CalleeParts.whole, CalleeParts.path, pk, hm, names]
    rw [hw, none' pk]
    have : token [.ident, .typeid, .opname] x.text = true := token_of word (by simp)
    simpa [callablePath, pathOf, Modules.Path.memberQualifier?, pathShape, Modules.Path.single?] using this

theorem lookup_fine (w : Where) (c : CalleeParts) (b : Bool) : Fine w.file (c.lookup w b) := pathUse_fine w _ _ rfl

/-- The path of a call's callee, in the domain its last name selects. -/
theorem Parts.coversCall {c : CalleeParts} (_ : Parts c) {w : Where} {r : RecordView}
    (hw : Within r (c.lookup w)) :
    covered w.file r (if c.pack.isSome then .typeName else .callable) (pathOf c.path) = true :=
  pathUse_covered (w := w) rfl hw

theorem Parts.covers {c : CalleeParts} (h : Parts c) {w : Where} {r : RecordView}
    (hw : Within r (c.lookup w true)) :
    roleCovered w.file r (fnArgNameUse (pathOf c.whole) none default) = true := by
  have cov := pathUse_covered (w := w) rfl hw
  unfold fnArgNameUse
  have ordinary : ∀ {pre : List Tok} {x : Tok}, c.member = none → c.path = pre ++ [x] → Front pre →
      roleCovered w.file r (match (pathOf c.whole).memberQualifier? with
        | some g => groupUse g none default
        | none => fnArgUse (pathOf c.whole) none default) = true := by
    intro pre x hm hp front
    have hw : c.whole = pre ++ [x] := by simp [CalleeParts.whole, hp, hm]
    rw [hw, front_ordinary front]
    dsimp only
    rw [role_function, ← hp]
    simpa [hm] using cov
  cases h with
  | @group k x pk _ _ name word front _ =>
    have hp : c.path = c.names ++ [x] := by simp [CalleeParts.path, pk, name]
    cases hm : c.member with
    | none => exact ordinary hm hp front
    | some m =>
      have hw : c.whole = c.names ++ [x, m] := by simp [CalleeParts.whole, hp, hm]
      rw [hw, (front_member (m := m) front word).1]
      dsimp only
      rw [role_group, ← hp]
      simpa [hm] using cov
  | @function pre x pk hm names front _ => exact ordinary (pre := pre) (x := x) hm (by simp [CalleeParts.path, pk, names]) front
  | @operation x pk hm names _ =>
    exact ordinary (pre := []) (x := x) hm (by simp [CalleeParts.path, pk, names]) trivial

end Kernel.ReadRecords
