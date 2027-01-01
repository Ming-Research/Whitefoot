module

public import Whitefoot.ChapterSettingProof.Inside
public import Whitefoot.ChapterSettingProof.TableRows

/-! # Operation table laws of the chapters' setting -/

@[expose] public section


namespace Kernel

/-- A law holds of the chapters' setting over every lawful input. -/
def ChapterLaw (P : StateSetting → Prop) : Prop := ∀ I : ChapterInput, I.Lawful → P I.chapterSetting

/-! ## The operation table's rows (#2085) -/

/-- The facts a row states of its result hold of the value the operation gives. -/
def ChapterRowFacts : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term) (ws : List Owned) (z : Owned)
      (f : RelFrame σ.toRelSetting),
    σ.apply r ws = some z → args.mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned) →
    evalVal σ.toRelSetting f res = some (Val.ofOwned z) →
    ∀ rel ∈ σ.rowFacts r args res, evalRel σ.toRelSetting f rel = some true

/-- A row marked commutative gives one value for both orders of its operands. -/
def ChapterRowCommutes : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (x y : Owned), σ.commutes r = true → σ.apply r [y, x] = σ.apply r [x, y]

/-- A comparison's row gives the truth of the relation it is read as, at two
values of one type [OP-17]. -/
def ChapterRowCmp : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (op : Cmp) (x y z : Owned) (a b : Term) (f : RelFrame σ.toRelSetting),
    σ.rowCmp r = some op → σ.apply r [x, y] = some z →
    (∃ ty, σ.typed x ty = true ∧ σ.typed y ty = true) →
    evalVal σ.toRelSetting f a = some (Val.ofOwned x) → evalVal σ.toRelSetting f b = some (Val.ofOwned y) →
    ∃ t, evalRel σ.toRelSetting f (.cmp op a b) = some t ∧ z = Owned.bool t

/-- A row of truth values gives the value its truth table does. -/
def ChapterRowTruth : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (k : TruthRow) (ws : List Owned) (z : Owned),
    σ.rowTruth r = some k → σ.apply r ws = some z →
    ∃ bs t, ws = bs.map Owned.bool ∧ k.apply bs = some t ∧ z = Owned.bool t

/-- A query's row gives the truth of the relation that names it, where the
relation reads each operand at the type of its value (`ReadTyped`). -/
def ChapterRowQuery : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (ws : List Owned) (z : Owned) (args : Terms) (f : RelFrame σ.toRelSetting),
    σ.rowQuery r = true → σ.apply r ws = some z → evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    (∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) →
    ∃ t, evalRel σ.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t

/-- A relation over a row reads the value the state's row of that name gives of
the same operands, each at the type of its value (`ReadTyped`) [OP-17]. -/
def ChapterRowValue : Prop := ChapterLaw fun σ =>
  ∀ (r q : String) (tys : List String) (ws : List Owned) (z : Owned) (args : Terms) (f : RelFrame σ.toRelSetting),
    σ.rowKey r = some (q, tys) → σ.apply r ws = some z →
    evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    (∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) →
    evalVal σ.toRelSetting f (.row q tys args) = some (Val.ofOwned z)

/-- A row's facts name only its operands and its result. -/
def ChapterRowFactsNames : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term), ∀ rel ∈ σ.rowFacts r args res,
    ∀ x ∈ rel.names, x ∈ args.flatMap Term.names ∨ x ∈ res.names

/-- A row's facts are stable where its operands and its result are. -/
def ChapterRowFactsStable : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term),
    args.all Term.stable = true → res.stable = true → ∀ rel ∈ σ.rowFacts r args res, rel.stable = true

namespace ChapterInput

variable {I : ChapterInput}

theorem apply_table (r : String) (ws : List Owned) :
    I.chapterSetting.apply r ws = TableRows.tableRow r ws := rfl

private theorem owned_type {v : Owned} {ty : MT} (h : I.typed v ty = true) :
    ∃ t, ty = .owned t := by
  cases ty with
  | owned t => exact ⟨t, rfl⟩
  | _ => exact (Bool.false_ne_true h).elim

theorem int_type {ty : MT} {b : Nat} {s : Bool} {z : Int}
    (h : I.typed (.int b s z) ty = true) : ty = .owned (.int b s) := by
  obtain ⟨t, rfl⟩ := owned_type h
  have fit : (t == Ty.int b s && inRange b s z) = true := proper_of_typed h
  have eq := (Bool.and_eq_true_iff.mp fit).1
  cases t with
  | int w sign =>
    change (w == b && sign == s) = true at eq
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rfl
  | _ => exact (Bool.false_ne_true eq).elim

theorem typed_integer {v : Owned} {b : Nat} {s : Bool}
    (h : I.typed v (.owned (.int b s)) = true) : ∃ z, v = .int b s z := by
  cases v with
  | int w sign z =>
    cases int_type h
    exact ⟨z, rfl⟩
  | handle _ =>
    have bad : ((rowOf I.inv (.int b s)).release == .handle) = true := h
    have release : (rowOf I.inv (.int b s)).release = .no := by
      unfold rowOf
      split <;> first | contradiction | rfl
    rw [release] at bad
    cases bad
  | _ => exact (Bool.false_ne_true h).elim

private theorem read_back {w : Owned} {u : Ty} (h : I.typed w (.owned u) = true) :
    valAt u (Val.ofOwned w) = some w := by
  rcases TableRows.int_or_other w with ⟨b, s, z, rfl⟩ | other
  · cases int_type h
    rfl
  · rw [other]
    cases u <;> rfl

private theorem reads_back (f : RelFrame I.chapterSetting.toRelSetting) (t : Term) (w : Owned)
    (h : ReadTyped I.chapterSetting f t w) : ∃ (ty : MT) (u : Ty),
      typeOf I.chapterSetting.toRelSetting f.tyOf t = some ty ∧ MT.ownedTy? ty = some u ∧
        valAt u (Val.ofOwned w) = some w := by
  obtain ⟨ty, typed, known | ⟨b, s, z, rfl, rfl⟩⟩ := h
  · obtain ⟨u, rfl⟩ := owned_type (I := I) (ty := ty) typed
    exact ⟨_, u, known, rfl, read_back (I := I) typed⟩
  · exact ⟨MT.owned (.int b s), .int b s, by simp only [typeOf]; rfl, rfl, rfl⟩

theorem rowFacts : ChapterRowFacts := by
  intro I _ r args res ws z f app vals hr
  rw [apply_table] at app
  exact TableRows.exact_facts app vals hr

theorem rowCommutes : ChapterRowCommutes := by
  intro I _ r x y h
  exact TableRows.commutes x y h

theorem rowCmp : ChapterRowCmp := by
  intro I _ r op x y z a b f h app one ha hb
  obtain ⟨ty, tx, ty_⟩ := one
  have width : ∀ {u v : Owned} {w s}, I.typed u ty = true → I.typed v ty = true →
      (∃ m, u = .int w s m) → ∃ n, v = .int w s n := by
    rintro u v w s hu hv ⟨m, rfl⟩
    cases int_type hu
    exact typed_integer hv
  exact TableRows.cmp_row (r := r) h app (fun _ _ => ⟨width tx ty_, width ty_ tx⟩) ha hb

theorem rowTruth : ChapterRowTruth := by
  intro I _ r k ws z h app
  exact TableRows.truth_row (r := r) h app

theorem rowQuery : ChapterRowQuery := by
  intro I _ r ws z args f h app vals typed
  refine TableRows.query_row (σ := I.chapterSetting) (own := MT.ownedTy?) (fun name ats vs => ?_)
    (reads_back f) h h app vals typed
  show (match ([] : List MT).mapM MT.ownedTy?, List.mapM (m := Option) MT.ownedTy? ats with
    | some ts, some us => opRowValue name ts us vs
    | _, _ => none) = _
  rw [show ([] : List MT).mapM MT.ownedTy? = some [] from rfl]
  cases read : List.mapM (m := Option) MT.ownedTy? ats <;>
    show _ = Option.bind (List.mapM (m := Option) MT.ownedTy? ats) _ <;> rw [read] <;> rfl

private theorem named_types : ∀ (tys : List String) (ts : List Ty), tys.mapM numTyNamed? = some ts →
    tys.mapM (fun s => (numTyNamed? s).map MT.owned) = some (ts.map MT.owned) ∧
      List.mapM (m := Option) MT.ownedTy? (ts.map MT.owned) = some ts
  | [], ts, h => by
    cases (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  | s :: tys, ts, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, ht, h⟩ := rel_bind_some h
    obtain ⟨ts', hts, h⟩ := rel_bind_some h
    cases (Option.some.inj h)
    obtain ⟨h1, h2⟩ := named_types tys ts' hts
    constructor
    · rw [List.mapM_cons, ht, h1]
      rfl
    · rw [List.map_cons, List.mapM_cons, h2]
      rfl

theorem rowValue : ChapterRowValue := by
  intro I _ r q tys ws z args f key app vals typed
  have key : rowKeyParts r = (q, tys) := Option.some.inj key
  have app : (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = some z := app
  rw [key] at app
  obtain ⟨o, ts, spelled, hts, ap⟩ := TableRows.tableOperation_at app
  obtain ⟨ats, us, hats, hus, len, hws⟩ :=
    TableRows.operands_read (σ := I.chapterSetting) (own := MT.ownedTy?) (reads_back f) args ws vals typed
  obtain ⟨named, back⟩ := named_types tys ts hts
  have named : tys.mapM I.chapterSetting.toRelSetting.named = some (ts.map MT.owned) := named
  have hus : List.mapM (m := Option) MT.ownedTy? ats = some us := hus
  simp only [evalVal, named, hats, vals]
  show (match List.mapM (m := Option) MT.ownedTy? (ts.map MT.owned), List.mapM (m := Option) MT.ownedTy? ats with
    | some ts, some us => opRowValue q ts us (ws.map Val.ofOwned)
    | _, _ => none) = _
  rw [back, hus]
  exact TableRows.value_row spelled ap len hws

/-- A value of a float type is a float of its width [TYPE-12]. -/
theorem floatValues (w : Owned) (ty : I.chapterSetting.Ty) (n : Nat) (typed : I.chapterSetting.typed w ty = true)
    (width : I.chapterSetting.floatOf ty = some n) : ∃ b, w = .float n b := by
  obtain ⟨t, rfl⟩ := owned_type (I := I) (ty := ty) typed
  have shape : t = .float n := by
    cases t with
    | float m =>
      cases (Option.some.inj width)
      rfl
    | _ => cases width
  subst shape
  have h : I.typed w (.owned (.float n)) = true := typed
  cases w with
  | float m b =>
    have fit : (Ty.float n == Ty.float m && (FloatFmt.ofWidth? m).any fun f => isFloatValue f b) = true :=
      proper_of_typed h
    have same : (n == m) = true := (Bool.and_eq_true_iff.mp fit).1
    exact ⟨b, by rw [beq_iff_eq.1 same]⟩
  | int b s z => cases int_type h
  | handle _ =>
    have bad : ((rowOf I.inv (.float n)).release == .handle) = true := h
    have release : (rowOf I.inv (.float n)).release = .no := by
      unfold rowOf
      split <;> first | contradiction | rfl
    rw [release] at bad
    cases bad
  | _ => exact (Bool.false_ne_true h).elim

theorem rowFactsNames : ChapterRowFactsNames := fun _ _ => TableRows.exact_names

theorem rowFactsStable : ChapterRowFactsStable := fun _ _ => TableRows.exact_stable

end ChapterInput
end Kernel
