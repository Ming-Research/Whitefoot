module

public import Whitefoot.WalkAtLaunch
public import Whitefoot.ReadValues

/-!
# What an entry stands for where its statement reads the place (PAR-1, PAR-2)

`Selected` is a place that a row read, by the steps of a resolved place of the
statement and the numbers its offsets had. Its first offsets are those of the
reference the place goes through, if any, and the others are read by the row.
`Selected.reads` and `Selected.fixed` give the one valuation that holds both,
and `Selected.denotes` concludes that the entry stands for the place read, under
any values that such a valuation is among: of a member that runs alone
(`visit_value`, `alone_value`) or in order (`ordered_value`). A binding read
whole has no offset and begins where it stands (`binding_denotes`).
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection (Readable Ordinary homesOf names)

/-! ## One valuation -/

/-- The offsets before number `n` as `v` has them, and from there on these numbers. -/
def extended (v : Valuation) (n : Nat) (ks : List Nat) : Valuation
  | .at i => if i < n then v (.at i) else ks[i - n]?.getD 0
  | s => v s

theorem extended_old {v : Valuation} {n j : Nat} {ks : List Nat} (lt : j < n) :
    extended v n ks (.at j) = v (.at j) := ite_eq_left lt

theorem extended_numbers (v : Valuation) (n : Nat) (ks : List Nat) : Numbers (extended v n ks) n ks := by
  intro j k at_
  show (if n + j < n then v (.at (n + j)) else ks[n + j - n]?.getD 0) = k
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, at_]
  rfl

/-! ## The offsets the row reads -/

section Offsets

variable {c : FnReads} {get : Place → Option Held} {p : SPos} {act : ActId} {t : Tree} {entry : Bool}
  {target : Option TargetPlace} {r : ResolvedPlace} {d : Place}

theorem offset_kind {a : Tree} {o : SiteOffset} (is : c.offsetOf p entry a = some o) :
    (∃ n, o = .lit n) ∨ ∃ b, o = .value b p := by
  unfold FnReads.offsetOf at is
  split at is
  · split at is
    · exact .inl ⟨_, (Option.some.inj is).symm⟩
    · cases is
  · obtain ⟨b, _, is⟩ := Option.bind_eq_some_iff.mp is
    split at is
    · exact .inr ⟨b, (Option.some.inj is).symm⟩
    · cases is
  · cases is

/-- Each offset the row adds is a number or a binding at this statement, and the
row read its number. -/
theorem Selected.offset (S : Selected get c p act t target r d) (read : c.readFrom p t target entry = some r)
    {j : Nat} {o : SiteOffset} (hit : S.os[j]? = some o) :
    ∃ k, S.ks[j]? = some k ∧ Valued get act o k ∧ ((∃ n, o = .lit n) ∨ ∃ b, o = .value b p) := by
  obtain ⟨os, eq, each⟩ := read_offsets S.begins read
  have same : os = S.os := List.append_cancel_left (eq.symm.trans S.adds.offsets)
  subst same
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hit
  have at_ : S.ks[j]? = some (S.ks[j]'(by rw [S.count]; exact lt)) := List.getElem?_eq_getElem _
  obtain ⟨_, _, a, _, is⟩ := each o (List.mem_of_getElem? hit)
  exact ⟨_, at_, S.values j o _ hit at_, offset_kind is⟩

/-- The place's offsets with their numbers under the one valuation: one of the
reference's, as `v` has it, or one the row added. -/
theorem Selected.each (S : Selected get c p act t target r d) (read : c.readFrom p t target entry = some r)
    (v : Valuation) {i : Nat} {o : SiteOffset} (hit : r.offsets[i]? = some o) :
    (S.start.offsets[i]? = some o ∧ extended v S.start.offsets.length S.ks (.at i) = v (.at i)) ∨
      Valued get act o (extended v S.start.offsets.length S.ks (.at i)) ∧
        ((∃ n, o = .lit n) ∨ ∃ b, o = .value b p) := by
  rw [S.adds.offsets] at hit
  by_cases lt : i < S.start.offsets.length
  · rw [List.getElem?_append_left lt] at hit
    exact .inl ⟨hit, extended_old lt⟩
  · rw [List.getElem?_append_right (by omega)] at hit
    obtain ⟨k, at_, valued, kind⟩ := S.offset read hit
    have num := extended_numbers v S.start.offsets.length S.ks _ _ at_
    rw [show S.start.offsets.length + (i - S.start.offsets.length) = i by omega] at num
    rw [num]
    exact .inr ⟨valued, kind⟩

end Offsets

/-! ## The values the readings ask -/

section Values

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger} {m₀ u : Machine SourcePt}
  {f g : Frame SourcePt} {x : MemberCtx} {q : SourcePt} {st : Strand SourcePt} {t : Tree}
  {target : Option TargetPlace} {r : ResolvedPlace} {d : Place} {v : Valuation} {entry : Bool} {i : Nat}

/-- The offsets fixed before the launch have their number there, where those of
the reference do. -/
theorem Selected.fixed (S : Selected (seenBy st u.store q g.act) x.toFnReads q.pos g.act t target r d)
    (read : x.readFrom q.pos t target entry = some r)
    (old : ∀ j o, S.start.offsets[j]? = some o → (x.name q.pos r).localOffset o = false →
      launchOffset (launchLedger c env m₀ f history) f.act o = some (v (.at j))) :
    FixedBefore c env history m₀ f (x.name q.pos r) (extended v S.start.offsets.length S.ks) := by
  intro j o hit far
  rcases S.each read v hit with ⟨first, eq⟩ | ⟨valued, kind⟩
  · rw [eq]
    exact old j o first far
  · rcases kind with ⟨n, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg some valued
    · cases far

/-- The others are read at this statement or were fixed when the member formed
the reference. -/
theorem Selected.reads (S : Selected (seenBy st u.store q g.act) x.toFnReads q.pos g.act t target r d)
    (read : x.readFrom q.pos t target entry = some r) (at_ : g.point = q) (ordinary : ∀ a, q.caller ≠ some (.call a))
    (shared : ∀ b, .value b q.pos ∈ r.offsets → st.reached (memberBinding g b) = memberBinding g b)
    {saved : Nat → SiteOffset → Nat → Prop}
    (old : ∀ j o, S.start.offsets[j]? = some o → (x.name q.pos r).localOffset o = true → saved j o (v (.at j))) :
    ReadHere u g (x.name q.pos r) (extended v S.start.offsets.length S.ks) saved := by
  intro j o hit near
  rcases S.each read v hit with ⟨first, eq⟩ | ⟨valued, kind⟩
  · rw [eq]
    exact .inr (old j o first near)
  · rcases kind with ⟨n, rfl⟩ | ⟨b, rfl⟩
    · cases near
    · exact .inl ⟨b, rfl, counted at_ ordinary (shared b (List.mem_of_getElem? hit)) valued⟩

/-! ## The entry stands for the place -/

variable {values : Machine SourcePt → Frame SourcePt → Nat → SitePlace → Valuation → Prop}

/-- **An entry stands for the place the row read through it.** `g'` gives the
machine's name of each root the row names. -/
theorem Selected.denotes {get : Place → Option Held} {p : SPos} {act : ActId}
    (S : Selected get x.toFnReads p act t target r d) (g' : Root → Root)
    (mem : x.access p .read r ∈ ((c.code.launchView f.point).member i).accesses) (clean : x.cellOf r = none)
    (external : (x.access p .read r).own = false)
    (value : values m₀ f i (x.name p r) (extended v S.start.offsets.length S.ks))
    (stands : (readingWith c env history values).Stands m₀ f (extended v S.start.offsets.length S.ks)
      (x.name p r).loc.duringCall)
    (origin : Origin c.code.base.source (launchLedger c env m₀ f history) m₀ f (x.name p r)
      (extended v S.start.offsets.length S.ks) S.start.toTargetPlace (ReferenceSelection.rename g' S.from_))
    (reads : Readable m₀.store (S.ds.map (Place.renamed g'))) (plain : Ordinary f (S.ds.map (Place.renamed g'))) :
    launchDenotes (readingWith c env history values) m₀ f i (x.name p r) (d.renamed g') :=
  selected_denotes mem external (by simp [MemberCtx.access, clean]) value stands
    (S.at_launch g' origin (extended_numbers _ _ _) reads plain)

/-- A binding read whole stands for itself, in the activation the launch finds it in. -/
theorem binding_denotes {p : SPos} {b : String}
    (mem : x.access p .read (whole x.toFnReads b) ∈ ((c.code.launchView f.point).member i).accesses)
    (clean : x.cellOf (whole x.toFnReads b) = none)
    (external : (x.access p .read (whole x.toFnReads b)).own = false)
    (value : values m₀ f i (x.name p (whole x.toFnReads b)) v) :
    launchDenotes (readingWith c env history values) m₀ f i (x.name p (whole x.toFnReads b))
      (Place.binding (ReferenceSelection.owner f b) b) := by
  refine selected_denotes (v := v) mem external (by simp [MemberCtx.access, clean]) value ⟨rfl, rfl⟩ ?_
  exact path_selected (src := c.code.base.source) (q := x.name p (whole x.toFnReads b))
    (x := .one (Place.binding (ReferenceSelection.owner f b) b))
    (y := .one (Place.binding (ReferenceSelection.owner f b) b)) (ds := []) rfl (.localRoot b) (.nil _)
    (fun _ no => by cases no) (fun _ no => by cases no)

/-- It has no offset to give a value. -/
theorem binding_fixed {p : SPos} {b : String} :
    FixedBefore c env history m₀ f (x.name p (whole x.toFnReads b)) v := by
  intro _ _ no
  simp [MemberCtx.name, whole] at no

theorem binding_reads {p : SPos} {b : String} {saved : Nat → SiteOffset → Nat → Prop} :
    ReadHere u g (x.name p (whole x.toFnReads b)) v saved := by
  intro _ _ no
  simp [MemberCtx.name, whole] at no

end Values

#print axioms Selected.fixed
#print axioms Selected.reads
#print axioms Selected.denotes
#print axioms binding_denotes

end Kernel.PlaceWalk
