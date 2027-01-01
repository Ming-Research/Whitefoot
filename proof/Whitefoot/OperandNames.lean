module

public import Whitefoot.OperandAtLaunch
public import Whitefoot.CalleeStack
public import Whitefoot.SourceCopies
public import Whitefoot.CallProof.CopyOrigins

/-!
# The names an operand of a member is read under (PAR-1, WAIT-2)

`operand_told_at_launch` compares what the row of an operand reads with what a
launch of the site reads, and takes the names of the two as premises. Here they
are derived. `operandNames` renames the bindings that the row of a member names
to those of the activations they belong to, which are the member's own or those
that the launching frame names (`operand_home`). No place that the row reads is a
member's copy of a cell (`Reads.opened`), so each counts as itself
(`stands_for_kept`).
-/

@[expose] public section


namespace Kernel.PlaceWalk

open ReferenceSelection (Hop)

/-! ## The activation of each name -/

/-- The renaming of a member's row: a binding of the running activation is the
one of the activation it belongs to. -/
def operandNames (q : SourcePt) (act : ActId) (R : Root) : Root := (IndependentOperand.home q act ⟨R, []⟩).root

theorem operand_renamed (q : SourcePt) (act : ActId) (d : Place) :
    IndependentOperand.home q act d = d.renamed (operandNames q act) := by
  obtain ⟨root, path⟩ := d
  unfold operandNames IndependentOperand.home
  cases q.caller with
  | none => rfl
  | some b =>
    cases b with
    | member w =>
      cases root with
      | binding a n => by_cases own : a = act <;> simp [MemberAt.place, Place.renamed, own]
      | _ => rfl
    | _ => rfl

theorem operand_binding {q : SourcePt} {g : Frame SourcePt} (at_ : g.point = q)
    (ordinary : ∀ a, q.caller ≠ some (.call a)) (b : String) :
    operandNames q g.act (.binding g.act b) = (memberBinding g b).root :=
  congrArg Place.root (home_binding at_ ordinary b)

/-- **A name of a member's statement is the member's own or the launch's.**
`h` is the frame that waits for the member, and every frame of the member's
strand is of an activation the member began. -/
theorem operand_home {q : SourcePt} {f g : Frame SourcePt} {fs : List (Frame SourcePt)}
    {p : Option (Frame SourcePt)} {y : StrandId} (at_ : g.point = q) (ordinary : ∀ a, q.caller ≠ some (.call a))
    (homes : CalleeRows.Homes p (g :: fs)) (under : ∀ h ∈ g :: fs, y <+: h.act.1)
    (launched : ∀ h, p = some h → ∀ b, ReferenceSelection.owner h b = ReferenceSelection.owner f b) (b : String)
    (outside : ¬ OwnRoot y (operandNames q g.act (.binding g.act b))) :
    operandNames q g.act (.binding g.act b) = .binding (ReferenceSelection.owner f b) b := by
  rw [operand_binding at_ ordinary] at outside ⊢
  have mine : ∀ h ∈ g :: fs, OwnRoot y (.binding h.act b) :=
    fun h mem => List.isPrefixOf_iff_prefix.mpr (under h mem)
  cases caller : g.point.caller with
  | none =>
    simp only [memberBinding, caller] at outside
    exact (outside (mine g List.mem_cons_self)).elim
  | some role =>
    cases role with
    | call a => exact (ordinary a (at_ ▸ caller)).elim
    | launch range refs inside =>
      simp only [memberBinding, caller] at outside
      exact (outside (mine g List.mem_cons_self)).elim
    | member w =>
      have inside : g.point.inside = some w := by simp [SourcePt.inside, caller]
      have name : homeIn g.point.inside g.act b = w.home g.act b := by rw [inside]; rfl
      simp only [memberBinding, caller] at outside ⊢
      have found := homes.resolve b
      rw [name] at found
      rcases found with ⟨h, mem, eq⟩ | ⟨h, is, eq⟩
      · refine (outside ?_).elim
        show OwnRoot y (.binding (w.home g.act b) b)
        rw [← eq]
        exact mine h mem
      · show Root.binding (w.home g.act b) b = _
        rw [← eq]
        exact congrArg (Root.binding · b) (launched h is b)

/-! ## The places a member's row reads -/

/-- A selection of places that are no copy and no temporary. -/
def SelOpen : Sel → Prop
  | .one p => p.Open
  | .elems _ ps => ∀ p ∈ ps, p.Open

theorem hop_open {v : Valuation} {x z : Sel} {s : StepR String} {ds : List Place} (hop : Hop v x s z ds)
    (from_ : SelOpen x) : SelOpen z := by
  cases hop with
  | field p => exact Place.open_of_root (p := p) rfl from_
  | payload p => exact Place.open_of_root (p := p) rfl from_
  | index p => exact Place.open_of_root (p := p) rfl from_
  | range p =>
    intro q mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact Place.open_of_root (p := p) rfl from_
  | element _ _ _ _ _ _ here => exact from_ _ (List.mem_of_getElem? here)
  | slice => exact fun q mem => from_ q (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem walk_open {v : Valuation} {x z : Sel} {ss : List (StepR String)} {ds : List Place}
    (walk : ReferenceSelection.Walk v x ss z ds)
    (from_ : SelOpen x) : SelOpen z := by
  induction walk with
  | nil => exact from_
  | cons head _ ih => exact ih (hop_open head from_)

theorem holds_open {h : Held} {x : Sel} (plain : h.Plain) (holds : ReferenceSelection.Holds h x) : SelOpen x := by
  cases h with
  | owned v => exact holds.elim
  | ref p ks =>
    obtain rfl : x = .one p := holds
    exact ref_place plain
  | range b ps ks =>
    obtain rfl : x = .elems b ps := holds
    exact fun p mem => plain p (range_places.mpr (.inl mem))

section Places

variable {get : Place → Option Held} {x : MemberCtx} {p : SPos} {act : ActId} {t : Tree} {d : Place}
  {r : ResolvedPlace} {now : String → Option TargetPlace}

theorem Selected.opened {target : Option TargetPlace} (S : Selected get x.toFnReads p act t target r d)
    (names : ScopePlain (scopeAt x.f p)) (got : ∀ z h, get z = some h → h.Plain) : d.Open := by
  refine walk_open (S.walk _ (extended_numbers (fun _ => 0) S.start.offsets.length S.ks)) ?_
  have begins := S.begins
  revert begins
  generalize S.start = start
  generalize S.from_ = from_
  generalize S.first = first
  intro begins
  cases begins with
  | direct b ty no found =>
    obtain ⟨_, found⟩ := found
    exact binding_open (ScopeOf.lookup names found)
  | referent b q ty h _ by_ is read held => exact holds_open (got _ _ read) held

/-- No place a member's row reads is of a copy or a temporary. -/
theorem Reads.opened (reads : Reads get x p act now t d r) (names : ScopePlain (scopeAt x.f p))
    (got : ∀ z h, get z = some h → h.Plain) : d.Open := by
  cases reads with
  | binding b found is =>
    obtain ⟨_, found⟩ := found
    rw [is]
    exact binding_open (ScopeOf.lookup names found)
  | selected _ _ _ _ selected =>
    obtain ⟨S⟩ := selected
    exact S.opened names got

end Places

/-- The name of a binding stays when it is found under its own activation. -/
theorem home_open {q : SourcePt} {act : ActId} {d : Place} (plain : d.Open) :
    (IndependentOperand.home q act d).Open := by
  obtain ⟨root, path⟩ := d
  unfold IndependentOperand.home
  cases q.caller with
  | none => exact plain
  | some b =>
    cases b with
    | member w =>
      cases root with
      | binding a n =>
        have name := plain.named a n rfl
        show (w.place act ⟨.binding a n, path⟩).Open
        unfold MemberAt.place
        dsimp only
        split
        · exact ⟨fun _ _ is => by cases is; exact name⟩
        · exact plain
      | _ => exact ⟨fun _ _ is => by cases is⟩
    | _ => exact plain

section Copies

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {st : Strand SourcePt} {d : Place}

/-- **A place that is no copy counts as itself**, however the strand reaches it. -/
theorem stands_for_kept (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (plain : d.outsideCopies = true) :
    m.standsFor (st.reached d) = d := by
  unfold Strand.reached
  rw [Strand.reach_redirect]
  cases hit : st.redirect.find? (fun e => e.1.covers d) with
  | some e => exact CallProof.stands_for_hit reach mem hit
  | none =>
    have same : d.redirectBy st.redirect = d := by
      unfold Place.redirectBy
      rw [hit]
    rw [same]
    unfold Machine.standsFor
    split
    · rename_i cell copy found
      obtain ⟨u, hu, look⟩ := List.exists_of_findSome?_eq_some found
      have covers := List.find?_some look
      obtain ⟨_, i, _, eq, _⟩ := (CallProof.copy_origins reach u hu).owner _ (List.mem_of_find?_eq_some look)
      have root : d.root = (copyPlace _ i).root := (ov_covers_iff.mp covers).1.trans (congrArg Place.root eq)
      have reserved : (copyName i).startsWith copyPrefix = true := by
        rw [copyName, String.startsWith_string_iff, String.toList_append]
        exact ⟨_, rfl⟩
      simp [Place.outsideCopies, root, copyPlace, Place.binding, reserved] at plain
    · rfl

/-- What an operand's row reads, as `operand_told_at_launch` asks it. -/
theorem operand_original {x : MemberCtx} {q : SourcePt} {act : ActId} {t : Tree} {r : ResolvedPlace}
    {now : String → Option TargetPlace} (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (store : StorePlain m.store) (names : ScopePlain (scopeAt x.f q.pos))
    (reads : Reads (seenBy st m.store q act) x q.pos act now t d r) :
    m.standsFor (st.reached (IndependentOperand.home q act d)) = IndependentOperand.home q act d :=
  stands_for_kept reach mem (home_open (reads.opened names fun _ _ got => store.get got)).outside

end Copies

#print axioms operand_renamed
#print axioms operand_home
#print axioms operand_original

end Kernel.PlaceWalk
