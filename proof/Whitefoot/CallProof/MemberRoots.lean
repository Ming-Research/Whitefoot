module

public import Whitefoot.CallProof.OtherAccesses
public import Whitefoot.ConcurrencyProof.MemberWords
public import Whitefoot.CallProof.MemberExternal
public import Whitefoot.CallProof.MemberOrigins

/-! # Private words and objects created by a member [SHARE-3, PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem Allowed.word (ok : Allowed a) {o : ObjId} (root : a.place.root = .word o) :
    a.shared = true := by
  rcases ok with read | ⟨hs, adm⟩
  · simp [Access.shared, root, read]
  simp only [Access.admitted, root, Bool.or_eq_true, Bool.and_eq_true] at adm
  simp only [Access.shared, root, Bool.or_eq_true]
  exact adm.imp_right And.right

omit [TypeSys T] [ContractReads K] in
/-- A read or claim of a word is visible in the endpoint trace. A
permitted member cannot call a public word operation, so confinement
puts the object under this member. No access cover is used here. -/
theorem MemberEndpoint.word_owned (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (below : y <+: s)
    {o : ObjId} (root : a.place.root = .word o) (shared : a.shared = true) :
    OwnRoot y a.place.root := by
  obtain ⟨sites, _, permitted⟩ := end_
  obtain ⟨b, occurs, ⟨origin, site, _, index, _⟩, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have free := MemberSite.unbarred occurs sites permitted index
  rw [← origin, ← site] at free
  have barred : J.reachesWord (((viewsAt c view.views (ms p)) k.origin k.site).member k.index).calls = false := by
    cases h : J.reachesWord (((viewsAt c view.views (ms p)) k.origin k.site).member k.index).calls with
    | false => rfl
    | true => simp [Member.barred, h] at free
  have reach := run.started (Nat.le_refl p)
  have calls := sites.2.2 (ms p) ⟨reach, .refl _⟩
  obtain ⟨i, e, event, kind, strand⟩ := turn_of_made made
  have seen := event.endpoint run lt
  have owner := (StrandTrace.logged reach).homes i e seen (fun _ h => by rw [kind] at h; cases h)
  have pref : y.isPrefixOf e.origin = true :=
    List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans (strand.symm ▸ below) owner.under)
  have mem : e ∈ (ms p).trace.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact seen : (ms p).trace.toList[i]? = some e)
  unfold wordCallsIn at calls
  have here := List.all_eq_true.mp calls e mem
  simp only [kind, shared, Bool.not_true, Bool.false_or] at here
  have listed := members_of_reaches (run.started L.begins.lt)
    (run.reaches L.begins.lt (Nat.le_refl _)) L.begins.listed
  have priv : (ms p).privateWord y (.word o) = true := by
    simpa [pref, barred, root] using List.all_eq_true.mp here (y, k) listed
  rw [root]
  change y.isPrefixOf o.1 = true
  exact List.isPrefixOf_iff_prefix.mpr (MemberWords.private_own priv)

/-- After removing private roots, a program access is either a read of
an immutable value, a binding, or an access to a shared state. -/
theorem external_kind_of_origin
    (R : RowPremises prog c r env ms p)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (from_ : BegunFrom c env ms p (y, 0) x)
    (outside : ¬ OwnRoot y a.place.root)
    (origin : ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root) :
    (a.place.root.immutableB = true ∧ a.writes = false) ∨
    (∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
    ∃ o, a.place.root = .state o := by
  have binding : ∀ d name, a.place.root = .binding d name → ¬ BegunFrom c env ms p (y, 0) d := by
    intro d name eq under
    apply outside
    rw [eq]
    change y.isPrefixOf d.1 = true
    exact List.isPrefixOf_iff_prefix.mpr (begun_prefix under)
  cases other_source R.run R.controls lt made from_ with
  | released own => exact absurd own named
  | created kind o eq origin _ =>
    apply False.elim
    apply outside
    have pre : y <+: o.1 := by rw [← origin]; exact begun_prefix from_
    rw [eq]
    cases kind <;> exact List.isPrefixOf_iff_prefix.mpr pre
  | storage root =>
    rcases root with ⟨d, name, eq⟩ | state
    · exact .inr (.inl ⟨d, name, eq, binding d name eq⟩)
    · exact .inr (.inr state)
  | allowed ok =>
    cases eq : a.place.root with
    | word o => exact absurd (origin o eq (ok.word eq)) outside
    | constant l => exact .inl ⟨rfl, ok.reads (.inl ⟨l, eq⟩)⟩
    | frozen o => exact .inl ⟨rfl, ok.reads (.inr ⟨o, eq⟩)⟩
    | binding d name => exact .inr (.inl ⟨d, name, rfl, binding d name eq⟩)
    | state o => exact .inr (.inr ⟨o, rfl⟩)

theorem MemberEndpoint.external_kind (end_ : MemberEndpoint c env J view (ms p))
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (below : y <+: s) (from_ : BegunFrom c env ms p (y, 0) x)
    (outside : ¬ OwnRoot y a.place.root) :
    (a.place.root.immutableB = true ∧ a.writes = false) ∨
    (∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
    ∃ o, a.place.root = .state o :=
  external_kind_of_origin R lt made named from_ outside fun _ root shared =>
    end_.word_owned R.run L lt made below root shared

#print axioms external_kind_of_origin

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Creation is logged by the running frame. The object id uses
that frame's origin even when its strand is a nested member. -/
theorem created_under_owned (run : RunTo c env ms p) (lt : t < p) {o : ObjId}
    (created : CreatedUnder c env ms p (y, 0) t o) : y <+: o.1 := by
  obtain ⟨u, w, z, A, ut, mine, ⟨e, mem, kind⟩, look, act, above⟩ := created
  have reach := run.started (Nat.le_trans ut (Nat.le_of_lt lt))
  have step : stepAt c env (ms u) (.strand w) = some (ms (u + 1)) := mine
  obtain ⟨i, low, seen⟩ := HandleOrder.step_index mem
  obtain ⟨absent, there⟩ := HandleOrder.create_new reach step low seen kind
  have law : ObjectPlaces.StepLaw (P := SourcePt) c := ObjectPlaces.stepLaw c
  have valid := (ObjectPlaces.reachedFacts law reach).2 o (.frozen o) (Or.inl rfl)
  have org := (law valid mine).born ((ObjectPlaces.life_none _ _).mpr absent)
    ((ObjectPlaces.life_ne _ _).mpr there)
  obtain ⟨w', z', _, eq, look', here, _⟩ := HandleOrder.origin (o := o) reach step low seen
    (by rw [kind]; exact HandleOrder.create_uses o)
  cases eq
  cases Option.some.inj (look.symm.trans look')
  have src := here.src
  rw [kind] at src
  cases src with
  | idle h => exact absurd rfl (StepUses.idle_not_create h o)
  | create _ _ ran =>
    have same := Option.some.inj (act.symm.trans (actor_head ran.owes ran.frames))
    have frame {f : Frame SourcePt} {rest} (frames : z.frames = f :: rest) : f ∈ z.frames := by
      rw [frames]
      exact List.mem_cons_self
    have origin := (FrameReach.struct_reaches reach).org z (List.mem_of_find?_eq_some look) _
      (frame ran.frames)
    have actor : (ms u).originOf w = A.1 := by
      rw [same, origin]
      simp [Machine.originOf, look, Strand.origin, ran.frames]
    rw [org, actor]
    exact begun_prefix above

omit [TypeSys T] [ContractReads K] in
theorem MemberRows.no_guard (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (tp : t ≤ p) (ys : y <+: s) (z : Strand SourcePt) (o h seen next)
    (look : (ms t).strand? s = some z) (mode : z.mode = .atomic o h seen next) : False := by
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt tp
  have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
    (run.reaches tp (Nat.le_refl _))
  rcases (kept.records s z look ys).good.mode with running | ⟨_, _, _, joining, _⟩
  · change z.mode = .run at running
    cases mode.symm.trans running
  · cases mode.symm.trans joining

/-- What remains when the root alone cannot discharge coverage. A
frozen read needs only the provenance of its object, never an entry
in the effect row. -/
theorem MemberRows.classify (end_ : MemberRows c env J view (ms p))
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (ys : y <+: s)
    (origin : ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a ∨
    PassedTo c env r ms p (y, 0) t a.place ∨ CopyRoot a.place.root ∨
    (∃ o, a.place.root = .state o ∧ OpenedUnder c env r ms p (y, 0) t o) ∨
    ∃ o, a.place.root = .frozen o ∧ a.writes = false ∧ (ms j).obj? o = none := by
  by_cases own : OwnRoot y a.place.root
  · exact .inl (.inl own)
  have above := end_.actor R.run L jt lt ys made
  rcases external_kind_of_origin R lt made named above own origin with
    ⟨immutable, read⟩ | binding | ⟨o, root⟩
  · suffices (∀ v l, (v, l) ∈ (ms p).members → l.origin = k.origin → l.site = k.site →
        ¬ OwnRoot v a.place.root) ∨
        ∃ o, a.place.root = .frozen o ∧ a.writes = false ∧ (ms j).obj? o = none by
      rcases this with external | new
      · exact .inl (.inr ⟨external, by split <;> first | exact read | contradiction⟩)
      · exact .inr (.inr (.inr (.inr new)))
    cases root : a.place.root <;> rw [root] at immutable
    case binding => cases immutable
    case word => cases immutable
    case state => cases immutable
    case constant => exact .inl fun _ _ _ _ _ h => by cases h
    case frozen o =>
      by_cases old : (ms j).obj? o = none
      · exact .inr ⟨o, rfl, read, old⟩
      left
      intro v l mem origin site owned
      have V := L.group R.run mem origin site
      have reach := R.run.started (Nat.le_of_lt L.begins.lt)
      have used : Lineage.Reserved (ms j) o.1 :=
        (ObjectPlaces.reachedRes (ObjectPlaces.stepLaw c) reach (o := o)).2.2
          ((ObjectPlaces.life_ne _ _).mpr old)
      have pre := List.isPrefixOf_iff_prefix.mp (show v.isPrefixOf o.1 = true from owned)
      rw [V.id] at pre
      have := used _ _ pre
      omega
  · by_cases copy : CopyRoot a.place.root
    · exact .inr (.inr (.inl copy))
    exact .inr (.inl ⟨copy, .inl binding⟩)
  · by_cases opened : OpenedUnder c env r ms p (y, 0) t o
    · exact .inr (.inr (.inr (.inl ⟨o, root, opened⟩)))
    refine .inr (.inl ⟨?_, .inr ⟨o, root, opened, ?_⟩⟩)
    · rintro ⟨d, i, eq⟩
      cases root.symm.trans eq
    · intro created
      apply own
      rw [root]
      exact List.isPrefixOf_iff_prefix.mpr (created_under_owned R.run lt created)

theorem MemberEndpoint.classify (end_ : MemberEndpoint c env J view (ms p))
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (ys : y <+: s) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a ∨
    PassedTo c env r ms p (y, 0) t a.place ∨ CopyRoot a.place.root ∨
    (∃ o, a.place.root = .state o ∧ OpenedUnder c env r ms p (y, 0) t o) ∨
    ∃ o, a.place.root = .frozen o ∧ a.writes = false ∧ (ms j).obj? o = none :=
  end_.rows.classify R L jt lt made named ys fun _ root shared =>
    end_.word_owned R.run L lt made ys root shared

#print axioms created_under_owned
#print axioms MemberEndpoint.classify

end Kernel.CallProof
