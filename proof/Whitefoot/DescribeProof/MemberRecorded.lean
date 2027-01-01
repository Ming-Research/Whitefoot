module

public import Whitefoot.DescribeProof.MemberSavedPrefix

/-!
# Recovering the names read for a run

The control fixes the list of names at preparation. The separate copy
invariant tracks their values while other strands take steps. Apply the
filter only at the ready frame, using plainness of the predecessor store.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs SourceJoins RowReasons ReadyArrivalsProof

private theorem Saves.settled {c : SiteCode} {t : Store} {a : ActId} {ctl : Control SourcePt}
    (h : Saves c t a ctl) {G : SourcePt → Prop} (clean : ∀ q, EmptyRefs q → G q)
    (full : ∀ q, Recorded c q ∧ Listed c q → G q) : ctl.Settled G := by
  rcases h with clear | ⟨q, rfl, record, _⟩
  · cases ctl <;> simp only [Control.Settled] at clear ⊢
    case overlap =>
      exact ⟨fun e he => clean _ (clear.1 e he), clean _ clear.2⟩
    all_goals first
      | exact clear
      | exact clean _ clear
      | exact ⟨clean _ clear.1, clean _ clear.2⟩
      | exact ⟨clear.1, clean _ clear.2⟩
  · exact full q record

theorem Saves.recorded {c : SiteCode} {t : Store} {a : ActId} {ctl : Control SourcePt}
    (h : Saves c t a ctl) : ctl.Settled (Recorded c) := h.settled (fun _ no => no.recorded c) fun _ both => both.1

variable {b : Started SiteCode} {ty : SourceTyping} {env : Env} {m : Machine SourcePt}
  {s : StrandId} {g : Frame SourcePt} {site : SourceSite} {fn : SourceFn} {n : String}

private theorem kept {G : SourcePt → Prop} (clean : ∀ q, EmptyRefs q → G q)
    (full : ∀ q, Recorded b.code q ∧ Listed b.code q → G q)
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m) :
    m.SettledIn G := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  refine SourceStops.settled_of_past ?_ reach ?_
  · apply clean
    change EmptyRefs (Code.entry b.code)
    simp only [EmptyRefs, bundle, b.code.entry_caller]
  rintro u ⟨ra, v, src, step, rest⟩ s st f store events ctl running _ row
  have here := located accepts formed texts once ra (none_.before ra (.step _ _ _ src step rest))
  obtain ⟨_, _, look, _, _, fs, fr⟩ := running
  have mem := List.mem_of_find?_eq_some look
  have good := (SourceStops.settled settle ra st mem).1 f (by rw [fr]; exact List.mem_cons_self)
  exact (saves (b := b) accepts texts once good (here.straight st mem) row).settled clean full

theorem recorded (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m) :
    m.SettledIn (Recorded b.code) :=
  kept (fun _ no => no.recorded b.code) (fun _ both => both.1) accepts formed texts once reach none_

theorem listed (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m) :
    m.SettledIn (Listed b.code) :=
  kept (fun _ no => no.listed b.code) (fun _ both => both.2) accepts formed texts once reach none_

private theorem preparedNames {c : SiteCode} {q : SourcePt}
    (recorder : Recorded c q) (at_ : c.siteAt q = some site) (form : site.form = .run)
    (body : c.base.source.fn? site.fn = some fn) (yes : site.ready fn q = true)
    (used : n ∈ usedRefs fn site.positions) :
    ∃ refs inside, q.caller = some (.launch none refs inside) ∧ n ∈ refs.map Prod.fst := by
  have nonempty : (usedRefs fn site.positions).isEmpty = false := by
    cases e : usedRefs fn site.positions with
    | nil => rw [e] at used; cases used
    | cons => rfl
  cases role : q.caller with
  | none => simp [SourceSite.ready, role, nonempty] at yes
  | some who =>
    cases who with
    | call | member => simp [SourceSite.ready, role, nonempty] at yes
    | launch bounds refs inside =>
      cases bounds with
      | some =>
        have listed := List.find?_some at_
        simp [form, role] at listed
      | none =>
        refine ⟨refs, inside, rfl, ?_⟩
        rw [recorder refs inside role site at_ fn body]
        exact used

/-- A pre-read uses the scope of the first statement of the site,
even when the occurrence is in a later statement. -/
theorem usedAtFirst {ps : List SPos} (used : n ∈ usedRefs fn ps) :
    ∃ p rest x, ps = p :: rest ∧ (scopeAt fn p).lookup x = some n := by
  cases ps with
  | nil => cases used
  | cons p ps =>
    have mem := List.mem_eraseDups.mp (List.mem_filter.mp used).1
    obtain ⟨t, _, found⟩ := List.mem_filterMap.mp mem
    split at found
    · exact ⟨p, ps, _, rfl, found⟩
    · cases found

theorem preparedRef {v : Held}
    (names : ReaderNames b.code.base.params b.code.base.source)
    (caller : (Code.entryStart (P := SourcePt) b).CallerPlain)
    (rows : RowsStayLocalIn b env m) (reach : Reaches b env (Machine.start b) m)
    (record : m.SettledIn (Recorded b.code)) (copies : Copies.All m)
    (ready : Ready m s g) (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (body : b.code.base.source.fn? site.fn = some fn) (yes : site.ready fn g.point = true)
    (used : n ∈ usedRefs fn site.positions)
    (value : m.store.root? (.binding (homeIn g.point.inside g.act n) n) = some v)
    (ref : v.targets.isSome = true) : (n, v) ∈ g.point.refs := by
  obtain ⟨_, x, look, _, _, mode, fs, head⟩ := ready
  have mem := List.mem_of_find?_eq_some look
  have recAt := (record x mem).1 g (by rw [head]; exact List.mem_cons_self)
  obtain ⟨refs, inside, role, found⟩ := preparedNames recAt at_ form body yes used
  have actual := (copies x mem).raw mode head
  simp only [bundle, role, Option.getD] at actual
  obtain ⟨⟨key, h⟩, member, eq⟩ := List.mem_map.mp found
  change key = n at eq
  subst key
  have same : v = h := Option.some.inj (value.symm.trans (actual (n, h) member))
  subst h
  have plain := (CopiesUnnamed.plain (c := b) caller
    (fun pt act => SiteCode.rowAt_plain (c := b.code) names pt act) rows ⟨reach, .refl _⟩).store _ _ value
  have openAll : v.places.all Place.isOpen = true := List.all_eq_true.mpr (
    fun p hp => Place.isOpen_iff.mpr (plain p hp))
  obtain ⟨p, _, _, _, lookup⟩ := usedAtFirst used
  have fnNames := names.source fn (List.mem_of_find?_eq_some body)
  have keyPlain : n.startsWith copyPrefix = false :=
    ((SourceNames.scopeAt fnNames p).lookup lookup).plain
  unfold SourcePt.refs
  rw [role]
  exact List.mem_filter.mpr ⟨member, by simp [ref, keyPlain, openAll]⟩

#print axioms recorded
#print axioms preparedRef

end Kernel.DescribeProof.MemberStacks
