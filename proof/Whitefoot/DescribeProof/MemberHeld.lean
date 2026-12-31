module

public import Whitefoot.DescribeProof.MemberDepth
public import Whitefoot.DescribeProof.MemberLaunchTargets
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# All targets of values held during an ordered prefix

The tag of a suspended frame records its continuation. A newly mentioned
binding can only be introduced by the top frame of that activation. For
older mentions trace the member tag back one step, using allocation before
the step even for references in bindings that have left scope.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach MemberInputs SourceJoins RowReasons ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {m u last : Machine SourcePt} {ty : SourceTyping}

private theorem namedOfPlace {v : Held} {p : Place} (hp : p ∈ v.places) : p.root ∈ v.rootsNamed := by
  cases v with
  | owned => cases hp
  | ref q keys =>
    change p ∈ q :: keys at hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
  | range base es keys =>
    change p ∈ es ++ base.toPlace :: keys at hp
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

def HomesFixed (m : Machine SourcePt) : Prop :=
  ∀ x ∈ m.strands, ∀ a ∈ Loop.view x.mode x.frames, ∀ w, a.2.2 = some w →
    ∀ n, Mentions m (.binding a.1 n) → w.home a.1 n = a.1

private theorem startFixed (b : Started SiteCode) : HomesFixed (Machine.start b) := by
  intro x hx a ha w inside
  cases List.mem_singleton.mp hx
  cases List.mem_singleton.mp ha
  have plain : (Code.entry b : SourcePt).inside = none := by
    change (Code.entry b.code : SourcePt).inside = none
    simp only [SourcePt.inside, b.code.entry_caller]
  exact absurd (plain.symm.trans inside) (by simp)

structure Targets (b : Started SiteCode) (env : Env) (m : Machine SourcePt) : Prop where
  refs : Refs b env m
  numbered : TargetsAllocated m
  fixed : HomesFixed m

theorem Targets.start (entry : (Code.entryStart (P := SourcePt) b).Formed) :
    Targets b env (Machine.start b) :=
  ⟨.start, fun _ _ read => initial entry read, startFixed b⟩

theorem Targets.next {a t : Machine SourcePt} {src : StepSource}
    (current : Targets b env a) (here : Located b.code a)
    (settle : RowsSettle b b.code.Good) (plain : Loop.PlainRows b.code)
    (rows : RowsStayLocalIn b env last) (ra : Reaches b env (Machine.start b) a)
    (step : stepAt b env a src = some t) (rest : Reaches b env t last) (running : t.ended = none)
    (copies : ∀ x ∈ a.strands, ∀ (g : Frame SourcePt) gs, x.frames = g :: gs → x.mode = .run →
      x.pending = [] → b.code.siteAt g.point ≠ none → SavedRefs a.store (homeIn g.point.inside g.act) g.point.refs) :
    Targets b env t := by
  obtain ⟨refs, numbered, prior⟩ := current
  have given := supplied rows refs ra step rest
  have inv := struct_reaches ra
  have before : ∀ {r v}, t.store.root? r = some v → Numbered a v :=
    fun read => numbered.before refs ra step given read
  refine ⟨refs.step ra step given, fun _ _ read => (before read).step inv.inv step, ?_⟩
  intro y hy tag ht w inside n new
  obtain ⟨q, v, read, p, hp, root⟩ := new
  have alloc := before read tag.1 n (root ▸ namedOfPlace hp)
  obtain ⟨s, hs, member⟩ := priorTag settle plain ra step running hy ht alloc inside
  by_cases old : Mentions a (.binding tag.1 n)
  · exact prior s hs tag member w inside n old
  obtain ⟨x, f, fs, found, head, act, mode, fixed⟩ :=
    introduced here rows refs ra step rest (fun x hx => (SourceStops.settled settle ra x hx).1)
      copies ⟨q, v, read, p, hp, root⟩ old
  have hx : x ∈ a.strands := List.mem_of_find?_eq_some found
  have mem : tag.1 ∈ (FrameReach.keys s).map Prod.fst := by
    rw [← tagActs]
    exact List.mem_map_of_mem member
  have same := (inv.apart s hs x hx _ (List.mem_append_left _ mem)).1 _
    (owned_frame (f := f) (st := x) (by rw [head]; exact List.mem_cons_self)) (congrArg Prod.fst act.symm)
  have sx := SerialSites.nodup_inj inv.nd s hs x hx same
  subst s
  rw [mode, Loop.view] at member
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
  have fg := unique_frame inv hx hx (f := f) (by rw [head]; exact List.mem_cons_self) hg act
  subst g
  change f.point.inside = some w at inside
  rw [inside] at fixed
  exact fixed

theorem homesFixed (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env last) (reach : Reaches b env (Machine.start b) last)
    (none_ : NoneTaken last) (live : last.ended = none)
    (copies : ∀ m u src, Reaches b env (Machine.start b) m → stepAt b env m src = some u →
      Reaches b env u last → ∀ x ∈ m.strands, ∀ (g : Frame SourcePt) gs, x.frames = g :: gs →
        x.pending = [] → b.code.siteAt g.point ≠ none →
        SavedRefs m.store (homeIn g.point.inside g.act) g.point.refs) : HomesFixed last := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  suffices ∀ {a z : Machine SourcePt}, Reaches b env a z → Reaches b env (Machine.start b) a →
      z = last → Targets b env a → HomesFixed z from
    this reach (.refl _) rfl (.start entry)
  intro a z path
  induction path with
  | refl => exact fun _ _ h => h.fixed
  | step a t z src step rest ih =>
    intro ra eq current
    subst z
    have here := located accepts formed texts once ra (none_.before ra (.step _ _ _ src step rest))
    have running : t.ended = none := by
      cases rest with
      | refl => exact live
      | step _ _ _ _ took _ => exact running_of_stepAt took
    exact ih (ra.tail step) rfl (current.next here settle ⟨ty, accepts, texts, once⟩ rows ra step rest running
      (fun x hx g gs head _ => copies _ _ _ ra step rest x hx g gs head))

theorem HomesFixed.held (fixed : HomesFixed m) {x : Strand SourcePt} (hx : x ∈ m.strands)
    (mode : x.mode = .run) {f : Frame SourcePt} (hf : f ∈ x.frames) {w : MemberAt}
    (inside : f.point.inside = some w) :
    ∀ r v, m.store.root? r = some v → ∀ n, .binding f.act n ∈ v.rootsNamed → w.home f.act n = f.act := by
  intro r v read n hit
  exact fixed x hx (Loop.tag f) (by rw [mode, Loop.view]; exact List.mem_map_of_mem hf)
    w inside n ⟨r, v, read, namedPlace hit⟩

#print axioms homesFixed
#print axioms HomesFixed.held

end Kernel.DescribeProof.MemberStacks
