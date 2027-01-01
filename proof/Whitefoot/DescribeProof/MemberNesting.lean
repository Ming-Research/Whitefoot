module

public import Whitefoot.DescribeProof.ScopeOutside
public import Whitefoot.ConcurrencyProof.RunRegions

/-!
# A member stands inside its launcher's region (part L8, #2350)

An activation launches a run only from outside each of the run's statements but
the one it is a member of (`RunRegions.lean`). So a statement of a run that
encloses a member's region is that region, or encloses the region of the frame
that launched the member. Every name such a member takes from that frame is
seen outside its own region.

`Nested` says this of a frame and one below it on its strand. The launcher is
the frame it speaks of, at whatever point that frame has come to since: it
stays in the member it was in.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowReasons SourceJoins RunRegions

variable {c : SiteCode} {f x : Frame SourcePt} {pt q : SourcePt} {body : SourceFn} {s : SourceSite}

/-- The statement, or the loop's block, that a point's member is. -/
def regionOf (pt : SourcePt) : Option SPos := pt.memberOf.map fun m => m.2.1

/-- The function a point runs, a member's by the member it is of. -/
def fnOf (c : SiteCode) (pt : SourcePt) : Option SourceFn :=
  match pt.memberOf with
  | some m => c.base.source.fn? m.1
  | none => c.base.source.fn? pt.fn

/-- A statement of a run that no other run of its block leads into. -/
def Statement (c : SiteCode) (fn : SourceFn) (P : SPos) : Prop :=
  ∃ b i s k, Led c.sites fn.name fn.body b i s ∧ k < s.count ∧ P = b ++ [i + k]

/-- A member's point under the frame that launched it. -/
structure Under (c : SiteCode) (pt : SourcePt) (x : Frame SourcePt) : Prop where
  uncalled : x.point.callAct? = none
  near : ∀ fn r a, pt.memberOf = some (fn, r, a) → c.base.source.fn? fn = fnOf c x.point
  call : ∀ fn r a, pt.memberOf = some (fn, r, a) → pt.inside = none → x.act = a ∧ x.point.inside = none
  parent : ∀ w, pt.inside = some w → Parent w x.point.inside x.act
  nested : ∀ fn, fnOf c x.point = some fn → ∀ r, regionOf pt = some r →
    ∀ P, Statement c fn P → P <+: r → P = r ∨ ∃ o, regionOf x.point = some o ∧ P <+: o
  seen : ∀ fn, fnOf c x.point = some fn → ∀ w, pt.inside = some w → Statement c fn w.region →
    ∀ pi, posInfo fn w.region = some pi → ∀ n ∈ w.seen.map Prod.fst, n ∈ namesOutside fn w.region pi.here
  bound : ∀ fn, fnOf c x.point = some fn → ∀ w, pt.inside = some w →
    ∀ n ∈ w.bound, isReference fn ((fnPositions fn).length + 1) n = true
  outer : ∀ o, regionOf x.point = some o → ∃ r, regionOf pt = some r ∧ o <+: r

/-- A member's activation is not of the entry's origin, and its launcher waits
below it. -/
def Nested (c : SiteCode) (g : Frame SourcePt) (below : List (Frame SourcePt)) : Prop :=
  g.point.memberOf ≠ none → g.act.1 ≠ [] ∧ ∃ x ∈ below, Under c g.point x

theorem regionOf_uncalled (none_ : pt.callAct? = none) : regionOf pt = pt.inside.map (·.region) := by
  unfold regionOf
  rw [memberOf_uncalled none_]
  cases pt.inside <;> rfl

theorem Under.on (u : Under c pt x) (same : q.memberOf = pt.memberOf) (inside : q.inside = pt.inside) :
    Under c q x := by
  have region : regionOf q = regionOf pt := by unfold regionOf; rw [same]
  refine ⟨u.uncalled, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact u.near
  · rw [same, inside]
    exact u.call
  · rw [inside]
    exact u.parent
  · rw [region]
    exact u.nested
  · rw [inside]
    exact u.seen
  · rw [inside]
    exact u.bound
  · rw [region]
    exact u.outer

theorem Statement.stands (formed : SitesFormed c) (found : c.base.source.fn? body.name = some body) {P : SPos}
    (h : Statement c body P) : ∃ t, stmtAt body.body P = some t := by
  obtain ⟨b, i, s, k, led, lt, rfl⟩ := h
  obtain ⟨t, at_, _⟩ := (chain_of formed found led.toRun).runs lt
  exact ⟨t, at_⟩

/-! ## What a launch puts on the stack -/

private theorem ordered {K : Standing} {callers : List (Frame SourcePt)} (base : Stacked K (x :: callers))
    (o : StrandId) : ∀ (es : List (SourcePt × List (String × Held))) (d : Nat),
      (∀ e ∈ es, ∀ (g : Frame SourcePt) below, g.point = e.1 → g.act.1 ≠ [] → x ∈ below → K g below) →
        Stacked K (ReplayEffects.orderedFrames o d es ++ x :: callers)
  | [], _, _ => base
  | _ :: es, d, all =>
    ⟨all _ List.mem_cons_self _ _ rfl (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.mem_append_right _ List.mem_cons_self),
      ordered base o es (d + 1) fun z hz => all z (List.mem_cons_of_mem _ hz)⟩

private theorem outside_run {fn : SourceFn} {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)}
    {p : SPos} {prm : RowParams} {src : Source} {e : SourcePt × List (String × Held)}
    (made : siteMember prm src s fn inside act refs p = .ok e) (none_ : e.1.inside = none) : inside = none := by
  unfold siteMember at made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · rename_i shape
    exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1
  · cases made
    rw [next_inside] at none_
    cases none_

private theorem seen_keys {inside : Option MemberAt} {act : ActId} {ns : List String} :
    (seenNames inside act ns).map Prod.fst = ns := by
  simp [seenNames, Function.comp_def]

private theorem bound_reference {fn : SourceFn} {region : SPos} {scope : List String} {n : String}
    (mem : n ∈ boundRefs fn region scope) : isReference fn ((fnPositions fn).length + 1) n = true := by
  unfold boundRefs at mem
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).2

private theorem found_name {src : Source} {name : String} (found : src.fn? name = some body) : body.name = name := by
  simpa using List.find?_some found

/-- Where the launcher of a run stands: a statement of a run around one of the
members is that member, or encloses the launcher's region. -/
private theorem around {b : SPos} {n k : Nat} {r : Option SPos}
    (H : Outside c.sites body.name body.body r (b ++ [n], 0)) {P : SPos} (st : Statement c body P)
    (under : P <+: b ++ [n + k]) : P = b ++ [n + k] ∨ ∃ o, r = some o ∧ P <+: o := by
  rcases List.prefix_concat_iff.mp under with same | low
  · exact .inl same
  obtain ⟨b', i', s', k', led, lt, rfl⟩ := st
  rcases H.runs b' i' s' led k' lt (low.trans (List.prefix_append b [n])) with ⟨g, region, inner⟩ | ⟨here, _⟩
  · exact .inr ⟨g, region, inner⟩
  · have here : b ++ [n] = b' ++ [i' + k'] := here
    have le := low.length_le
    rw [← here] at le
    simp only [List.length_append, List.length_singleton] at le
    omega

private theorem launched_under (good : c.Good f.point) (stay : Stay c.sites c.base.source f.point)
    (site : c.siteAt f.point = some s) (form : s.form = .run) (name : s.fn = f.point.fn)
    (found : c.base.source.fn? f.point.fn = some body) {p : SPos} (hp : p ∈ s.positions)
    {e : SourcePt × List (String × Held)}
    (made : siteMember c.base.params c.base.source s body f.point.inside f.act f.point.refs p = .ok e)
    (act : x.act = f.act) (uncalled : x.point.callAct? = none) (inside : x.point.inside = f.point.inside)
    (near : fnOf c x.point = some body) : Under c e.1 x := by
  have nm := found_name found
  obtain ⟨b, n, whole, led, H⟩ := launched stay good site form found
  rw [← nm] at H
  obtain ⟨k, lt, rfl⟩ := mem_run led.found hp
  have of := (member_begins made).1
  have region : regionOf e.1 = some (b ++ [n + k]) := by unfold regionOf; rw [of]; rfl
  have mine : ∀ w, e.1.inside = some w → ∃ pi, posInfo body (b ++ [n + k]) = some pi ∧
      w = runMember s.fn body f.point.inside f.act (b ++ [n + k]) pi (f.point.refs.map (·.1)) := by
    intro w hw
    obtain ⟨pi, info, ⟨_, _, entry⟩ | entry⟩ := siteMember_entry made
    · rw [entry] at hw
      cases hw
    · rw [entry, next_inside] at hw
      exact ⟨pi, info, (Option.some.inj hw).symm⟩
  refine ⟨uncalled, fun fn r a is => ?_, fun fn r a is none_ => ?_, fun w hw => ?_,
    fun fn' found' r is P st under => ?_, fun fn' found' w hw _ pi' info' m hm => ?_, fun fn' found' w hw m hm => ?_,
    fun o at_ => ?_⟩
  · cases of.symm.trans is
    rw [near, name]
    exact found
  · cases of.symm.trans is
    have free := outside_run made none_
    rw [inside, free, act]
    exact ⟨rfl, rfl⟩
  · obtain ⟨pi, _, rfl⟩ := mine w hw
    rw [inside, act]
    exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · cases near.symm.trans found'
    cases region.symm.trans is
    rw [regionOf_uncalled uncalled, inside]
    exact around H st under
  · cases near.symm.trans found'
    obtain ⟨pi, info, rfl⟩ := mine w hw
    have info' : posInfo body (b ++ [n + k]) = some pi' := info'
    rw [← Option.some.inj (info.symm.trans info')]
    have hm : m ∈ (seenNames f.point.inside f.act (namesOutside body (b ++ [n + k]) pi.here)).map Prod.fst := hm
    rw [seen_keys] at hm
    exact hm
  · cases near.symm.trans found'
    obtain ⟨pi, _, rfl⟩ := mine w hw
    exact bound_reference hm
  · rw [regionOf_uncalled uncalled, inside] at at_
    obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp at_
    have low := ((launching site good).inside w here).2.2
    rw [whole] at low
    rcases List.prefix_concat_iff.mp low with same | low
    · exact absurd (same.trans whole.symm) (run_strict site good form w here)
    · exact ⟨_, region, low.trans (List.prefix_append b [n + k])⟩

private theorem loop_under (formed : SitesFormed c) (good : c.Good f.point) (stay : Stay c.sites c.base.source f.point)
    (site : c.siteAt f.point = some s) (form : s.form ≠ .run) (name : s.fn = f.point.fn)
    (first : s.first = f.point.pos) (found : c.base.source.fn? f.point.fn = some body) {pi : PosInfo}
    (info : posInfo body s.first = some pi) {range : Int × Int} {refs : List (String × Held)}
    {inside_ : Option MemberAt} (role : f.point.caller = some (.launch (some range) refs inside_))
    {names : List String} {pos : SPos} {ph : Nat}
    (act : x.act = f.act) (uncalled : x.point.callAct? = none) (inside : x.point.inside = f.point.inside)
    (near : fnOf c x.point = some body) :
    Under c ((loopMember s.fn body f.point.inside f.act s.first pi names).next { fn := s.fn, pos, phase := ph }) x := by
  have nm := found_name found
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have phase := stay.launch _ _ _ role
  have H := stay.outside body found (site_uncalled site) (by rw [phase]; decide)
  rw [← nm] at H
  have loop : c.isLoop f.point.fn f.point.pos = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [name, first, form]⟩
  have is := loop_prod formed loop found
  have of := memberOf_next (loopMember s.fn body f.point.inside f.act s.first pi names) { fn := s.fn, pos, phase := ph }
  have region : regionOf ((loopMember s.fn body f.point.inside f.act s.first pi names).next
      { fn := s.fn, pos, phase := ph }) = some (s.first ++ [0]) := by unfold regionOf; rw [of]; rfl
  refine ⟨uncalled, fun fn r a eq => ?_, fun fn r a _ none_ => ?_, fun w hw => ?_,
    fun fn' found' r eq P st under => ?_, fun fn' found' w hw st _ _ m hm => ?_,
    fun fn' found' w hw m hm => ?_, fun o at_ => ?_⟩
  · cases of.symm.trans eq
    rw [near]
    show c.base.source.fn? s.fn = some body
    rw [name]
    exact found
  · rw [next_inside] at none_
    cases none_
  · rw [next_inside] at hw
    cases hw
    rw [inside, act]
    exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · cases near.symm.trans found'
    cases region.symm.trans eq
    rcases List.prefix_concat_iff.mp under with same | low
    · exact .inl same
    right
    rw [regionOf_uncalled uncalled, inside]
    obtain ⟨b, i, s', k, led, lt, rfl⟩ := st
    rcases H.runs b i s' led k lt (by rw [← first]; exact low) with
        ⟨g, at_, inner⟩ | ⟨here, ⟨_, zero⟩ | ⟨_, ⟨expr, _⟩ | leave⟩⟩
    · exact ⟨g, at_, inner⟩
    · have zero : f.point.phase = 0 := zero
      rw [phase] at zero
      exact absurd zero (by decide)
    · have here : f.point.pos = b ++ [i + k] := here
      rw [← here, is] at expr
      exact absurd (Option.some.inj expr) (by decide)
    · have leave : f.point.phase = runLeavePhase := leave
      rw [phase] at leave
      exact absurd leave (by decide)
  · exfalso
    cases near.symm.trans found'
    rw [next_inside] at hw
    cases hw
    obtain ⟨t, at_⟩ := st.stands formed (by rw [nm]; exact found)
    have odd := Formed.stmtAt_length _ _ _ at_
    unfold posInfo at info
    obtain ⟨t', at', _⟩ := Option.map_eq_some_iff.mp info
    have odd' := Formed.stmtAt_length _ _ _ at'
    have odd : (s.first ++ [0]).length % 2 = 1 := odd
    rw [List.length_append, List.length_singleton] at odd
    omega
  · cases near.symm.trans found'
    rw [next_inside] at hw
    cases hw
    exact bound_reference hm
  · rw [regionOf_uncalled uncalled, inside] at at_
    obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp at_
    have low := ((launching site good).inside w here).2.2
    rw [← first] at low
    exact ⟨_, region, low.trans (List.prefix_append s.first [0])⟩

private theorem nested_on {callers : List (Frame SourcePt)} (h : Nested c f callers)
    (same : q.memberOf = f.point.memberOf)
    (inside : q.inside = f.point.inside) : ResumesOn (Nested c) (f :: callers) q := by
  intro f' callers' eq g act point some_
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  rw [point, same] at some_
  obtain ⟨origin, x, hx, u⟩ := h some_
  exact ⟨by rw [act]; exact origin, x, hx, by rw [point]; exact u.on same inside⟩

private theorem nested_free (none_ : q.memberOf = none) : BeginsAny (Nested c) q := by
  intro g below point some_
  rw [point] at some_
  exact absurd none_ some_

/-- What a row that launches a site does to a stack `Nested` speaks of. -/
private def LaunchNests (c : SiteCode) (f : Frame SourcePt) (ctl : Control SourcePt) : Prop :=
  ∀ callers, Nested c f callers →
    ctl.Leads (BeginsAny (Nested c)) (ResumesOn (Nested c) (f :: callers)) ∨
      ∃ ms cells next, ctl = .overlap ms cells next ∧ ResumesOn (Nested c) (f :: callers) next ∧
        ∀ d g, g.act = f.act → g.point = next → Stacked (Nested c) callers →
          Stacked (Nested c) (ReplayEffects.orderedFrames f.origin d ms ++ g :: callers)

private theorem launch_nests (formed : SitesFormed c) (good : c.Good f.point)
    (stay : Stay c.sites c.base.source f.point) (site : c.siteAt f.point = some s) :
    RowFinishes (LaunchNests c f) (siteRow c.base.params c.base.source s f.point f.act) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have uncalled := site_uncalled site
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  have name : s.fn = f.point.fn := at_.1.1
  have first : s.first = f.point.pos := at_.1.2
  have back : ∀ q : SourcePt, q.caller = none → (backTo f.point.inside q).memberOf = f.point.memberOf ∧
      (backTo f.point.inside q).inside = f.point.inside := by
    intro q plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    exact ⟨by rw [memberOf_uncalled called, memberOf_uncalled uncalled, inside], inside⟩
  -- The starter's frame, at the point it goes on at.
  have starter : ∀ {fn : SourceFn}, c.base.source.fn? s.fn = some fn → ∀ {g : Frame SourcePt} {q : SourcePt},
      g.point = backTo f.point.inside q → q.caller = none → q.fn = s.fn →
      g.point.callAct? = none ∧ g.point.inside = f.point.inside ∧ fnOf c g.point = some fn := by
    intro fn found g q point plain there
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    rw [point]
    refine ⟨called, inside, ?_⟩
    unfold fnOf
    rw [memberOf_uncalled called, inside]
    cases here : f.point.inside with
    | none =>
      show c.base.source.fn? q.fn = some fn
      rw [there]
      exact found
    | some w =>
      have near := ((launching site good).inside w here).2.1
      rw [← name, found] at near
      exact near.symm
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  have found : c.base.source.fn? f.point.fn = some body := by rw [← name]; exact fn
  split
  · rename_i form
    split
    rotate_left
    · refine readRefs_finishes _ (fun refs => .finish _ fun callers linked => .inl ?_) _ _
      refine nested_on linked ?_ rfl
      rw [memberOf_uncalled uncalled]
      exact memberOf_uncalled (pt := { f.point with caller := some (.launch none refs f.point.inside) }) rfl
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ fun callers linked =>
      .inr ⟨ms, _, _, rfl, nested_on linked (back _ rfl).1 (back _ rfl).2, fun d g act point rest => ?_⟩
    obtain ⟨un, inside, near⟩ := starter fn point rfl rfl
    refine ordered ⟨nested_on linked (back _ rfl).1 (back _ rfl).2 f callers rfl g act point, rest⟩ f.origin ms d
      fun e he h below eq origin mem _ => ⟨origin, g, mem, ?_⟩
    obtain ⟨p, hp, made⟩ := SourceCopies.mapM_ok_mem ok e he
    rw [eq]
    exact launched_under good stay site form name found hp made act un inside near
  · rename_i form
    have form : s.form ≠ .run := form
    split
    · rename_i pi start _ lower upper refs inside_ info entered role
      refine .finish _ fun callers linked =>
        .inr ⟨_, _, _, rfl, nested_on linked (back _ rfl).1 (back _ rfl).2, fun d g act point rest => ?_⟩
      obtain ⟨un, inside, near⟩ := starter fn point rfl rfl
      refine ordered ⟨nested_on linked (back _ rfl).1 (back _ rfl).2 f callers rfl g act point, rest⟩ f.origin _ d
        fun e he h below eq origin mem _ => ⟨origin, g, mem, ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rw [eq]
      exact loop_under formed good stay site form name first found info role act un inside near
    · exact .outside _

/-! ## Every stack -/

variable {ty : SourceTyping} {b : Started SiteCode} {env : Env} {last m : Machine SourcePt}

theorem nested_keeps (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    Keeps (Nested b.code) b env last where
  same := by
    intro g g' below act point h
    unfold Nested at *
    rwa [point, act]
  entry := nested_free (memberOf_plain b.code.entry_caller)
  rows := by
    intro m s st f callers store events ctl _ running fr home linked row
    have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
    obtain ⟨good, stay⟩ : b.code.Good f.point ∧ Stay b.code.sites b.code.base.source f.point := by
      obtain ⟨reach, _, found, _, _, _, frames⟩ := running
      exact (SourceStops.settled (rowsStay accepts formed texts once) reach st (List.mem_of_find?_eq_some found)).1 f
        (by rw [frames]; exact List.mem_cons_self)
    cases site : b.code.siteAt f.point with
    | some s' =>
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) =
          siteRow b.code.base.params b.code.base.source s' f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site]
      rw [at_] at row
      exact own_execRow_finishes st.reach (launch_nests formed good stay site) row callers linked
    | none =>
      have settled := (settle.rows f.point f.act good).exec row
      have roles := nonSiteContinuations (b := b) (f := f) accepts texts once good site row settled
        (ResumesOn (Nested b.code) (f :: callers)) (fun _ same inside => nested_on linked same inside)
      refine .inl ?_
      cases ctl <;> first
        | exact roles
        | exact nested_free roles
        | exact ⟨nested_free roles.1, roles.2⟩

/-- Below each member on a strand's stack waits the frame that launched it. -/
theorem nested (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) (reach : Reaches b env (Machine.start b) m)
    (none_ : NoneTaken m) {s : Strand SourcePt} (hs : s ∈ m.strands) : Stacked (Nested b.code) s.frames :=
  ((goodFor (nested_keeps accepts formed texts once) reach (.refl _) none_).stands s hs).stack

#print axioms nested

end Kernel.DescribeProof.MemberStacks
