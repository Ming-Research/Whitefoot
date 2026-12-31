module

public import Whitefoot.KeyCursor

/-! # Consuming the bytes of a reached key -/

@[expose] public section


namespace Kernel.RowProgress
variable {T I P : Type} [Journal T] {tc : TypeCells T} {input : Input T}
  {K : List Held → (I → Row P) → Prop}

/-- From every cursor whose answers begin with those the row has used, the
row goes on through the rest of them. -/
def Ready (tc : TypeCells T) (input : Input T) (K : List Held → (I → Row P) → Prop)
    (s : WalkState T) (used : List Held) (ev : I → Row P) : Prop :=
  ∀ xs prior, Cursor tc input s xs prior → input.values = used ++ xs → Follows K xs ev

theorem rules : Rules tc input.actor (Ready tc input K) where
  read _ _ _ _ _ _ _ ne next _ _ cur all := .read fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c (by rw [all,List.append_assoc]; rfl)
  consume _ _ _ _ _ _ _ _ ne next _ _ cur all := .consume fun v rest eq => by
    subst_vars
    obtain ⟨fit,c⟩ := cur.next ne
    exact next v fit _ _ c (by rw [all,List.append_assoc]; rfl)
  write _ _ _ _ _ h _ _ cur all := .write (h _ _ cur all)
  outside _ _ _ ne _ _ _ _ := .outside ne
  key site t ss used base ps ds k found listed next xs prior cur all := by
    obtain ⟨size,same⟩ := cur.before all
    obtain ⟨flat,ok,advance⟩ := cur.block (site := site) (tail := t) rfl listed rfl size
      (by rw [same]; exact found)
    apply bytes ps k ok
    intro taken left split length accept key ran
    obtain ⟨after,c⟩ := advance taken left split length accept
    exact next key taken length ran left after c (by rw [all,split,List.append_assoc])

/-! ## Keys read in another activation -/

/-- Where the answers take a key's evaluation by `act` to a range, they take
the moved one by `actor` to a range of as many bytes. -/
structure Meets (f : KeySite → KeySite) (act actor : ActId) : Prop where
  stop : ∀ site, (f site).stop = site.stop
  range : ∀ site used b ps ds, KeySite.replay (site.evaluate act) used = some (.range b ps ds) →
    ∃ b' ps' ds', KeySite.replay ((f site).evaluate actor) used = some (.range b' ps' ds') ∧ ps'.length = ps.length

theorem Meets.runBy {caller actor : ActId} : Meets (.runBy caller) caller actor :=
  ⟨fun _ => rfl, fun _ _ _ _ _ h => ⟨_,_,_,h,rfl⟩⟩

omit [Journal T] in
theorem replay_handing (f : Held → Held) (row : Row Held) (hs : List Held) :
    KeySite.replay (row.handing f) hs = (KeySite.replay row hs).map f := by
  induction row generalizing hs with
  | read _ _ ih | consume _ _ _ ih =>
    cases hs with
    | nil => rfl
    | cons h hs => exact ih h hs
  | write _ _ _ ih => exact ih hs
  | claim | outside => rfl
  | finish c => cases c <;> cases hs <;> rfl

theorem Meets.inMember {w : MemberAt} {act : ActId} : Meets (.inMember w) act act :=
  ⟨fun _ => rfl, fun site used b ps ds h =>
    ⟨_,_,_,(replay_handing (w.held act) (site.evaluate act) used).trans (congrArg (Option.map (w.held act)) h),
      List.length_map ..⟩⟩

/-- A row whose keys the walk moves is followed by the rules over the keys as
the walk of its source met them. -/
theorem movedRules {l : List KeySite} {f : KeySite → KeySite} {act : ActId}
    (map : Journal.sites T = l.map f) (meets : Meets f act input.actor) :
    @Rules T P I ⟨l⟩ tc act (fun s => Ready tc input K (s.moved f)) := by
  refine @Rules.mk T P I ⟨l⟩ tc act _ ?_ ?_ ?_ ?_ ?_
  · exact fun a t o ss used p k ne next => rules.read a t o (ss.map f) used p k ne next
  · exact fun a t o ss used p mark k ne next => rules.consume a t o (ss.map f) used p mark k ne next
  · exact fun t used p v n h => rules.write (t.moved f) used p v n h
  · exact fun t used why ne => rules.outside (t.moved f) used why ne
  · intro site t ss used base ps ds k found listed next xs prior cur all
    obtain ⟨b',ps',ds',found',len⟩ := meets.range _ _ _ _ _ found
    have eq : (ss ++ [site]).map f = ss.map f ++ [f site] := by simp
    have listed' : ss.map f ++ [f site] <+: Journal.sites T := by
      rw [map,← eq]
      exact List.IsPrefix.map f listed
    change Cursor tc input ⟨some .keyByte :: t,site.stop,ss.map f⟩ xs prior at cur
    have before := cur.before all
    have size : KeySite.offset prior site.stop ≤ input.values.length := before.1
    have same : input.values.take (KeySite.offset prior site.stop) = used := before.2
    obtain ⟨flat,ok,advance⟩ := cur.block (site := f site) (tail := t) rfl listed' (meets.stop site)
      (by rw [meets.stop]; exact size) (by rw [meets.stop,same]; exact found')
    rw [len] at ok advance
    apply bytes ps k ok
    intro taken left split length accept key ran
    obtain ⟨after,c⟩ := advance taken left split length accept
    change Cursor tc input ⟨t,site.stop + 1,ss.map f ++ [f site]⟩ left after at c
    rw [← eq] at c
    exact next key taken length ran left after c (by rw [all,split,List.append_assoc])

end Kernel.RowProgress
