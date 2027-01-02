module

public import Whitefoot.DescribeProof.LedWild
public import Whitefoot.DescribeProof.LedSources

/-!
# The offsets of evaluated places and ranges (#2191)

A direct step borrows its offset from the actions of its place. A range
may also inherit a path from its parent. Keep that source when evaluating
the steps following a range, even though the intervening place has no root.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents
open DescribeProof.Formed (Gives gives_none gives_some gives_map gives_any gives_bind)

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ} {fuel : Nat}
  {as bs : List (Act σ)} {r : String} {path : SPath}

theorem FromPath.extend (src : FromPath f as r path) (sub : ∀ a ∈ as, a ∈ bs) : FromPath f bs r path := by
  refine ⟨src.1, ?_⟩
  intro i mem
  obtain ⟨⟨a, ha, out⟩, tag⟩ := src.2 i mem
  exact ⟨⟨a, sub a ha, out⟩, tag⟩

theorem PathSources.nil : PathSources f ([] : List (Act σ)) := by
  intro a mem; cases mem

theorem PathSources.append (a : PathSources f as) (b : PathSources f bs) : PathSources f (as ++ bs) := by
  intro act mem root q place y param eq
  rcases List.mem_append.1 mem with h | h
  · obtain ⟨direct, offsets⟩ := a act h root q place y param eq
    exact ⟨direct, fun i hi => ⟨(offsets i hi).1.left _, (offsets i hi).2⟩⟩
  · obtain ⟨direct, offsets⟩ := b act h root q place y param eq
    exact ⟨direct, fun i hi => ⟨(offsets i hi).1.right _, (offsets i hi).2⟩⟩

theorem PathSources.snoc (a : PathSources f as) {act : Act σ}
    (last : ∀ r p, act.place? = some ⟨.root r, p⟩ → FromPath f as r p) : PathSources f (as ++ [act]) := by
  intro x mem root q place y param eq
  have src : (q ≠ [] ∨ x.writes = false → ∃ z, Points f z root) ∧
      ∀ i ∈ q.subscripts, Supplied as i ∧ OffsetName i := by
    rcases List.mem_append.1 mem with h | h
    · exact a x h root q place y param eq
    cases List.mem_singleton.1 h
    obtain ⟨direct, offsets⟩ := last _ _ place
    exact ⟨fun _ => direct y param eq, offsets⟩
  exact ⟨src.1, fun i hi => ⟨(src.2 i hi).1.left _, (src.2 i hi).2⟩⟩

theorem PathSources.short {act : Act σ}
    (empty : ∀ r p, act.place? = some ⟨.root r, p⟩ → p = [] ∧ act.writes = true) : PathSources f [act] := by
  intro x mem root q place y param eq
  cases List.mem_singleton.1 mem
  obtain ⟨rfl, write⟩ := empty _ _ place
  simp [write, SPath.subscripts]

theorem PathSources.away {act : Act σ}
    (off : ∀ r p, act.place? = some ⟨.root r, p⟩ → ∀ y ∈ f.params, r ≠ referentName y) :
    PathSources f [act] := by
  intro x mem root q place y param eq
  cases List.mem_singleton.1 mem
  exact False.elim (off root q place y param eq)

structure EvaluationSources (f : SourceFn) (rd : ActReads σ) : Prop extends DirectSource f rd where
  parent : ∀ r rp, rd.place r = some rp → Wild rp.path ∧
    ∀ y ∈ f.params, rp.root = referentName y → ∃ x, Points f x rp.root

theorem evaluation_row {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound}
    (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {tree : Tree} {n : Nat} {pos : SPos} {w : Tree → Tree} {pt : SourcePt}
    (mem : (tree, rd, n, pos, w) ∈ rowReads prm sp src f pt) : EvaluationSources f rd := by
  refine ⟨direct_row reads hf mem, ?_⟩
  have plain : ∀ r rp, selectedReferent (prm.storage src) f pt.pos r = some rp → Wild rp.path ∧
      ∀ y ∈ f.params, rp.root = referentName y → ∃ x, Points f x rp.root := by
    intro r rp hit
    obtain ⟨old, hit, same, sub⟩ := selectedReferent_source hit
    obtain ⟨wild, base⟩ := within_source reads hf _ (Nat.le_refl _) pt.pos r old hit
    exact ⟨fun i h => wild i (sub h), fun y _ e => by rw [← same]; exact base y (same.trans e)⟩
  unfold rowReads at mem
  split at mem
  · cases mem
  · next s _ =>
    dsimp only at mem
    rcases List.mem_cons.1 mem with mem | mem
    · cases mem; exact plain
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
      cases eq
      exact plain
    split at mem
    case isFalse => cases mem
    cases List.mem_singleton.1 mem
    intro r rp hit
    let locals := boundIn s.stmt 0 (pt.pos ++ [0])
    change (if locals.any (·.2 == r) then some { root := referentName r } else
      selectedReferent (prm.storage src) f pt.pos r) = some rp at hit
    split at hit
    · next inside =>
      cases hit
      refine ⟨(fun _ h => by cases h), ?_⟩
      intro y param eq
      obtain ⟨p, h, is⟩ := List.any_eq_true.1 inside
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
      change referentName r = referentName y at eq
      have same := congrArg referentBinding eq
      rw [referentBinding_referentName, referentBinding_referentName] at same
      exact False.elim (RootTypes.param_binder reads hf param x _
        ((Option.some.inj same).symm.trans (eq_of_beq is).symm))
    · exact plain _ _ hit

theorem local_target {name : String} (s : EvaluationSources f rd) {p : Tree} {q : PlaceAt} {root : String}
    (got : placeActs rd name fuel p = some (as, q)) (direct : q.root = some root)
    (own : q.through = none) : ∀ y, root ≠ referentName y := by
  cases fuel with
  | zero => unfold placeActs at got; cases got
  | succ fuel =>
    unfold placeActs at got
    split at got
    · next x steps _ =>
      obtain ⟨r, named, got⟩ := Option.bind_eq_some_iff.1 got
      dsimp only at got
      split at got
      · obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
        obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
        obtain ⟨⟨_, _⟩, _, got⟩ := Option.bind_eq_some_iff.1 got
        cases got
        cases direct
      · cases steps with
        | nil =>
          cases got
          cases direct
          exact s.names _ _ named
        | cons step rest =>
          dsimp only at got
          split at got
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 got
            cases eq
            cases own
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 got
            cases eq
            cases direct
            exact s.names _ _ named
    · cases got

structure Evaluated (f : SourceFn) (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => PathSources f x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => PathSources f x.1 ∧ FromRun f x.1 x.2
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) (PathSources f)
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => PathSources f x.1 ∧ FromCapture f x.1 x.2
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => PathSources f x.1

theorem EvaluationSources.direct (src : EvaluationSources f rd) {p : Tree} {q : PlaceAt} {name : String}
    (made : placeActs rd name fuel p = some (as, q)) (root : q.root = some r) : FromPath f as r q.path := by
  refine ⟨?_, supplied_place made⟩
  rintro y param rfl
  exact src.toDirectSource.place made param root

theorem place_sources (src : EvaluationSources f rd) (ih : Evaluated f rd fuel) (name : String) (p : Tree) :
    Gives (placeActs rd name (fuel + 1) p) fun x => PathSources f x.1 ∧ FromCapture f x.1 x.2 := by
  intro res h
  unfold placeActs at h
  split at h
  · next x steps _ =>
    obtain ⟨r, named, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨as, run⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, path⟩, tail, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨first, out⟩ := ih.run _ _ _ _ made
      refine ⟨first.append (ih.steps _ _ _ _ tail), ?_⟩
      intro rp hit
      obtain ⟨⟨root, q⟩, got, eq⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 hit).1
      cases eq
      exact (out root q got).extend fun _ mem => List.mem_append_left _ mem
    · cases steps with
      | nil => cases h; exact ⟨.nil, fun _ e => by cases e⟩
      | cons s rest =>
        dsimp only at h
        split at h
        · obtain ⟨⟨as, path⟩, got, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          refine ⟨?_, ?_⟩
          · apply PathSources.append (as := [_]) (bs := as)
            · exact .away (by intro _ _ e; cases e; exact fun y _ => src.names _ _ named y)
            · exact ih.steps _ _ _ _ got
          intro rp hit
          obtain ⟨found, clear⟩ := Option.filter_eq_some_iff.1 hit
          obtain ⟨wild, root⟩ := src.parent r rp found
          exact ⟨root, by rw [wild.empty clear]; simp⟩
        · obtain ⟨⟨_, _⟩, got, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          exact ⟨ih.steps _ _ _ _ got, fun _ e => by cases e⟩
  · cases h

theorem steps_sources (ih : Evaluated f rd fuel) (name : String) (j : Nat) (ss : List Tree) :
    Gives (stepsActs rd name (fuel + 1) j ss) fun x => PathSources f x.1 := by
  cases ss with
  | nil => unfold stepsActs; exact gives_some .nil
  | cons s rest =>
    unfold stepsActs
    split
    · split
      · split
        · exact gives_none
        split
        · next one two => exact gives_some ((ih.atom _ _ _ one).append (ih.steps _ _ _ _ two))
        · exact gives_none
      · split
        · exact gives_none
        · exact gives_none
        · exact gives_map (ih.steps _ _ _) fun _ h => h
    · exact gives_none

/-- A selection goes below a root only in the references it forms to its map and its
key set, each of the place it was evaluated from. -/
theorem forming_sources (src : EvaluationSources f rd) {p : Tree} {q : PlaceAt} {stem name : String} {ty : σ.Ty}
    {act : Act σ} (made : placeActs rd stem fuel p = some (as, q)) (form : q.forming name ty = some act)
    (before : PathSources f as) : PathSources f (as ++ [act]) := by
  unfold PlaceAt.forming at form
  split at form
  · next r hr =>
    cases form
    apply before.snoc
    intro _ _ e; cases e
    exact src.direct made (PlaceAt.formationRoot_known hr)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 form
    exact before.snoc (by intro _ _ e; cases e)

theorem atom_sources (src : EvaluationSources f rd) (ih : Evaluated f rd fuel) (name : String) (a : Tree) :
    Gives (atomActs rd name (fuel + 1) a) fun x => PathSources f x.1 := by
  intro x h
  unfold atomActs at h
  split at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .short (by intro _ _ e; cases e)
    · cases h
  · split at h
    · obtain ⟨⟨_, _⟩, made, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (ih.run _ _ _ _ made).1
    split at h
    · obtain ⟨⟨as, p⟩, first, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, q⟩, second, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨acts, made, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      unfold selectingActs at made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, formMap, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, formSet, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      apply ((forming_sources src first formMap (ih.place _ _ _ first).1).append
        (forming_sources src second formSet (ih.place _ _ _ second).1)).append
      exact PathSources.append (as := [_]) (bs := [_])
        (.short (by intro _ _ e; cases e)) (.short (by intro _ _ e; cases e))
    · obtain ⟨⟨as, q⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · obtain ⟨⟨root,path⟩,rooted,h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨base,i⟩,selected,h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨first,cap⟩ := ih.place _ _ _ made
        have earlier : FromPath f as root path := by
          unfold PlaceAt.storageRoot at rooted
          split at rooted
          · rename_i r e
            cases rooted
            exact src.direct made e
          · obtain ⟨rp,e,rooted⟩ := Option.bind_eq_some_iff.1 rooted
            obtain ⟨_,ok,rooted⟩ := Option.bind_eq_some_iff.1 rooted
            cases rooted
            obtain ⟨root,prior⟩ := cap rp (Option.filter_eq_some_iff.2 ⟨e,by
              simp [guard] at ok; grind⟩)
            refine ⟨root, ?_⟩
            intro j mem
            unfold SPath.subscripts at mem
            rw [List.filterMap_append] at mem
            exact (List.mem_append.1 mem).elim (prior j) (supplied_place made j)
        have sub : base ⊆ path := by
          unfold RunSelector.target at selected
          split at selected
          · obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.1 selected
            split at selected
            · cases selected; exact List.dropLast_subset _
            · cases selected
          · obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.1 selected
            cases selected; exact List.dropLast_subset _
          · obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.1 selected
            split at selected
            · obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.1 selected
              cases selected; exact List.Subset.trans (List.dropLast_subset _) (List.dropLast_subset _)
            · cases selected
        unfold descriptorActs
        rw [show ∀ a b : Act σ, as ++ [a,b] = as ++ [a] ++ [b] from by intros; simp]
        apply PathSources.snoc
        · exact first.snoc (by intro _ _ e; cases e)
        intro _ _ e
        cases e
        refine FromPath.extend (as := as) ?_ (fun _ mem => List.mem_append_left _ mem)
        refine ⟨earlier.1,fun j mem => earlier.2 j ?_⟩
        obtain ⟨u,mem,eq⟩ := List.mem_filterMap.1 mem
        exact List.mem_filterMap.2 ⟨u,sub mem,eq⟩
      ·
        unfold PlaceAt.forming at h
        split at h
        · next r hr =>
          obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
          cases form
          cases h
          apply (ih.place _ _ _ made).1.snoc
          intro _ _ e; cases e
          exact src.direct made (PlaceAt.formationRoot_known hr)
        · obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 form
          cases h
          exact (ih.place _ _ _ made).1.snoc (by intro _ _ e; cases e)
  · cases h
  · split at h
    · obtain ⟨_, named, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .away (by intro _ _ e; cases e; exact fun y _ => src.names _ _ named y)
    obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · split at h
      · cases h
        apply (ih.place _ _ _ made).1.append
        exact PathSources.append (as := [_]) (bs := [_])
          (.away (by
            intro _ _ e
            cases e
            exact fun y _ => local_target src made (by assumption) (by assumption) y))
          (.short (by intro _ _ e; cases e; exact ⟨rfl, rfl⟩))
      · cases h
    · cases h
  · split at h
    · obtain ⟨_, m, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ih.measure _ _ _ _ _ m
    · obtain ⟨⟨_, q⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, read, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      apply (ih.place _ _ _ made).1.snoc
      unfold PlaceAt.reading at read
      split at read
      · next r hr =>
        cases read
        intro _ _ e; cases e
        exact src.direct made hr
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 read
        intro _ _ e; cases e
  · cases h

theorem run_sources (src : EvaluationSources f rd) (ih : Evaluated f rd fuel)
    (name : String) (run : RunBorrow) (e : Tree) :
    Gives (runActs rd name (fuel + 1) run e) fun x => PathSources f x.1 ∧ FromRun f x.1 x.2 := by
  intro res h
  unfold runActs at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ls, lo⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨us, hi⟩, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨out, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ha, cap⟩ := ih.place _ _ _ hp
  have source := from_run (fun _ => src.direct hp) cap (supplied_place hp) hs
  have first := (ha.append (ih.atom _ _ _ hl)).append (ih.atom _ _ _ hu)
  have sub : ∀ a ∈ as, a ∈ as ++ ls ++ us :=
    fun _ mem => List.mem_append_left _ (List.mem_append_left _ mem)
  have later : ∀ more : List (Act σ), FromRun f (as ++ ls ++ us ++ more) out :=
    fun _ _ _ hit => (source _ _ hit).extend fun a mem => List.mem_append_left _ (sub a mem)
  dsimp only at h
  split at h
  · next root path hr =>
    obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
    cases form
    cases h
    refine ⟨first.snoc ?_, later _⟩
    intro _ _ e; cases e
    exact (source root path hr).extend sub
  · split at h
    · obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
      cases form
      cases h
      exact ⟨first.snoc (by intro _ _ e; cases e), later _⟩
    · obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 form
      cases h
      refine ⟨first.append ?_, later _⟩
      exact PathSources.append (as := [_]) (bs := [_])
        (.short (by intro _ _ e; cases e)) (.short (by intro _ _ e; cases e))
  · obtain ⟨_, form, _⟩ := Option.bind_eq_some_iff.1 h
    cases form

theorem measure_sources (src : EvaluationSources f rd) (ih : Evaluated f rd fuel)
    (name : String) (p b : Tree) (how : MeasureRead) :
    Gives (measureActs rd name (fuel + 1) p b how) (PathSources f) := by
  cases how with
  | elements | entries =>
    unfold measureActs
    split
    · exact gives_map (ih.run _ _ _) fun _ h => h.1.snoc (by intro _ _ e; cases e)
    · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (h.1.snoc (by intro _ _ e; cases e))
  | _ =>
    intro result h
    unfold measureActs at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · next r hr =>
      cases h
      apply (ih.place _ _ _ made).1.snoc
      intro _ _ e; cases e
      exact src.direct made hr
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact (ih.place _ _ _ made).1.snoc (by intro _ _ e; cases e)

theorem evaluated (src : EvaluationSources f rd) : ∀ fuel, Evaluated f rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := evaluated src fuel
    exact ⟨atom_sources src ih, run_sources src ih, measure_sources src ih, place_sources src ih, steps_sources ih⟩

end Kernel.LedAlike
