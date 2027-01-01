module

public import Whitefoot.ObligationProblem.LeftProof
public import Whitefoot.StateProof.Header.Written

/-!
# Reads outside a conditional slot write

A successful write reaches a physical part of the old value. The captured
locations name a prefix of that part. Above the prefix the value keeps its
shape and tag, even when the capture describes only a cover.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open StateProof StateProof.HeaderPlaces
open Der (Interp PathVal)

variable {σ : StateSetting} {E : Env σ} {v : SValuation}

/-- A write through an unmapped path stays inside aggregate parts. -/
private theorem reaches_write {o w : Owned} {p : Path} {y : Option Owned}
    (h : o.writeAt p y = some w) : StateProof.Reaches o p := by
  obtain ⟨plain, put⟩ := writeAt_some h
  rintro q i ⟨r, eq⟩
  rw [List.append_assoc, List.singleton_append] at eq
  rw [← eq] at put
  obtain ⟨a, b, ha, _, hab⟩ := setAt_above q i r o w y put
  cases a
  case keyed m => exact absurd ha (unmapped_iff.1 plain q _ eq.symm (List.cons_ne_nil _ _) m)
  case agg hp t ps =>
    refine ⟨hp, t, ps, ha, ?_⟩
    cases r with
    | nil =>
      obtain ⟨_, hset, _⟩ := WinFacts.map_some (show (ps.set? i y).map (Owned.agg hp t) = some b from hab)
      exact (set?_isSome ps i y).1 (by rw [hset]; rfl)
    | cons j r =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hab
      split at hab
      · next _ got => exact get?_lt _ _ _ got
      · cases hab
  all_goals cases hab

private theorem beside_prefix {o w : Owned} {p t : Path} (h : Changed (· = p ++ t) o w) :
    Beside o w (· = p) (fun _ => False) := by
  have le := List.prefix_append p t
  refine ⟨fun q apart hr => h.beside.beside q ?_ hr, fun q out => h.beside.top q ?_,
    fun q out => h.beside.shape q ?_⟩
  · rintro _ rfl
    have a := apart p rfl
    exact ⟨fun hq => a.1 (le.trans hq), fun hq => (List.prefix_or_prefix_of_prefix le hq).elim a.1 a.2⟩
  all_goals rintro _ rfl hq; exact out p rfl (le.trans hq)

private theorem slot_leaf (laws : StateLaws σ) {L : Labels} (labels : L.Nodup) {ty : σ.Ty}
    (hs : SlotsBeside σ ty) {cs : List ChangedPlace} (ok : cs.any ChangedPlace.everyValue = false)
    {o w : Owned} {p : Path} (named : namedAt σ cs false ty (tagsTo (some o) p))
    (reach : StateProof.Reaches o p) (change : Changed (· = p) o w) {q : List PathVal}
    (hq : (cs.flatMap (changedShapes σ L ty)).any (·.covers (q.map PathVal.shape)) = false) :
    leaf σ L q w ty = leaf σ L q o ty := by
  obtain ⟨c, hc, _, _, eq, names⟩ := named
  obtain ⟨a, b, rfl, rfl, _⟩ := tags_split eq
  have good : c.everyValue = false := Bool.eq_false_iff.2 fun h =>
    Bool.noConfusion (ok.symm.trans (List.any_eq_true.2 ⟨c, hc, h⟩))
  have parts := named_partsIn laws good names (reach.above (List.prefix_append a b))
  refine leaf_beside laws q o w ty _ _ (beside_prefix change) hs ?_ fun _ h => h.elim
  rintro _ rfl
  obtain ⟨_, hit⟩ := each_hit laws (fun _ z _ _ h1 h2 => parts_hit laws z h1 h2) hs parts w
  refine ⟨_, _, hit, fun touches => ?_⟩
  obtain ⟨s, mem, covers⟩ := List.any_eq_true.1 (place_covered labels touches)
  exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨s, List.mem_flatMap.2 ⟨c, hc, mem⟩, covers⟩))

variable {entry now : Store} {hist : σ.History}

theorem Base.slot_outside (B : Base E v entry now hist) {chosen old : String}
    {ty : σ.Ty} {src : RangeSource} {path : SPath} {wk : WriteKind}
    (hn : (⟨chosen, .ver (.slots old src path wk), ty⟩ : SNode σ) ∈ E.st.nodes)
    (ht : E.st.tyOf old = some ty) (proj : src.projection = none) (hs : SlotsBeside σ ty)
    {cs : List ChangedPlace} (changes : src.changes { path } = some cs)
    (ok : cs.any ChangedPlace.everyValue = false) (q : List PathVal)
    (hq : (cs.flatMap (changedShapes σ E.labels ty)).any (·.covers (q.map PathVal.shape)) = false) :
    E.mem v (evalAll σ v E.st) chosen q = E.mem v (evalAll σ v E.st) old q := by
  cases hv : contentValue (evalAll σ v E.st) chosen with
  | none => exact (congrFun (B.mem_fallback hn hv) q).trans rfl
  | some w =>
    have got : nodeContent σ v (evalAll σ v E.st) E.st.tyOf
        ⟨chosen, .ver (.slots old src path wk), ty⟩ = some (.owned w) :=
      (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hv)
    simp only [nodeContent, ht] at got
    obtain ⟨within, got⟩ := of_ite_some got
    obtain ⟨o, ho, got⟩ := rel_bind_some got
    obtain ⟨⟨_, p⟩, addr, got⟩ := rel_bind_some got
    rw [ho] at within
    have named := address_named B.laws addr
      (by rw [proj]; intro _ _ _ h; cases h)
      (fun _ h => by rw [proj] at h; cases h) within changes
    rw [proj] at named
    rw [B.mem_content hn hv, B.mem_named ho ht]
    dsimp only at got
    by_cases empty : p = []
    · subst p
      exact slot_leaf B.laws B.labels hs ok named (StateProof.Reaches.nil o) (.whole rfl (.refl w)) hq
    · have ne : ¬ p.isEmpty = true := fun h => empty (List.isEmpty_iff.1 h)
      rw [ite_eq_right ne] at got
      obtain ⟨_, put, eq⟩ := rel_map_some got
      cases eq
      exact slot_leaf B.laws B.labels hs ok named (reaches_write put)
        (.set rfl empty (writeAt_some put).2 (.refl _)) hq

/-- The unselected arm already holds the common predecessor. The selected
arm changes only a part named by the capture, independently of its offset. -/
theorem Base.slot_pass (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes)
    {ds : List (Nat × Der.VerDef)} (h : slotFrame E n = .ok ds) :
    ∀ d ∈ ds, Passes J d := by
  rintro d hd
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val _ => cases h; cases hd
  | ver ver =>
    cases ver with
    | cond c choice chosen other =>
      unfold slotFrame at h
      dsimp only at h
      cases hm : E.st.node? chosen with
      | none => rw [hm] at h; cases h; cases hd
      | some m =>
        rw [hm] at h
        obtain ⟨mem, eq⟩ := node?_mem hm
        obtain ⟨mname, mk, mty⟩ := m
        change mname = chosen at eq
        subst mname
        cases mk with
        | val _ => cases h; cases hd
        | ver w =>
          cases w with
          | slots old src path wk =>
            dsimp only at h
            split at h
            · next good =>
              obtain ⟨sameOld, proj, layout, types⟩ := good
              subst old
              split at h
              · next cs changes =>
                split at h
                · cases h; cases hd
                · next ok =>
                  obtain ⟨self, hself, h⟩ := bind_ok h
                  obtain ⟨prior, hprior, h⟩ := bind_ok h
                  cases pure_ok h
                  cases List.mem_singleton.1 hd
                  change Der.VerDef.holds J self [] (.kept prior (cs.flatMap (changedShapes σ E.labels ty)))
                  refine kept_holds fun q hq => ?_
                  rw [any_touches (cs := cs.flatMap (changedShapes σ E.labels ty)) (by
                    intro s hs
                    obtain ⟨_, _, hc⟩ := List.mem_flatMap.1 hs
                    exact changedShapes_ranges s hc)] at hq
                  rw [ver_mem hJ hself, ver_mem hJ hprior]
                  change E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) other q
                  rw [B.cond_mem hn types]
                  split
                  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at types
                    have same := named_ty B.laws types.1
                    rw [tyOf_of_mem B.names mem] at same
                    cases Option.some.inj same
                    exact B.slot_outside mem (named_ty B.laws types.2) proj (beside_of layout)
                      changes (Bool.eq_false_iff.2 ok) q hq
                  · rfl
              · cases h; cases hd
            · cases h; cases hd
          | _ => cases h; cases hd
    | _ => cases h; cases hd

end Kernel.ObligationProblem
