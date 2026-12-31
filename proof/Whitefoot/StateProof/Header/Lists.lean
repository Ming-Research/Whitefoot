module

public import Whitefoot.StateProof.Header.Stored

/-!
# The versions a listed version is made of (STATE-5, #2265)

`State.listedVersions` goes forward over the nodes an iteration adds. To say
what an execution did where a version is listed, the proofs go back: `Lists`
relates each version to the older ones its description rests on, and the
lemmas here give, for a write through a reference and for a call, the version
before it and the places it was asked to be listed at.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing Iterations Extend Writes CallReads CallWrites

variable {σ : StateSetting}

/-- The version `x` of the root `r` in `F` differs from `old` as `d` says, by
the versions it is made of. -/
inductive Lists (F : State σ) (r : String) (pj : Option String) (cs : List ChangedPlace) (old : String) :
    String → Differing → Prop
  | base : Lists F r pj cs old old .listed
  | node {x : String} {k : Ver} {ty : σ.Ty} {d : Differing} {known : String → Option Differing}
      (at_ : F.node? x = some ⟨x, .ver k, ty⟩) (prev : ∀ y e, known y = some e → Lists F r pj cs old y e)
      (ok : k.differing σ r pj cs known = some d) : Lists F r pj cs old x d

variable {F : State σ} {r : String} {pj : Option String} {cs : List ChangedPlace} {old : String}

/-- What the check keeps of the versions of an input. -/
theorem lists_of_lookup {entering input : State σ} (wf : WF input) {now : String} {d : Differing}
    (listed : (entering.listedVersions input r old cs).lookup now = some d) :
    Lists input r (entering.projectionOf r) cs old now d := by
  suffices good : ∀ x e, (x, e) ∈ entering.listedVersions input r old cs →
      Lists input r (entering.projectionOf r) cs old x e from good _ _ (mem_of_lookup _ listed)
  unfold State.listedVersions
  refine foldl_inv (fun l : List (String × Differing) => ∀ x e, (x, e) ∈ l →
    Lists input r (entering.projectionOf r) cs old x e) _ (fun l n hn prev => ?_) _ ?_
  · have mem : n ∈ input.nodes := List.mem_of_mem_take (List.mem_reverse.1 hn)
    obtain ⟨name, kind, t⟩ := n
    cases kind with
    | val => exact prev
    | ver k =>
      dsimp only
      split
      · split
        · next d checked =>
          intro x e hx
          rcases List.mem_cons.1 hx with eq | rest
          · cases eq
            exact .node (node?_of_mem wf.nodup mem) (fun y e got => prev _ _ (mem_of_lookup l got)) checked
          · exact prev _ _ rest
        · exact prev
      · exact prev
  · intro x e mem
    cases List.mem_singleton.1 mem
    exact .base

theorem Lists.out {x : String} {d : Differing} (L : Lists F r pj cs old x d) {n : String} {k : Ver} {ty : σ.Ty}
    (at_ : F.node? x = some ⟨n, .ver k, ty⟩) (ne : x ≠ old) :
    ∃ known : String → Option Differing, (∀ y e, known y = some e → Lists F r pj cs old y e) ∧
      k.differing σ r pj cs known = some d := by
  cases L with
  | base => exact absurd rfl ne
  | node found prev ok =>
    rw [at_] at found
    cases found
    exact ⟨_, prev, ok⟩

/-! ## One definition back -/

/-- The conditions under which a table row's window is still to be given. -/
def Pending : Differing → Cond × Option TargetChoice → Prop
  | .window _ _ (some due), x => x ∈ due
  | _, _ => False

variable {known : String → Option Differing} {d : Differing}

theorem cond_out {c : Cond} {choice : Option TargetChoice} {yes no : String}
    (h : (Ver.cond c choice yes no).differing σ r pj cs known = some d) :
    ∃ d1 d2, known yes = some d1 ∧ known no = some d2 ∧ (d = .listed → d2 = .listed) ∧
      (d1 = .listed ∨ Pending d (c, choice)) ∧ ∀ x, Pending d2 x → Pending d x := by
  simp only [Ver.differing] at h
  split at h
  · next left right =>
    cases h
    exact ⟨_, _, left, right, fun _ => rfl, .inl rfl, fun _ h => h⟩
  · next src before left right =>
    cases h
    exact ⟨_, _, left, right, fun _ => rfl, .inr List.mem_cons_self, fun _ h => h.elim⟩
  · next src before src' before' due left right =>
    split at h
    · cases h
      exact ⟨_, _, left, right, fun h => (nomatch h), .inr List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h⟩
    · cases h
  · cases h

theorem region_out {o before : String} {src : RangeSource} {row : RowRegion}
    (h : (Ver.region o before src row).differing σ r pj cs known = some d) :
    known before = some .listed ∧ src.locs.isEmpty = false ∧
      (d = .listed → (src.changes row).any (placesListed cs) = true) := by
  simp only [Ver.differing] at h
  split at h
  · next ok =>
    obtain ⟨ok, first⟩ := Bool.and_eq_true_iff.1 ok
    refine ⟨beq_iff_eq.1 first, by simpa using (Bool.and_eq_true_iff.1 ok).2, fun listed => ?_⟩
    split at h
    · next both => exact (Bool.and_eq_true_iff.1 both).2
    · exfalso
      rw [listed] at h
      split at h
      · cases h
      · split at h <;> cases h
      · cases h
  · cases h

theorem stored_out {o : String} {call : TableCall} {k : Nat} {t : TableTarget}
    (h : (Ver.stored o call k t).differing σ r pj cs known = some d) :
    known t.before = some .listed ∧ ∃ d0, known o = some d0 ∧ (σ.changesLess call.callee = false → d0 = .listed) ∧
      ∀ x, Pending d0 x → Pending d x ∨ (t.target.cond, t.target.choice) = x := by
  simp only [Ver.differing] at h
  obtain ⟨ok, h⟩ := Option.ite_none_right_eq_some.1 h
  refine ⟨beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2, ?_⟩
  split at h
  · next is => exact ⟨_, is, fun _ => rfl, fun _ h => h.elim⟩
  · next src before due is =>
    refine ⟨_, is, fun no => ?_, fun x mem => ?_⟩
    · split at h
      · next yes =>
        rw [yes.2.2] at no
        cases no
      · cases h
    · have mem : x ∈ due := mem
      split at h
      · by_cases same : x = (t.target.cond, t.target.choice)
        · exact .inr same.symm
        · have left : x ∈ due.filter (· != (t.target.cond, t.target.choice)) :=
            List.mem_filter.2 ⟨mem, bne_iff_ne.2 same⟩
          cases rest : due.filter (· != (t.target.cond, t.target.choice)) with
          | nil =>
            rw [rest] at left
            cases left
          | cons a b =>
            rw [rest] at h left
            cases h
            exact .inl left
      · cases h
  · cases h

/-- A write of a part of the root names the place it was asked to be listed at. -/
theorem direct_out {st : State σ} {o : String} {path : SPath} {wk : WriteKind}
    (h : (st.writeVersion r o path wk).differing σ r pj cs known = some d) :
    known o = some .listed ∧ (st.projectionOf r = none → placesListed cs [{ path := path }] = true) := by
  unfold State.writeVersion at h
  split at h
  · next c hc =>
    simp only [Ver.differing] at h
    split at h
    · next ok =>
      exact ⟨beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2, fun no => by rw [no] at hc; cases hc⟩
    · cases h
  · simp only [Ver.differing] at h
    split at h
    · next ok =>
      exact ⟨beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2,
        fun _ => (Bool.and_eq_true_iff.1 ok).2⟩
    · cases h

/-! ## A write through a reference -/

/-- Before a write through a reference, by each target of the version's root. -/
theorem fold_lists {st : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource} (formed : ThroughFormed st ref targets place wk ver region)
    (hold : st.has old = true) :
    ∀ (l : List RefTarget) (k : Nat) (s : State σ), (∀ t ∈ l, t ∈ targets) → k + l.length ≤ targets.length →
      Stage st s ver k → NodesKept ((l.zipIdx k).foldl (throughStep ref place wk ver region) s) F →
      ∀ {n : String} {d : Differing}, ((l.zipIdx k).foldl (throughStep ref place wk ver region) s).rootVer r = some n →
        Lists F r pj cs old n d →
        ∃ n0 d0, s.rootVer r = some n0 ∧ Lists F r pj cs old n0 d0 ∧ (d = .listed → d0 = .listed) ∧
          (∀ x, Pending d0 x → Pending d x) ∧
          ∀ t ∈ l, t.root = r → ∃ (o : String) (known : String → Option Differing) (d1 : Differing),
            (∀ y e, known y = some e → Lists F r pj cs old y e) ∧
            (throughVersion ref place wk region st t o).differing σ r pj cs known = some d1 ∧
            (d1 = .listed ∨ Pending d (t.cond, t.choice))
  | [], _, _, _, _, _, _, n, d, at_, L => ⟨n, d, at_, L, id, fun _ h => h, fun _ h => nomatch h⟩
  | t :: l, k, s, mem, len, stage, kept, n, d, at_, L => by
    rw [List.length_cons] at len
    rw [List.zipIdx_cons, List.foldl_cons] at kept at_
    have lt : k < targets.length := by omega
    obtain ⟨stage1, does⟩ := step_spec formed lt (mem t List.mem_cons_self) stage
    have mem1 : ∀ x ∈ l, x ∈ targets := fun x hx => mem x (List.mem_cons_of_mem _ hx)
    have len1 : k + 1 + l.length ≤ targets.length := by omega
    have more := (fold_stage formed l (k + 1) _ mem1 len1 stage1).2
    obtain ⟨n1, d1, at1, L1, listed1, pending1, each⟩ := fold_lists formed hold l (k + 1) _ mem1 len1 stage1 kept at_ L
    have hF : NodesKept (throughStep ref place wk ver region s (t, k)) F := fun x m hx => kept x m (more x m hx)
    have fresh : ∀ {y : String}, VersionName st y → y ≠ old := by
      intro y name eq
      have new := name.new
      rw [eq, hold] at new
      cases new
    rcases does with ⟨same, none_⟩ | ⟨o, ty, P⟩
    · rw [same] at at1
      refine ⟨n1, d1, at1, L1, listed1, pending1, fun t' ht' root => ?_⟩
      rcases List.mem_cons.1 ht' with eq | ht'
      · rw [← eq, root, at1] at none_
        cases none_
      · exact each t' ht' root
    · by_cases root : t.root = r
      · rw [← root, P.self] at at1
        cases at1
        obtain ⟨known, prev, ok⟩ := L1.out (hF _ _ P.chosen) (fresh (formed.names k lt).2)
        obtain ⟨e1, e2, yes, no, c1, c2, c3⟩ := cond_out ok
        obtain ⟨known', prev', ok'⟩ := (prev _ _ yes).out (hF _ _ P.written) (fresh (formed.names k lt).1)
        rw [throughVersion_rooted stage.inv.rooted] at ok'
        refine ⟨o, e2, by rw [← root]; exact P.rootVer, prev _ _ no, fun h => c1 (listed1 h), fun x h => pending1 x (c3 x h),
          fun t' ht' root => ?_⟩
        rcases List.mem_cons.1 ht' with eq | ht'
        · rw [eq]
          exact ⟨o, known', e1, prev', ok', c2.imp id (pending1 _)⟩
        · exact each t' ht' root
      · rw [P.other r fun h => root h.symm] at at1
        refine ⟨n1, d1, at1, L1, listed1, pending1, fun t' ht' root' => ?_⟩
        rcases List.mem_cons.1 ht' with eq | ht'
        · rw [eq] at root'
          exact absurd root' root
        · exact each t' ht' root'

/-- Before a write a step makes through a reference: each target of a listed
version's root is written at listed places. -/
theorem through_lists {st : State σ} (w : WF st) {ref : String} {targets : List RefTarget} {place : SPath}
    {wk : WriteKind} {ver : String} {region : State.ThroughSource}
    (formed : ThroughFormed st ref targets place wk ver region) (hold : st.has old = true)
    (kept : NodesKept (st.writeThrough ref targets place wk ver region) F) {n : String} {d : Differing}
    (at_ : (st.writeThrough ref targets place wk ver region).rootVer r = some n) (L : Lists F r pj cs old n d) :
    ∃ n0 d0, st.rootVer r = some n0 ∧ Lists F r pj cs old n0 d0 ∧ (d = .listed → d0 = .listed) ∧
      (∀ x, Pending d0 x → Pending d x) ∧
      ∀ t ∈ targets, t.root = r → ∃ (o : String) (known : String → Option Differing) (d1 : Differing),
        (∀ y e, known y = some e → Lists F r pj cs old y e) ∧
        (throughVersion ref place wk region st t o).differing σ r pj cs known = some d1 ∧
        (d1 = .listed ∨ Pending d (t.cond, t.choice)) := by
  rw [writeThrough_eq] at kept at_
  exact fold_lists formed hold targets 0 st (fun _ h => h) (by omega) (Stage.start w ver) kept at_ L

/-! ## A call -/

/-- The entry's changes below the root are listed, or a table row is yet to
give the window the entry stands for. -/
def RowListed (st : State σ) (cs : List ChangedPlace) (d : Differing) (e : String × RowRegion) (t : RefTarget) : Prop :=
  (st.writeSource (st.locationsOf t) t.root e.1).locs.isEmpty = false ∧
    (((st.writeSource (st.locationsOf t) t.root e.1).changes e.2).any (placesListed cs) = true ∨
      Pending d (t.cond, t.choice))

/-- Before the entries of a call's row. -/
theorem writes_lists (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (cf : CallFormed info st)
    (hold : st.has old = true) {o : String} (ho : st.rootVer r = some o) :
    ∀ (l : List (String × RowRegion)) (k : Nat) (S : State σ), (∀ e ∈ l, e ∈ callWrites σ info st.canon) →
      Wrote info.site k 0 st S → ThroughInv st S → NodesKept ((l.zipIdx k).foldl (writeStep info st) S) F →
      ∀ {n : String} {d : Differing}, ((l.zipIdx k).foldl (writeStep info st) S).rootVer r = some n →
        Lists F r pj cs old n d →
        ∃ n0 d0, S.rootVer r = some n0 ∧ Lists F r pj cs old n0 d0 ∧ (d = .listed → d0 = .listed) ∧
          (∀ x, Pending d0 x → Pending d x) ∧
          ∀ e ∈ l, ∀ t ∈ st.targetsOf st.nodes.length e.1, t.root = r → Lists F r pj cs old o .listed ∧ RowListed st cs d e t
  | [], _, _, _, _, _, _, n, d, at_, L => ⟨n, d, at_, L, id, fun _ h => h, fun _ h => nomatch h⟩
  | e :: l, k, S, mem, W, I, kept, n, d, at_, L => by
    rw [List.zipIdx_cons, List.foldl_cons] at kept at_
    have he := mem e List.mem_cons_self
    have W' : Wrote info.site (k + 1) 0 st (writeStep info st S (e, k)) :=
      writeThrough_wrote W cf.formed.nodes _ _ _ _ rfl _
    have more := writes_kept info st (l.zipIdx (k + 1)) (writeStep info st S (e, k))
    obtain ⟨n1, d1, at1, L1, listed1, pending1, each⟩ := writes_lists laws w cf hold ho l (k + 1) _
      (fun x hx => mem x (List.mem_cons_of_mem _ hx)) W' (step_inv laws w cf I he k) kept at_ L
    have hF : NodesKept (writeStep info st S (e, k)) F := fun x m hx => kept x m (more x m hx)
    have step : writeStep info st S (e, k) = S.writeThrough e.1 (st.targetsOf st.nodes.length e.1)
        (e.2.path ++ e.2.suffix) .effect (info.writeName k) { locs := st.locationsOf, entry := some (e.2, st.roots) } := by
      unfold writeStep
      rw [entry_targets w W I (entry_reads w cf he).1]
    rw [step] at at1 hF
    obtain ⟨n0, d0, at0, L0, listed0, pending0, targets⟩ :=
      through_lists I.wf (entry_formed laws w cf W I he) (I.rooted.adds.kept.has hold) hF at1 L1
    refine ⟨n0, d0, at0, L0, fun h => listed0 (listed1 h), fun x h => pending1 x (pending0 x h), fun e' he' t ht root => ?_⟩
    rcases List.mem_cons.1 he' with eq | he'
    · rw [eq] at ht ⊢
      obtain ⟨o', known, d2, prev, ok, open_⟩ := targets t ht root
      have ok : (Ver.region o' ((st.roots.lookup t.root).getD o') (S.writeSource (st.locationsOf t) t.root e.1) e.2).differing
          σ r pj cs known = some d2 := ok
      have first : st.roots.lookup t.root = some o := by
        rw [root]
        exact ho
      rw [I.rooted.writeSource, first] at ok
      obtain ⟨before, some_, listed⟩ := region_out ok
      exact ⟨prev _ _ before, some_, open_.imp listed (pending1 _)⟩
    · exact each e' he' t ht root

theorem stored_kept (site : String) (c : TableCall) (s : State σ) (x : Nat × TableTarget) :
    NodesKept s (storedStep site c s x) := by
  intro y m h
  unfold storedStep
  split
  · split
    · obtain ⟨_, new, _⟩ := unused_apart s s!"{site} row {x.1}" []
      refine (addNode_node?_ne s _ _ _ fun eq => ?_).trans h
      rw [← eq] at new
      unfold State.has at new
      rw [h] at new
      cases new
    · exact h
  · exact h

/-- Before the windows a table row gives. -/
theorem stored_lists (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (cf : CallFormed info st)
    (hold : st.has old = true) {o op : String} (ho : st.rootVer r = some o) :
    ∀ (l : List (Nat × TableTarget)) (S : State σ), (∀ x ∈ l, x ∈ (tableCall st info op).windows) →
      ThroughInv st S → NodesKept (l.foldl (storedStep info.site (tableCall st info op)) S) F →
      ∀ {n : String} {d : Differing}, (l.foldl (storedStep info.site (tableCall st info op)) S).rootVer r = some n →
        Lists F r pj cs old n d →
        ∃ n0 d0, S.rootVer r = some n0 ∧ Lists F r pj cs old n0 d0 ∧
          (d = .listed → d0 = .listed ∨ Lists F r pj cs old o .listed) ∧
          (σ.changesLess info.callee = false → d = .listed → d0 = .listed) ∧
          ∀ x, Pending d0 x → Pending d x ∨ ∃ y ∈ l, y.2.src.root = r ∧ (y.2.target.cond, y.2.target.choice) = x
  | [], _, _, _, _, n, d, at_, L => ⟨n, d, at_, L, .inl, fun _ h => h, fun _ h => .inl h⟩
  | (k, t) :: l, S, mem, I, kept, n, d, at_, L => by
    rw [List.foldl_cons] at kept at_
    have hx := mem (k, t) List.mem_cons_self
    have I' := storedStep_inv laws cf (tableCall_has w cf op) I hx
    have mem' : ∀ x ∈ l, x ∈ (tableCall st info op).windows := fun x h => mem x (List.mem_cons_of_mem _ h)
    obtain ⟨n1, d1, at1, L1, listed1, less1, pending1⟩ :=
      stored_lists laws w cf hold ho l _ mem' I' kept at_ L
    have more : NodesKept (storedStep info.site (tableCall st info op) S (k, t))
        (l.foldl (storedStep info.site (tableCall st info op)) (storedStep info.site (tableCall st info op) S (k, t))) :=
      foldl_inv (NodesKept (storedStep info.site (tableCall st info op) S (k, t))) l
        (fun s x _ h y m hy => stored_kept _ _ s x y m (h y m hy)) _ fun _ _ h => h
    have hF : NodesKept (storedStep info.site (tableCall st info op) S (k, t)) F := fun x m hx => kept x m (more x m hx)
    have back : (∀ x, Pending d1 x → Pending d x ∨ ∃ y ∈ (k, t) :: l, y.2.src.root = r ∧
        (y.2.target.cond, y.2.target.choice) = x) := fun x h => (pending1 x h).imp id
      fun ⟨y, hy, rest⟩ => ⟨y, List.mem_cons_of_mem _ hy, rest⟩
    unfold storedStep at at1 hF
    dsimp only at at1 hF
    cases hr : S.rootVer t.src.root with
    | none =>
      rw [hr] at at1
      exact ⟨n1, d1, at1, L1, listed1, less1, back⟩
    | some o1 =>
      rw [hr] at at1 hF
      dsimp only at at1 hF
      cases hty : S.tyOf o1 with
      | none =>
        rw [hty] at at1
        exact ⟨n1, d1, at1, L1, listed1, less1, back⟩
      | some ty =>
        rw [hty] at at1 hF
        dsimp only at at1 hF
        obtain ⟨_, new, _⟩ := unused_apart S s!"{info.site} row {k}" []
        generalize S.unused s!"{info.site} row {k}" = ver at new at1 hF
        by_cases root : r = t.src.root
        · rw [root, setRoot_rootVer_self] at at1
          rw [← Option.some.inj at1] at L1
          have ne : ver ≠ old := by
            intro eq
            rw [eq, I.rooted.adds.kept.has hold] at new
            cases new
          obtain ⟨known, prev, ok⟩ := L1.out (hF _ _ (addNode_node?_self S ver _ ty new)) ne
          obtain ⟨before, d0, is, less, pending⟩ := stored_out ok
          obtain ⟨_, _, b, _, _, first, eq⟩ := tableTarget_spec (windows_targets hx)
          have b_ : t.before = b := congrArg TableTarget.before eq
          have r_ : t.src.root = t.target.root := congrArg (fun z : TableTarget => z.src.root) eq
          rw [← r_, ← root, ho] at first
          rw [b_, ← Option.some.inj first] at before
          refine ⟨o1, d0, by rw [root]; exact hr, prev _ _ is, fun _ => .inr (prev _ _ before),
            fun no _ => less no, fun x h => ?_⟩
          rcases pending x h with h | h
          · exact back x h
          · exact .inr ⟨(k, t), List.mem_cons_self, root.symm, h⟩
        · rw [setRoot_rootVer_ne _ _ root] at at1
          unfold State.rootVer at at1
          rw [addNode_roots] at at1
          exact ⟨n1, d1, at1, L1, listed1, less1, back⟩

/-- Before a call: where a root's version after it is listed, so is the one
before, and each entry that may write the root changes listed places, or
stands for a window of the root that the call's table row gives. -/
theorem call_lists (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (cf : CallFormed info st)
    (hold : st.has old = true) {o : String} (ho : st.rootVer r = some o) (kept : NodesKept (callValued σ st info) F)
    {n : String} (at_ : (callValued σ st info).rootVer r = some n) (L : Lists F r pj cs old n .listed) :
    Lists F r pj cs old o .listed ∧ ∀ e ∈ callWrites σ info st.canon, ∀ t ∈ st.targetsOf st.nodes.length e.1, t.root = r →
      (st.writeSource (st.locationsOf t) t.root e.1).locs.isEmpty = false ∧
        (((st.writeSource (st.locationsOf t) t.root e.1).changes e.2).any (placesListed cs) = true ∨
          ∃ op, σ.rowOp info.callee = some op ∧ σ.changesLess info.callee = true ∧
            ∃ y ∈ (tableCall st info op).windows, y.2.src.root = r ∧ y.2.target.cond = t.cond ∧
              y.2.target.choice = t.choice) := by
  have I := callWritten_inv laws w cf
  have entries : ∀ {n1 : String} {d1 : Differing}, NodesKept (callWritten σ st info) F →
      (callWritten σ st info).rootVer r = some n1 → Lists F r pj cs old n1 d1 →
      (d1 = .listed → Lists F r pj cs old o .listed) ∧ ∀ e ∈ callWrites σ info st.canon,
        ∀ t ∈ st.targetsOf st.nodes.length e.1, t.root = r → Lists F r pj cs old o .listed ∧ RowListed st cs d1 e t := by
    intro n1 d1 hF at1 L1
    rw [callWritten_eq] at hF at1
    obtain ⟨n0, d0, at0, L0, listed, _, each⟩ := writes_lists laws w cf hold ho (callWrites σ info st.canon) 0 st
      (fun _ h => h) (Wrote.refl w.wellFormed) (ThroughInv.start w) hF at1 L1
    rw [ho] at at0
    cases at0
    exact ⟨fun h => by rw [listed h] at L0; exact L0, each⟩
  unfold callValued at kept at_
  cases hop : σ.rowOp info.callee with
  | none =>
    rw [hop] at kept at_
    obtain ⟨first, each⟩ := entries kept at_ L
    refine ⟨first rfl, fun e he t ht root => ?_⟩
    obtain ⟨_, some_, h⟩ := each e he t ht root
    exact ⟨some_, h.imp id fun h => h.elim⟩
  | some op =>
    rw [hop] at kept at_
    dsimp only at kept at_
    have more : NodesKept (callWritten σ st info)
        ((tableCall st info op).windows.foldl (storedStep info.site (tableCall st info op)) (callWritten σ st info)) :=
      foldl_inv (NodesKept (callWritten σ st info)) _
        (fun s x _ h y m hy => stored_kept _ _ s x y m (h y m hy)) _ fun _ _ h => h
    obtain ⟨n1, d1, at1, L1, listed1, less1, pending1⟩ := stored_lists laws w cf hold ho (op := op)
      (tableCall st info op).windows (callWritten σ st info) (fun _ h => h) I kept at_ L
    obtain ⟨first, each⟩ := entries (fun x m hx => kept x m (more x m hx)) at1 L1
    refine ⟨(listed1 rfl).elim first id, fun e he t ht root => ?_⟩
    obtain ⟨_, some_, h⟩ := each e he t ht root
    refine ⟨some_, h.imp id fun h => ⟨op, rfl, ?_, ?_⟩⟩
    · cases less : σ.changesLess info.callee with
      | true => rfl
      | false =>
        rw [less1 less rfl] at h
        exact h.elim
    · obtain ⟨y, hy, hr, eq⟩ := (pending1 _ h).resolve_left fun h => h
      exact ⟨y, hy, hr, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

end HeaderPlaces
end StateProof
end Kernel
