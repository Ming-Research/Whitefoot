module

public import Whitefoot.DescribeProof.KnownReferents.Row
public import Whitefoot.DescribeProof.ScopeWalk

/-!
# A statement's first state has bindings and their referents only (part L8, #2350)

A row holds a value it takes apart in a root of the machine's own, and lets the
root leave before the row ends (`symEdges_tidy`). The slots of a part move are
there only between the move's two rows. So a state at the first row of a
statement has no root but a binding in scope there and what a binding refers to
(`first_named`).
-/

@[expose] public section


namespace Kernel.DescribeProof.ScopeRoots

open RootTypes (leaving AllWanted Typed WalkOk At EdgeKeeps Want Clean goneOn applyAll_wf base_all part_placed
  walk_ok entry_formed)
open StateProof
open _root_.Kernel.DescribeProof.Formed hiding Plain Goes

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt} {pos : SPos} {s : Tree} {r : String} {est : List String}

/-! ## Acts that let the machine's own roots leave -/

/-- No act gives the state a root of the machine's own. -/
def Free (acts : List (Act σ)) : Prop := ∀ act ∈ acts, ∀ r, Roots act r → ¬RootTypes.Machine r

/-- Each root of the machine's own that the acts give the state is one of the
statement at the position, and leaves after it was last made. -/
def Tidy (pos : SPos) (acts : List (Act σ)) : Prop :=
  ∀ r, RootTypes.Machine r → Makes acts r → (∃ w ∈ RootTypes.machineWords, binderName w pos = r) ∧
    ∃ xs ys, acts = xs ++ Act.leave r :: ys ∧ ¬Makes ys r

theorem free_nil : Free (σ := σ) [] := fun _ h => by cases h

theorem free_append {xs ys : List (Act σ)} (h : Free xs) (h' : Free ys) : Free (xs ++ ys) :=
  fun act mem => (List.mem_append.mp mem).elim (h act) (h' act)

theorem free_cons {a : Act σ} {xs : List (Act σ)} (h : ∀ r, Roots a r → ¬RootTypes.Machine r) (h' : Free xs) :
    Free (a :: xs) := fun act mem => (List.mem_cons.mp mem).elim (fun e => e ▸ h) (h' act)

theorem free_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, ∀ r, Roots (g x) r → ¬RootTypes.Machine r) :
    Free (l.map g) := fun act mem => by
  obtain ⟨x, there, rfl⟩ := List.mem_map.mp mem
  exact h x there

theorem free_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Free (g x)) :
    Free (l.flatMap g) := fun act mem => by
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.mp mem
  exact h x there act mem

theorem free_rootless {acts : List (Act σ)} (h : Rootless acts) : Free acts := fun act mem _ is =>
  absurd ⟨act, mem, is⟩ (makes_rootless h)

theorem free_leaving {l : List String} : Free (σ := σ) (l.map Act.leave) := fun _ mem _ is => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact False.elim is

theorem free_leaves {α : Type _} {l : List α} {g : α → String} : Free (σ := σ) (l.map fun x => Act.leave (g x)) :=
  free_map fun _ _ _ no => False.elim no

/-- Nor do the releases before a transfer. -/
theorem free_held (f : SourceFn) (pos : SPos) : Free (σ := σ) (heldAtTransfer f pos) := by
  intro act mem r is
  unfold heldAtTransfer at mem
  obtain ⟨⟨_, root⟩, _, rfl⟩ := List.mem_map.1 mem
  exact False.elim is

theorem Free.tidy {acts : List (Act σ)} (h : Free acts) : Tidy pos acts := fun r m ⟨act, mem, is⟩ =>
  absurd m (h act mem r is)

theorem tidy_nil : Tidy (σ := σ) pos [] := Free.tidy free_nil

theorem makes_left {xs ys : List (Act σ)} (h : Makes xs r) : Makes (xs ++ ys) r := by
  obtain ⟨act, mem, is⟩ := h
  exact ⟨act, List.mem_append_left _ mem, is⟩

theorem tidy_append {xs ys : List (Act σ)} (h : Tidy pos xs) (h' : Tidy pos ys) : Tidy pos (xs ++ ys) := by
  intro r m made
  by_cases last : Makes ys r
  · obtain ⟨is, as, bs, eq, no⟩ := h' r m last
    exact ⟨is, xs ++ as, bs, by simp only [eq, List.append_assoc], no⟩
  · obtain ⟨is, as, bs, eq, no⟩ := h r m ((makes_append made).resolve_right last)
    exact ⟨is, as, bs ++ ys, by simp only [eq, List.append_assoc, List.cons_append],
      fun made => (makes_append made).elim no last⟩

theorem tidy_flat {α : Type _} {g : α → List (Act σ)} : ∀ {l : List α}, (∀ x ∈ l, Tidy pos (g x)) →
    Tidy pos (l.flatMap g)
  | [], _ => tidy_nil
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact tidy_append (h x List.mem_cons_self) (tidy_flat fun y mem => h y (List.mem_cons_of_mem _ mem))

/-- A value held in a root of the machine's own while the acts between read it. -/
theorem tidy_held {w y v ver : String} {mid : List (Act σ)} (word : w ∈ RootTypes.machineWords) (h : Tidy pos mid) :
    Tidy pos ([Act.declare y (binderName w pos) v ver] ++ mid ++ [Act.leave (binderName w pos)]) := by
  intro r m made
  by_cases same : r = binderName w pos
  · subst same
    refine ⟨⟨w, word, rfl⟩, [Act.declare y (binderName w pos) v ver] ++ mid, [], rfl, ?_⟩
    rintro ⟨_, no, _⟩
    cases no
  · have inside : Makes mid r := by
      rcases makes_append made with made | ⟨act, mem, is⟩
      · rcases makes_append made with ⟨act, mem, is⟩ | made
        · obtain rfl := List.mem_singleton.mp mem
          exact (same is).elim
        · exact made
      · obtain rfl := List.mem_singleton.mp mem
        exact False.elim is
    obtain ⟨is, as, bs, eq, no⟩ := h r m inside
    refine ⟨is, Act.declare y (binderName w pos) v ver :: as, bs ++ [Act.leave (binderName w pos)], by simp [eq], ?_⟩
    intro made
    rcases makes_append made with made | ⟨act, mem, is⟩
    · exact no made
    · obtain rfl := List.mem_singleton.mp mem
      exact is

theorem tidy_around {w y v ver : String} {mid : List (Act σ)} (word : w ∈ RootTypes.machineWords) (h : Tidy pos mid) :
    Tidy pos (Act.declare y (binderName w pos) v ver :: mid ++ [Act.leave (binderName w pos)]) := tidy_held word h

/-- The acts of a success: its fact, then its payload read from the outcome. -/
theorem tidy_success {w y v ver : String} {a b c : Act σ} (word : w ∈ RootTypes.machineWords) (ha : Free [a])
    (hbc : Free [b, c]) :
    Tidy pos [a, Act.declare y (binderName w pos) v ver, b, c, Act.leave (binderName w pos)] :=
  tidy_append (xs := [a]) (Free.tidy ha) (tidy_around (mid := [b, c]) word (Free.tidy hbc))

/-- The acts of a failure: its error read from the outcome, then the value made
of it. -/
theorem tidy_failure {w y v ver : String} {a b c : Act σ} (word : w ∈ RootTypes.machineWords) (ha : Free [a])
    (hb : Free [b]) (hc : Free [c]) :
    Tidy pos [a, Act.declare y (binderName w pos) v ver, b, Act.leave (binderName w pos), c] :=
  tidy_append (xs := [a]) (Free.tidy ha) (tidy_append
    (xs := [Act.declare y (binderName w pos) v ver, b, Act.leave (binderName w pos)])
    (tidy_around (mid := [b]) word (Free.tidy hb)) (Free.tidy hc))

/-! ## Edges -/

/-- Each edge that goes on to a point has such acts, before its call and after. -/
def AllTidy (pos : SPos) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.exit = none → Tidy pos e.acts ∧ ∀ c, e.call = some c → Tidy pos c.after

theorem edges_nil : AllTidy (σ := σ) pos [] := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : AllTidy pos xs) (h' : AllTidy pos ys) : AllTidy pos (xs ++ ys) :=
  fun e mem => (List.mem_append.mp mem).elim (h e) (h' e)

theorem edges_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, AllTidy pos (g x)) :
    AllTidy pos (l.flatMap g) := fun e mem => by
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.mp mem
  exact h x there e mem

theorem edges_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).exit = e.exit ∧ (g e).call = e.call ∧ (g e).acts = e.acts) (h : AllTidy pos es) :
    AllTidy pos (es.map g) := fun e mem none_ => by
  obtain ⟨e', there, rfl⟩ := List.mem_map.mp mem
  obtain ⟨exit, call, acts⟩ := same e'
  rw [call, acts]
  exact h e' there (exit.symm.trans none_)

theorem edges_exit {es : List (SymEdge σ)} (h : ∀ e ∈ es, e.exit ≠ none) : AllTidy pos es :=
  fun e mem none_ => absurd none_ (h e mem)

theorem edges_made {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} (h : Tidy pos acts) (h' : ∀ c, call = some c → Tidy pos c.after) :
    AllTidy pos (mkEdge f pt est k q acts call owns) := by
  intro e he _
  unfold mkEdge at he
  obtain ⟨⟨⟨_, _⟩, _⟩, _, he⟩ := List.mem_map.mp he
  dsimp only at he
  cases call with
  | none =>
    subst he
    exact ⟨tidy_append h (Free.tidy free_leaving), fun _ no => by cases no⟩
  | some c =>
    subst he
    refine ⟨h, fun c' same => ?_⟩
    cases same
    exact tidy_append (h' c rfl) (Free.tidy free_leaving)

/-! ## The arms of a match -/

/-- What an arm binds its payloads from is held around the acts that read it. -/
def HoldsTidy (pos : SPos) (m : Option (Matched σ)) : Prop :=
  Gives m fun m => ∀ mid, Tidy pos mid → Tidy pos (m.hold ++ mid ++ m.drop)

theorem value_tidy (v : String) : HoldsTidy (σ := σ) pos (some (.value (binderName "%scrutinee" pos) v)) :=
  gives_some fun _ h => tidy_held (w := "%scrutinee") (by decide) h

theorem matched_tidy (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (v : String) (e : Tree) :
    HoldsTidy pos (matchedOf rd refOf fuel (binderName "%scrutinee" pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsTidy pos (some m) := fun m hh hd =>
    gives_some fun mid h => by
      rw [hh, hd, List.nil_append, List.append_nil]
      exact h
  have place : ∀ p : Tree, HoldsTidy pos ((placeActs rd v fuel p).bind fun (_, q) =>
      match q.root, q.through.or (if (scrutineeThrough? e).isSome then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !(scrutineeThrough? e).isSome,
          refTy := fun variant field =>
            ((rd.exprTy (dispatchedExpr e)).bind (σ.payloadField · variant field)).bind fun (_, ty) => refOf ty }
      | none, none => none) := by
    intro p
    refine gives_bind (gives_any _) fun ⟨_, q⟩ _ => ?_
    dsimp only
    split
    · exact plain _ rfl rfl
    · exact plain _ rfl rfl
    · exact gives_none
  unfold matchedOf
  dsimp only
  split
  · exact place _
  · split
    · exact place _
    · exact value_tidy _
  · exact value_tidy _

theorem payload_free {m : Matched σ} {name variant field : String} :
    Gives (m.payload name variant field) fun a => ∀ r, Roots a r → ¬RootTypes.Machine r := by
  unfold Matched.payload
  split
  · exact gives_map (gives_any _) fun _ _ _ no => False.elim no
  · exact gives_map (gives_any _) fun _ _ _ no => False.elim no
  · split
    · exact gives_some fun _ no => False.elim no
    · exact gives_map (gives_any _) fun _ _ _ no => False.elim no

/-- A binder written with none of the machine's words has no root of its own. -/
theorem word_free {x y v ver : String} {q : SPos} (h : x ∉ RootTypes.machineWords) :
    ∀ r, Roots (σ := σ) (.declare y (binderName x q) v ver) r → ¬RootTypes.Machine r := by
  rintro r is ⟨w, word, q', same⟩
  have is : r = binderName x q := is
  exact h (RootTypes.binder_name (is.symm.trans same) ▸ word)

theorem arm_tidy {m : Option (Matched σ)} {after steps : List (Act σ)} {v : String} (hm : HoldsTidy pos m)
    (free : Free after)
    (binders : ∀ (k : Nat) arm, (armsOf s)[k]? = some arm → ∀ p ∈ armBinders arm, p.2 ∉ RootTypes.machineWords)
    (step : RootTypes.ArmStep s pos v m after steps) : Tidy pos steps := by
  obtain ⟨a, k, pats, n, at_, rfl | ⟨m', t, rest, takes, rfl, _, rfl, each⟩⟩ := step
  · exact Free.tidy (free_cons (fun _ no => False.elim no) free)
  · have first : Free (takes.map (·.1)) := free_map fun p hp => by
      obtain ⟨b, _, name, take, ver, made, rfl⟩ := each p hp
      exact payload_free _ made
    have second : Free (takes.map (·.2)) := free_map fun p hp => by
      obtain ⟨b, hb, name, take, ver, _, rfl⟩ := each p hp
      exact word_free (binders k a at_ b hb)
    have inner := hm m' rfl (takes.map (·.1) ++ after ++ takes.map (·.2))
      (Free.tidy (free_append (free_append first free) second))
    have fact : Tidy pos [Act.arm (σ := σ) v pats k n] := Free.tidy (free_cons (fun _ no => False.elim no) free_nil)
    have whole := tidy_append fact inner
    simp only [List.append_assoc] at whole
    simp only [List.append_assoc]
    exact whole

/-! ## The edges of a statement's row -/

section Source

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem root_free {b y v ver : String} (h : b ∈ bindingRoots f) :
    ∀ r, Roots (σ := σ) (.declare y b v ver) r → ¬RootTypes.Machine r := by
  intro r is m
  obtain rfl : r = b := is
  exact RootTypes.machine_no_binding reads hf m h

theorem declare_tidy {b y v ver : String} (h : b ∈ bindingRoots f) :
    Tidy (σ := σ) pos [Act.declare y b v ver] :=
  Free.tidy (free_cons (root_free reads hf h) free_nil)

/-- The binders of a match's arms are written in the source, also where the match
reads held values. -/
theorem arms_free {s0 : Tree} {m : PartMove} (hs : stmtAt f.body pos = some s0) (b : RootTypes.Back s0 m s)
    (kind : (testKind? s).getD s.prod = "match_stmt") :
    ∀ (k : Nat) arm, (armsOf s)[k]? = some arm → ∀ p ∈ armBinders arm, p.2 ∉ RootTypes.machineWords := by
  have D := RootTypes.stmt_derived reads hf hs
  obtain ⟨plain, _, _, _, _, kids, _⟩ :=
    RootTypes.matched_back b (RootTypes.root_of D) (RootTypes.matched_kind kind)
  intro k arm ha p hp
  obtain ⟨ha0, hp0, _⟩ := RootTypes.arm_back b plain kids ha hp
  exact ((RootTypes.arm_wrote (List.mem_of_getElem? ha0) (RootTypes.binder_wrote p hp0)).free D).2

set_option maxHeartbeats 4000000 in
/-- Each edge of a statement's row lets the machine's own roots leave. -/
theorem stmtEdges_tidy {P : Prop} {rd : ActReads σ} {B : String → Option σ.Ty}
    (T : RootTypes.RowTypes prm sp src f pt.pos P rd B s) (self : s.stmt = s)
    (arms : (testKind? s).getD s.prod = "match_stmt" →
      ∀ (k : Nat) arm, (armsOf s)[k]? = some arm → ∀ p ∈ armBinders arm, p.2 ∉ RootTypes.machineWords) (fuel : Nat) :
    AllTidy pt.pos (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have no_call : ∀ c : SymCall σ, none = some c → Tidy pt.pos c.after := fun _ no => by cases no
  have hEdge : ∀ (k : Nat) q acts call owns, Tidy pt.pos acts → (∀ c, call = some c → Tidy pt.pos c.after) →
      AllTidy pt.pos (edge k q acts call owns) := fun _ _ _ _ _ h h' => edges_made h h'
  have hWith : ∀ est (k : Nat) q dc after, Tidy pt.pos after → AllTidy pt.pos (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · next made =>
      exact edges_made (Free.tidy (free_rootless (Opening.call_rootless made))) fun _ e => by
        cases e
        exact h
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, Tidy pt.pos after → AllTidy pt.pos (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  have hBranches : ∀ acts c, Tidy pt.pos acts → AllTidy pt.pos (branches acts c) := fun acts c h =>
    edges_append
      (hEdge _ _ _ _ _ (tidy_append h (Free.tidy (free_cons (fun _ no => False.elim no) free_nil))) no_call)
      (hEdge _ _ _ _ _ (tidy_append h (Free.tidy (free_cons (fun _ no => False.elim no) free_nil))) no_call)
  have hSteps : (testKind? s).getD s.prod = "match_stmt" → ∀ after v m, Free after → HoldsTidy pt.pos m →
      ∀ y ∈ armSteps after v m, Tidy pt.pos y.1 := fun kind after v m ha hm y mem =>
    arm_tidy hm ha (arms kind) (RootTypes.arm_steps (x := y) (pattern := armPattern) (A := fun k => nm s!"arm {k}")
      (N := fun k tag => nm s!"arm {k} {tag}") mem).1
  have hArms : (testKind? s).getD s.prod = "match_stmt" → ∀ acts after v m, Tidy pt.pos acts → Free after →
      HoldsTidy pt.pos m → AllTidy pt.pos (armEdges acts after v m) := by
    intro kind acts after v m h ha hm
    simp only [armEdges]
    refine edges_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    exact edges_made (tidy_append h (hSteps kind _ _ _ ha hm _ (RootTypes.mem_index hx))) no_call
  have hReturned : ∀ x ∈ returned, Tidy pt.pos x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact Free.tidy (free_map fun _ _ _ no => False.elim no)
    · exact tidy_nil
  have hEnding : ∀ (k : Nat) acts call, AllTidy pt.pos (ending k acts call) := by
    intro k acts call
    refine edges_exit fun e he => ?_
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact fun no => nomatch no
  have hReturning : ∀ (k : Nat) acts, Tidy pt.pos acts → AllTidy pt.pos (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact edges_flat fun x hx => hEdge _ _ _ _ _ (tidy_append h (hReturned x hx)) no_call
  have hReturningCall : ∀ (k : Nat) dc after, Tidy pt.pos after → AllTidy pt.pos (returningCall k dc after) := by
    intro k dc after h
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _ (tidy_append h (hReturned x hx))
  have hObject : ∀ q e name holder after, Tidy pt.pos after → AllTidy pt.pos (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · next made _ =>
        exact edges_map (fun _ => ⟨rfl, rfl, rfl⟩) (hEdge _ _ _ _ _ (tidy_append
          (Free.tidy (free_append (free_rootless (atom_rootless made))
            (free_cons (fun _ no => False.elim no) free_nil))) h)
          no_call)
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, AllTidy pt.pos (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · next made =>
      exact edges_map (fun _ => ⟨rfl, rfl, rfl⟩)
        (hEdge _ _ _ _ _ (Free.tidy (free_rootless (Opening.start_rootless made))) no_call)
    · exact edges_nil
  have hFailed : ∀ v, Tidy pt.pos (failed v) := by
    intro v
    simp only [failed]
    cases failure with
    | none => exact Free.tidy (free_cons (fun _ no => False.elim no) free_nil)
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact tidy_failure (by decide) (free_cons (fun _ no => False.elim no) free_nil)
        (free_cons (fun _ no => False.elim no) free_nil) (free_cons (fun _ no => False.elim no) free_nil)
  have hSucceeded : s.prod = "let_stmt" → ∀ e, propagated? s = some e → ∀ v, Tidy pt.pos (succeeded v) := by
    intro is e he v
    obtain ⟨_, x, _, _, one, _, b⟩ := T.outcome is e he
    simp only [succeeded]
    refine tidy_flat fun y mem => ?_
    rw [one] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact tidy_success (by decide) (free_cons (fun _ no => False.elim no) free_nil)
      (free_cons (fun _ no => False.elim no) (free_cons (root_free reads hf b.root) free_nil))
  have hSite : ∀ x ck chain key ss, site = some (x, ck, chain, key, ss) → spawnBinding? s = some (x, ck) := by
    intro x ck chain key ss found
    simp only [site] at found
    split at found
    · next e _ =>
      cases found
      exact e
    · cases found
  have hApart : s.prod = "let_stmt" → ∀ es, apart = some es → AllTidy pt.pos es := by
    intro is es h
    simp only [apart] at h
    split at h
    · next pl _ found =>
      cases h
      split
      · next acts q made =>
        split
        · next value bs es hv hbs hes =>
          have each : ∀ y ∈ bs, (∀ r, Roots y.1 r → ¬RootTypes.Machine r) ∧
              ∀ r, Roots y.2 r → ¬RootTypes.Machine r := by
            refine gives_mapM (P := fun y => (∀ r, Roots y.1 r → ¬RootTypes.Machine r) ∧
              ∀ r, Roots y.2 r → ¬RootTypes.Machine r) _ (fun ⟨fld, bd⟩ hx => ?_) bs hbs
            obtain ⟨fb, hfb, kids⟩ := List.mem_filterMap.mp hx
            split at kids
            · next tf y tb hk =>
              cases kids
              obtain ⟨_, _, _, _, b⟩ := T.parts is pl found fb hfb tf y tb hk
              intro l made'
              dsimp only at made'
              split at made'
              · cases made'
                exact ⟨fun _ no => False.elim no, root_free reads hf b.root⟩
              · cases made'
                exact ⟨fun _ no => False.elim no, root_free reads hf b.root⟩
              · cases made'
            · cases kids
          have ended : Free es := by
            split at hes
            · cases hes
              exact free_nil
            · split at hes
              · split at hes
                · cases hes
                  exact free_cons (fun _ no => False.elim no) free_nil
                · cases hes
              · cases hes
          have whole : Free [value] := free_rootless (rootless_one (reading_rootless _ _ _ hv))
          exact hEdge _ _ _ _ _ (Free.tidy (free_append (free_append (free_append (free_rootless (place_rootless made))
            (free_cons (whole value List.mem_cons_self) (free_map fun y hy => (each y hy).1))) ended)
            (free_map fun y hy => (each y hy).2))) no_call
        · exact edges_nil
      · exact edges_nil
    · cases h
  have hListed : s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ acts, listed = some acts →
      Tidy pt.pos acts := by
    intro is tuple acts made
    simp only [listed] at made
    obtain ⟨c, found, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨rs, results, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, made⟩ := RootTypes.guarded made
    cases made
    refine tidy_around (by decide) (Free.tidy (free_flat fun ⟨r, x⟩ mem => ?_))
    obtain ⟨_, _, _, _, b⟩ := T.listed is tuple c rs found results r x mem
    exact free_cons (fun _ no => False.elim no) (free_cons (root_free reads hf b.root) free_nil)
  clear_value onEdge ending returning returningCall returned site apart listed armSteps armEdges succeeded failed
    callEdgeWith callEdge branches objectEdge startEdge edge
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ tidy_nil no_call
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals try
    (repeat' first
      | with_reducible exact edges_nil
      | with_reducible exact tidy_nil
      | with_reducible exact no_call
      | with_reducible exact hEnding _ _ _
      | with_reducible exact hStart _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine edges_append ?_ ?_
      | with_reducible exact Free.tidy (free_rootless (expr_rootless (by assumption)))
      | with_reducible exact Free.tidy (free_rootless (target_rootless (by assumption)))
      | with_reducible exact Free.tidy (free_rootless (RootTypes.update_rootless (by assumption)).1)
      | (intro c e
         cases e
         exact Free.tidy (free_rootless (rootless_one (RootTypes.update_rootless (by assumption)).2)))
      | exact Free.tidy (free_leaves (l := _ :: _))
      | exact Free.tidy (free_map (l := Option.toList _) fun _ _ _ no => False.elim no)
      | with_reducible refine tidy_append ?_ ?_
      | exact Free.tidy (free_cons (fun _ no => False.elim no) free_nil)
      | exact Free.tidy (free_cons (fun _ no => False.elim no) (free_cons (fun _ no => False.elim no)
          (free_cons (fun _ no => False.elim no) (free_cons (fun _ no => False.elim no) free_nil))))
      | split
      | (dsimp only)
     done)
  -- The join of a call that ran beside the statements before it.
  · split
    · next x ck chain key ss =>
      dsimp only
      split
      · next acts info made =>
        have spawned := hSite _ _ _ _ _ rfl
        obtain ⟨is, k, tk, rest, rhs, e, kids, rfl, right, expr, _⟩ := RootTypes.spawn_let spawned self
        obtain ⟨_, _, b⟩ := T.lets is k tk rest rhs e kids right expr
        refine hEdge _ _ _ _ _ tidy_nil fun _ same => ?_
        cases same
        exact declare_tidy reads hf b.root
      · exact edges_nil
    · exact edges_nil
  -- A binding.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next es => exact hApart is es rfl
    · split
      · next tuple =>
        split
        · next dc called =>
          split
          · exact hCall _ _ _ _ (hListed is tuple _ rfl)
          · exact hCall _ _ _ _ tidy_nil
          · exact edges_nil
        · exact edges_nil
      · split
        · next e he =>
          split
          · next dc called =>
            split
            · exact hCall _ _ _ _ tidy_nil
            · exact edges_append (hCall _ _ _ _ (hSucceeded is e he _)) (hReturningCall _ _ _ (hFailed _))
          · split
            · next acts v made =>
              have quiet := Free.tidy (pos := pt.pos) (free_rootless (expr_rootless made))
              exact edges_append (hEdge _ _ _ _ _ (tidy_append quiet (hSucceeded is e he _)) no_call)
                (hReturning _ _ (tidy_append quiet (hFailed _)))
            · exact edges_nil
        · split
          · next k x rest e kids found =>
            obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.mp found
            obtain ⟨_, _, b⟩ := T.lets is _ x _ rhs e kids right expr
            dsimp only
            split
            · exact hCall _ _ _ _ (declare_tidy reads hf b.root)
            · exact hStart _ _
            · exact hObject _ _ _ _ _ (declare_tidy reads hf b.root)
            · split
              · next made =>
                exact hEdge _ _ _ _ _ (tidy_append (Free.tidy (free_rootless (expr_rootless made)))
                  (declare_tidy reads hf b.root)) no_call
              · exact edges_nil
          · exact edges_nil
  -- A propagation or a list of results once its call has returned.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next some_ =>
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp some_
      exact edges_append (hEdge _ _ _ _ _ (hSucceeded is e he _) no_call) (hReturning _ _ (hFailed _))
    · split
      · next tuple =>
        split
        · next dc called =>
          split
          · exact hEdge _ _ _ _ _ (hListed is tuple _ rfl) no_call
          · exact edges_nil
          · exact hEdge _ _ _ _ _ tidy_nil no_call
        · exact hEdge _ _ _ _ _ tidy_nil no_call
      · exact hEdge _ _ _ _ _ tidy_nil no_call
  -- A delivery.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next q x e init expr =>
      obtain ⟨_, _, b⟩ := T.gives is q x e init expr
      dsimp only
      split
      · exact hCall _ _ _ _ (declare_tidy reads hf b.root)
      · exact hObject _ _ _ _ _ (declare_tidy reads hf b.root)
      · split
        · next made =>
          exact hEdge _ _ _ _ _ (tidy_append (Free.tidy (free_rootless (expr_rootless made)))
            (declare_tidy reads hf b.root)) no_call
        · exact edges_nil
    · exact edges_nil
  -- A return's values.
  · split
    · split
      · split
        · exact edges_nil
        · split
          · exact hEdge _ _ _ _ _ tidy_nil no_call
          · exact hReturningCall _ _ _ tidy_nil
      · split
        · split
          · exact hCall _ _ _ _ tidy_nil
          · exact hReturningCall _ _ _ tidy_nil
        · exact hObject _ _ _ _ _ tidy_nil
        · split
          · next made => exact hReturning _ _ (Free.tidy (free_rootless (expr_rootless made)))
          · exact edges_nil
    · split
      · next made =>
        dsimp only
        exact hReturning _ _ (tidy_append
          (Free.tidy (free_rootless (RootTypes.parts_rootless (N := fun i => nm s!"value {i}") made)))
          (Free.tidy (free_map fun _ _ _ no => False.elim no)))
      · exact edges_nil
  -- A transfer that waited for a join.
  · split
    · split
      · split
        · exact hReturningCall _ _ _ (Free.tidy (free_held f pt.pos))
        · exact edges_nil
      · exact edges_nil
    · exact edges_nil
  -- A match, on what it evaluates and on the result of its call.
  · split
    · next c found =>
      split
      · next dc called =>
        split
        · exact hCall _ _ _ _ tidy_nil
        · refine edges_flat fun ⟨⟨steps, est⟩, k⟩ hx => hWith _ _ _ _ _ ?_
          exact hSteps dispatched _ _ _ free_nil (value_tidy _) _ (RootTypes.mem_index hx)
      · split
        · next acts v made =>
          have quiet := free_rootless (expr_rootless made)
          exact hArms dispatched _ _ _ _ (Free.tidy fun a mem => quiet a (List.mem_of_mem_take mem))
            (fun a mem => quiet a (List.mem_of_mem_drop (List.mem_filter.mp mem).1)) (matched_tidy _ _ _ _ _)
        · exact edges_nil
    · exact edges_nil
  · exact hArms dispatched _ _ _ _ tidy_nil free_nil (value_tidy _)
  -- A counted loop's start.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next fb x found one =>
      split
      · next lo hi two =>
        split
        · next las l uas u h1 h2 =>
          obtain ⟨_, _, _, _, _, b1, b2, b3⟩ := T.counted is fb lo hi x found two one
          exact hEdge _ _ _ _ _ (Free.tidy (free_append (free_append (free_rootless (atom_rootless h1))
            (free_rootless (atom_rootless h2))) (free_cons (root_free reads hf b1.root)
            (free_cons (root_free reads hf b2.root) (free_cons (root_free reads hf b3.root) free_nil))))) no_call
        · exact edges_nil
      · exact edges_nil
    · exact edges_nil
  -- An atomic statement's start.
  · have is := RootTypes.kind_plain dispatched (by decide) (by decide)
    split
    · next b bs handles binds gs entry _ read made guard_ _ =>
      have guarded : Free gs := by
        simp only [guard] at guard_
        split at guard_
        · obtain ⟨⟨_, _⟩, made, e⟩ := Option.map_eq_some_iff.mp guard_
          cases e
          exact free_append (free_rootless (expr_rootless made)) (free_cons (fun _ no => False.elim no) free_nil)
        · cases guard_
          exact free_nil
      have stated : Free binds := by
        intro act mem r is' m
        obtain ⟨y, hy, named⟩ := binds_made _ made ⟨act, mem, is'⟩
        obtain ⟨member, at_⟩ := RootTypes.bound_target (RootTypes.mem_index (x := y.1) (k := y.2) hy)
        rcases named with e | e
        · exact RootTypes.machine_no_referent m e
        · obtain ⟨_, _, _, _, _, _, b, _⟩ := T.atomic is _ _ member
          exact RootTypes.machine_no_binding reads hf m (by rw [e, at_]; exact b.root)
      exact hEdge _ _ _ _ _ (Free.tidy (free_append (free_append (free_rootless (RootTypes.reads_rootless _ read))
        stated) guarded)) no_call
    · exact edges_nil

/-! ## The other rows -/

omit reads hf in
/-- The first row of a part move gives roots only to the values it holds. -/
theorem part_free (index : Option Nat) {rd : ActReads σ} {fuel : Nat} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos (m.saved index) nm = some acts) (n : RootTypes.Numbered m.held) :
    Free acts := by
  obtain ⟨holds, held, rfl⟩ := FormsProof.partMoveActs_some h
  refine free_append (fun a mem => ?_) (free_map fun _ _ _ no => False.elim no)
  obtain ⟨x, there, mem⟩ := List.mem_flatten.mp mem
  refine gives_mapM (P := Free) _ (fun ⟨z, a⟩ hz => ?_) holds held x there a mem
  have slot : RootTypes.Slot (binderName z pos) := by
    cases index with
    | none => exact RootTypes.saved_slot n (x := (z, a)) hz none pos
    | some i =>
      obtain ⟨⟨x, t⟩, mem, eq⟩ := List.mem_map.mp hz
      have same : listedKey i x = z := congrArg Prod.fst eq
      rw [← same]
      exact RootTypes.saved_slot n mem (some i) pos
  unfold FormsProof.heldActs
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (fun x found => atom_rootless (x := x.2) found) fun ⟨_, _⟩ ha =>
    gives_some (free_append (free_rootless ha) (free_cons (fun r is m => ?_) free_nil))
  have is : r = binderName z pos := is
  exact RootTypes.machine_no_slot m (is ▸ slot)

omit reads hf in
/-- So do the edges of a result list's expressions. -/
theorem listEdges_tidy {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    (numbered : ∀ e m, es[i]? = some e → partMove? rd.names (.node "return_stmt" [e]) = some m →
      RootTypes.Numbered m.held) :
    AllTidy pt.pos (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Tidy pt.pos leaves → AllTidy pt.pos (value rd e leaves) := by
    intro rd e leaves tidy
    have made : ∀ acts owns, Tidy pt.pos acts → AllTidy pt.pos
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun acts owns h => edges_made (tidy_append h tidy) fun _ e => by cases e
    simp only [value]
    split
    · split
      · next called =>
        refine edges_made (Free.tidy (free_rootless (Opening.call_rootless called))) fun _ eq => ?_
        cases eq
        exact tidy
      · exact edges_nil
    · split
      · next atom _ =>
        exact edges_map (fun _ => ⟨rfl, rfl, rfl⟩) (made _ _ (Free.tidy (free_append
          (free_rootless (atom_rootless atom)) (free_cons (fun _ no => False.elim no) free_nil))))
      · exact edges_nil
    · exact edges_nil
    · split
      · next found => exact made _ _ (Free.tidy (free_rootless (expr_rootless found)))
      · exact edges_nil
  split
  · exact edges_nil
  · next e at_ =>
    dsimp only [listedItem]
    split
    · exact hValue _ _ _ tidy_nil
    · next m moves =>
      split
      · exact hValue _ _ _ tidy_nil
      · split
        · next made =>
          exact edges_made (Free.tidy (part_free (some i) (m := m) made (numbered e m at_ moves))) fun _ e => by cases e
        · exact edges_nil

/-- Each edge of the symbolic code lets the machine's own roots leave. -/
theorem symEdges_tidy (laws : StateLaws σ) {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (map : RootTypes.MapRead prm sp src f rootTy pageTy) (here : pt.pos ∈ fnPositions f) :
    AllTidy pt.pos (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact edges_nil
  next s0 stands =>
  dsimp only
  split
  · next es i second stage =>
    refine listEdges_tidy fun e m he moves => ?_
    refine RootTypes.held_numbered (prm := prm) reads hf (pos := pt.pos) (phase := pt.phase) (m := m) ?_
    unfold heldMoves
    rw [stands]
    dsimp only
    rw [stage]
    dsimp only
    simp only [he, Option.bind_some, listedItem, moves]
    exact List.mem_singleton_self _
  next staged =>
  have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun ⟨es, i, second⟩ h => staged es i second h
  have bare := RootTypes.stmt_bare_at reads hf stands
  split
  · have walks : RootTypes.WalkReads prm sp src f pt.pos RootTypes.noMove (RootTypes.scopeReads prm sp src f pt.pos) :=
      RootTypes.scope_walks
    have base : RootTypes.RowReads prm sp src f pt.pos RootTypes.noMove True
        (RootTypes.scopeReads prm sp src f pt.pos) := ⟨walks.exprs, walks.atoms, fun _ => walks⟩
    exact stmtEdges_tidy reads hf (rd := RootTypes.scopeReads prm sp src f pt.pos)
      (RootTypes.types_plain reads laws hf map here stands base rfl) (RootTypes.stmt_same bare)
      (fun kind => arms_free reads hf stands ((KnownReferents.row_plain reads hf stands).other
        (by rw [kind]; decide)) kind) _
  next m moves =>
  have mem : m ∈ heldMoves prm src f pt.pos pt.phase := by
    rw [RootTypes.unstaged_held stands stage, moves]
    exact List.mem_cons_self
  have moves := statementMove_some moves
  have all := RootTypes.held_reads (RootTypes.body_derived reads hf) stands mem
  have row := KnownReferents.row_second reads hf stands moves mem
  have second : ∀ pt' : SourcePt, pt'.pos = pt.pos → ∀ fuel, AllTidy pt.pos
      (stmtEdges prm sp src f pt' m.stmt
        (RootTypes.heldReads m pt.pos (RootTypes.scopeReads prm sp src f pt.pos)) fuel) := by
    intro pt' same fuel
    have T : RootTypes.RowTypes prm sp src f pt.pos False
        (RootTypes.heldReads m pt.pos (RootTypes.scopeReads prm sp src f pt.pos))
        (RootTypes.nameTy sp f pt.pos m rootTy) m.stmt :=
      RootTypes.types_second reads laws hf map here stands
        ⟨fun _ => rfl, fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, fun h => h.elim⟩ moves
    rw [← same] at T ⊢
    exact stmtEdges_tidy reads hf T (RootTypes.stmt_same (by rw [partMove_prod moves]; exact bare))
      (fun kind => arms_free reads hf stands (row.other (by rw [kind]; decide)) kind) _
  split
  · split
    · next acts _ made =>
      intro e he _
      obtain rfl := List.mem_singleton.mp he
      exact ⟨Free.tidy (part_free none (m := m) made (RootTypes.held_numbered reads hf mem)), fun _ no => by cases no⟩
    · exact edges_nil
  split
  · intro e he none_
    obtain ⟨e0, there, rfl⟩ := List.mem_map.mp he
    have at_ : e0.exit = none := by
      split at none_ <;> exact none_
    obtain ⟨own, after⟩ := second { pt with phase := 0 } rfl _ e0 there at_
    cases called : e0.call with
    | none =>
      dsimp only
      exact ⟨tidy_append own (Free.tidy free_leaves), fun c same => by
        first
        | exact after c same
        | cases same⟩
    | some c =>
      dsimp only
      refine ⟨own, fun c' same => ?_⟩
      cases same
      exact tidy_append (after c called) (Free.tidy free_leaves)
  · exact second pt rfl _

/-! ## The states -/

omit reads hf in
/-- A root the acts do not make stays away. -/
theorem none_after (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} (w : StateProof.Extend.WF st)
    (formed : st.actsFormed acts = true) (away : st.rootTyOf r = none) (makes : ¬Makes acts r) :
    (st.applyAll acts).rootTyOf r = none := by
  cases has : (st.applyAll acts).rootTyOf r with
  | none => rfl
  | some ty =>
    refine False.elim (Typed.applyAll laws (want := fun r' _ => r' ≠ r) w formed
      (AtomicPoints.wanted_of (fun act mem _ r' _ g same => by
        subst same
        exact makes ⟨act, mem, gives_roots g⟩) st)
      (fun r' ty h same => ?_) r ty has rfl)
    rw [same, away] at h
    cases h

omit reads hf in
theorem gone_after (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} (w : StateProof.Extend.WF st)
    (formed : st.actsFormed acts = true) (away : st.rootTyOf r = none)
    (left : Makes acts r → ∃ xs ys, acts = xs ++ Act.leave r :: ys ∧ ¬Makes ys r) :
    (st.applyAll acts).rootTyOf r = none := by
  by_cases made : Makes acts r
  · obtain ⟨xs, ys, rfl, last⟩ := left made
    obtain ⟨f1, f2⟩ := RootTypes.formed_append formed
    have f2 : ((Act.leave r).formedIn (st.applyAll xs) && ((st.applyAll xs).leave r).actsFormed ys) = true := f2
    rw [RootTypes.applyAll_append]
    exact none_after laws (st := (st.applyAll xs).leave r)
      (StateProof.Extend.leave_wf (applyAll_wf laws w f1) r).2 (Bool.and_eq_true_iff.mp f2).2
      (by rw [RootTypes.rootTyOf_leave, ite_eq_left rfl]) last
  · exact none_after laws w formed away made

omit reads hf in
/-- The part of the acts before the roots that leave at their end. -/
theorem core_left {core : List (Act σ)} {rest : List String}
    (h : ∃ xs ys, core ++ leaving rest = xs ++ Act.leave r :: ys ∧ ¬Makes ys r) (out : r ∉ rest) :
    ∃ xs ys, core = xs ++ Act.leave r :: ys ∧ ¬Makes ys r := by
  obtain ⟨xs, ys, eq, last⟩ := h
  have apart : Act.leave (σ := σ) r ∉ leaving rest := fun mem => by
    obtain ⟨_, there, same⟩ := List.mem_map.mp mem
    cases same
    exact out there
  rcases List.append_eq_append_iff.mp eq with ⟨as, _, right⟩ | ⟨as, left, right⟩
  · refine (apart ?_).elim
    rw [right]
    exact List.mem_append_right _ List.mem_cons_self
  · cases as with
    | nil =>
      have right : Act.leave r :: ys = leaving rest := right
      refine (apart ?_).elim
      rw [← right]
      exact List.mem_cons_self
    | cons a as =>
      have right : Act.leave r :: ys = a :: (as ++ leaving rest) := right
      injection right with same tail
      subst same
      refine ⟨xs, as, left, fun made => last ?_⟩
      rw [tail]
      exact makes_left made

omit reads hf in
theorem wanted_and {W V : String → σ.Ty → Prop} : ∀ {acts : List (Act σ)} {st : State σ}, AllWanted W st acts →
    AllWanted V st acts → AllWanted (fun r ty => W r ty ∧ V r ty) st acts
  | [], _, _, _ => trivial
  | _ :: _, _, h, h' => ⟨fun r ty g => ⟨h.1 r ty g, h'.1 r ty g⟩, wanted_and h.2 h'.2⟩

/-- The names of the machine's own roots at a statement. -/
def temps (pos : SPos) : List String := RootTypes.machineWords.map (binderName · pos)

omit reads hf in
theorem temps_machine (h : r ∈ temps pos) : RootTypes.Machine r := by
  obtain ⟨w, word, same⟩ := List.mem_map.mp h
  exact ⟨w, word, pos, same.symm⟩

omit reads hf in
theorem tidy_wanted {acts : List (Act σ)} (h : Tidy pos acts) (st : State σ) :
    AllWanted (fun r _ => RootTypes.Machine r → r ∈ temps pos) st acts :=
  AtomicPoints.wanted_of (fun act mem _ r _ g m => by
    obtain ⟨⟨w, word, same⟩, _⟩ := h r m ⟨act, mem, gives_roots g⟩
    exact List.mem_map.mpr ⟨w, word, same⟩) st

omit reads hf in
/-- Such acts let the statement's own roots leave beside the ones they let leave
before. -/
theorem does_tidy (laws : StateLaws σ) {passes : Prop} {W : String → σ.Ty → Prop} {gone : List String}
    {Q : State σ → Prop} {st : State σ} {acts : List (Act σ)} (old : RootTypes.Does passes W gone Q st acts)
    (w : StateProof.Extend.WF st) (away : ∀ r, RootTypes.Machine r → st.rootTyOf r = none) (tidy : Tidy pos acts) :
    RootTypes.Does passes (fun r ty => W r ty ∧ (RootTypes.Machine r → r ∈ temps pos)) (gone ++ temps pos)
      (fun _ => True) st acts := by
  obtain ⟨core, rest, rfl, plain, run⟩ := old
  refine ⟨core, rest, rfl, plain, fun formed => ?_⟩
  obtain ⟨all, off, _⟩ := run formed
  refine ⟨wanted_and all (AllWanted.append.mp (tidy_wanted tidy st)).1, fun r mem => ?_, trivial⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact off r mem
  · by_cases out : r ∈ rest
    · exact .inl out
    · have m := temps_machine mem
      exact .inr (gone_after laws w formed (away r m) fun made => core_left (tidy r m (makes_left made)).2 out)

variable {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {c : SrcCode σ}
  {derives : State σ → Obligation → Bool}

/-- The walk over a function's code brings no root of the machine's own to a point,
and no slot of a held value to a first row. -/
theorem temps_walk (laws : StateLaws σ) {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (map : RootTypes.MapRead prm sp src f rootTy pageTy) (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (O : WalkOk prm sp src f settled sig c derives (Want prm sp src f) (Want prm sp src f) (fun _ => Clean prm sp src f)
      (RootTypes.Reached prm sp src f) (fun e => goneOn prm src f e e.src.pos e.src.phase))
    (known : ∀ e ∈ liveEdges prm sp src f, ∀ st, stateAt c derives (SPt.of e.src) = some st →
      At (Want prm sp src f) (RootTypes.Reached prm sp src f) e.src.pos e.src.phase st) :
    WalkOk prm sp src f settled sig c derives
      (fun pos phase r ty => Want prm sp src f pos phase r ty ∧ ¬RootTypes.Machine r ∧ (RootTypes.Slot r → phase ≠ 0))
      (fun pos phase r ty => Want prm sp src f pos phase r ty ∧ (RootTypes.Machine r → r ∈ temps pos))
      (fun _ r ty => Clean prm sp src f r ty ∧ ¬RootTypes.Machine r) (fun _ _ _ => True)
      (fun e => goneOn prm src f e e.src.pos e.src.phase ++ temps e.src.pos) := by
  refine { cleanEntry := fun r ty h => ⟨h.1.want _ _, h.2, fun s => absurd s h.1.slot⟩
           cleanHead := fun _ _ _ _ r ty h => ⟨h.1.want _ _, h.2, fun s => absurd s h.1.slot⟩
           wantWay := fun _ _ _ _ h => ⟨h.1, fun m => absurd m h.2.1⟩
           stable := fun _ _ => RootTypes.stable_true
           entry := fun r ty h => ⟨RootTypes.want_entry reads laws hf entry formed h, fun m => ?_⟩
           resFirst := fun _ => trivial
           resHeader := fun _ _ _ _ => trivial
           resJoin := fun _ _ _ _ _ _ _ => trivial
           edge := fun e he st hst at_ => ?_
           left := fun e he r ty way off => ?_
           binder := fun e he q o b own headed opened counted => ?_ }
  · obtain ⟨p, hp, h⟩ := RootTypes.rootTyOf_entry laws formed h
    have param : p.1 ∈ f.params := by
      obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
      rw [entry] at entry'
      cases entry'
      rw [← names]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rcases h with ⟨rfl, _⟩ | ⟨_, same, _⟩
    · obtain ⟨x, _, q, e⟩ := m
      exact RootTypes.param_binder reads hf param x q e
    · exact RootTypes.machine_no_referent m same
  · have away : ∀ r, RootTypes.Machine r → st.rootTyOf r = none := fun r m => by
      cases has : st.rootTyOf r with
      | none => rfl
      | some ty => exact absurd m (at_.typed r ty has).2.1
    have old := O.edge e he st hst (known e he st hst)
    obtain ⟨own, after⟩ := symEdges_tidy reads hf laws map (RootTypes.at_position (live_edge he).1) e
      (live_at _ _ _ _ he).1 (live_edge he).2
    refine ⟨fun called => does_tidy laws (old.acts called) at_.wf away own,
      fun c called hf' => wanted_and (old.before c called hf') (tidy_wanted own st), fun c called hf' hi => ?_⟩
    refine does_tidy laws (old.after c called hf' hi) (RootTypes.call_typed laws at_.wf (known e he st hst).typed hf'
      (old.before c called hf') hi).1 (fun r m => ?_) (after c called)
    rw [RootTypes.rootTyOf_call laws (applyAll_wf laws at_.wf hf') hi]
    exact gone_after laws at_.wf hf' (away r m) fun made => (own r m made).2
  · have out : r ∉ goneOn prm src f e e.src.pos e.src.phase := fun h => off (List.mem_append_left _ h)
    have free : ¬RootTypes.Machine r := fun m => off (List.mem_append_right _ (way.2 m))
    obtain ⟨want, clean⟩ := O.left e he r ty way.1 out
    refine ⟨⟨want, free, fun s zero => ?_⟩, fun q headed => ⟨clean q headed, free⟩⟩
    have at_ := (live_at _ _ _ _ he).1
    cases idx : saveIndex prm src f e.src.pos e.src.phase with
    | some i => exact (RootTypes.stage_carried idx at_ way.1).2.1 zero
    | none =>
      by_cases active : RootTypes.Earlier prm sp src f e.src.pos e.src.phase r ty
      · have fin := (RootTypes.late_carried idx at_ (live_edge he).2 way.1 active).2.1
        unfold RootTypes.Finishing at fin
        omega
      rcases RootTypes.want_left way.1 active (RootTypes.off_gone idx out (by omega)) with clean | ⟨stays, some_⟩
      · exact clean.slot s
      · obtain ⟨_, _, _, _, later⟩ := RootTypes.slots_carried at_ (RootTypes.not_joined at_ (live_edge he).2) stays some_
        exact later zero
  · obtain ⟨called, passes, has⟩ := O.binder e he q o b own headed opened counted
    exact ⟨called, passes, fun st hst _ hf => has st hst (known e he st hst) hf⟩

end Source

/-! ## The program's code -/

/-- A root of a state at the first row of a statement of an accepted program is a
binding the point keeps, or what a binding refers to. -/
theorem first_named (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) {pt : SourcePt}
    (fn : pt.fn = f.name) (caller : pt.caller = none) (first : pt.phase = 0) {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st) {r ver : String}
    (has : st.rootVer r = some ver) :
    (r ∈ bindingRoots f ∧ Kept f pt.pos 0 r) ∨ ∃ b, r = referentName b := by
  have kept := root_kept R src accepts reads laws hf fn caller state has
  obtain ⟨settled, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have O := walk_ok (c := R.symbolic src) (derives := R.derives src) reads laws hf map entry (entry_formed P entry)
    counts
  have known : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, ∀ st,
      stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st →
      At (Want (R.params src) (R.stateParams src) (R.source src) f)
        (RootTypes.Reached (R.params src) (R.stateParams src) (R.source src) f) e.src.pos e.src.phase st := by
    intro e he st hst
    obtain ⟨_, efn, ecaller⟩ := live_at _ _ _ _ he
    rw [SPt.of_plain ecaller] at hst
    exact (base_all laws P entry O _ st hst efn).1 (.inl tagClass_empty) st hst
  have W := temps_walk reads hf laws map entry (entry_formed P entry) O known
  rw [SPt.of_plain caller] at state
  have at_ := (base_all laws P entry W _ st state fn).1 (.inl tagClass_empty) st state
  obtain ⟨ty, ht⟩ := Writes.version_typed at_.wf has
  obtain ⟨want, machine, slot⟩ := at_.typed r ty (RootTypes.rootTyOf_some has ht)
  rcases want.kind fun s => slot s first with binding | referent | own
  · exact .inl ⟨binding, first ▸ kept binding⟩
  · exact .inr (referent.imp fun _ h => h.2)
  · exact absurd own machine

#print axioms first_named

end Kernel.DescribeProof.ScopeRoots
