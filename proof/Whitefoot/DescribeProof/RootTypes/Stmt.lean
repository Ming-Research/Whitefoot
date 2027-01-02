module

public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.DescribeProof.RootTypes.Arrive

/-!
# The types a statement's edges give its roots (#2031)

`RowAt` is what a statement's row has at a point: the types the reading of the
source gives what it binds (`RowTypes`), a state whose roots have the types
wanted of them, and at phase 1 the result of the call the statement made.
`stmtEdges_good` says that each edge of the row then gives each root it makes
the type of the binding, the reference or the machine's own root it is.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (Rootless rootless_append rootless_nil rootless_cons rootless_one rootless_flat
  Plain plain_append plain_nil plain_cons place_rootless atom_rootless target_rootless expr_rootless testKind_cases)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {P : Prop} {rd : ActReads σ}
  {B : String → Option σ.Ty} {W : String → σ.Ty → Prop} {s : Tree} {st : State σ} {pt : SourcePt}

/-- The name phase 0 of a statement gives the result of its call. -/
def takenName (pos : SPos) : String := (fun tag : String => s!"{pos}.0 {tag}") "result"

/-- What a statement of the function `caller` that makes a call and goes on with
its result has when the call returns. -/
structure Returned (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (s : Tree) (pos : SPos)
    (st : State σ) : Prop where
  outcome : (testKind? s).getD s.prod = "let_stmt" → ∀ e, propagated? s = some e →
    ∃ dc, declaredCall? prm sp src caller e = some dc ∧ dc.endsRow = true ∧ valueTy st (takenName pos) = some dc.decl.resultTy
  scrutinee : (testKind? s).getD s.prod = "match_stmt" → ∃ c dc, (matched s).kids.find? (·.prod == "expr") = some c ∧
    declaredCall? prm sp src caller c = some dc ∧ valueTy st (takenName pos) = some dc.decl.resultTy
  listed : (testKind? s).getD s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ dc,
    ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src caller (.node "expr" [c])) = some dc →
    ∀ t, dc.way = .target t → valueTy st (takenName pos) = some dc.decl.resultTy
  named : (testKind? s).getD s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true →
    ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src caller (.node "expr" [c])).isSome = true

/-- What the row of a statement's tree `s` works from, at a state with the
types `W` allows: `B` gives the types of the names it reads where it evaluates
an expression (`P`). -/
structure RowAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (P : Prop) (rd : ActReads σ) (B : String → Option σ.Ty)
    (W : String → σ.Ty → Prop) (s : Tree) (st : State σ) : Prop where
  types : RowTypes prm sp src f pt.pos P rd B s
  now : pt.phase = 0 → P
  rooted : P → ∀ t, WF t → Typed W t → Rooted rd B t
  wf : WF st
  typed : Typed W st
  self : s.stmt = s
  returned : pt.phase = 1 → Returned prm sp src f.name s pt.pos st

theorem Evals.decl {e : Tree} {ty : σ.Ty} (ev : Evals prm sp src f.name P rd B e ty) {dc : DeclaredCall σ}
    (h : declaredCall? prm sp src f.name e = some dc) : dc.decl.resultTy = ty := by
  obtain ⟨ck, hk, called⟩ := declared_decl h
  exact ev.called ck _ hk called

theorem Evals.value (laws : StateLaws σ) {e : Tree} {ty : σ.Ty} (ev : Evals prm sp src f.name P rd B e ty) (now : P)
    {fuel : Nat} {name v : String} {acts : List (Act σ)}
    (h : exprActs prm sp src rd σ.truth fuel name e = some (acts, v)) (w : WF st) (rooted : Rooted rd B st)
    (hf : st.actsFormed acts = true) : valueTy (st.applyAll acts) v = some ty := by
  obtain ⟨u, hu, hr⟩ := expr_value laws h w hf rooted (ev.typed now)
  cases hr.symm.trans ev.reads
  exact hu

theorem kind_plain {d : String} (h : (testKind? s).getD s.prod = d) (one : d ≠ "if_stmt") (two : d ≠ "match_stmt") :
    s.prod = d := by
  cases kind : testKind? s with
  | none => rwa [kind, Option.getD_none] at h
  | some t =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e
    · exact absurd (h.symm.trans e) one
    · exact absurd (h.symm.trans e) two

/-- A statement a join binds is one that binds a name by a call. -/
theorem spawn_let {x : String} {ck : List Tree} (h : spawnBinding? s = some (x, ck)) (self : s.stmt = s) :
    s.prod = "let_stmt" ∧ ∃ k t rest rhs e, s.kids = k :: .leaf t :: rest ∧ t.text = x ∧
      s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs ∧ rhs.kids.find? (·.prod == "expr") = some e ∧
      e.kids = [.node "call" ck] := by
  unfold spawnBinding? at h
  dsimp only at h
  rw [self] at h
  split at h
  · cases h
  · next is =>
    have is : s.prod = "let_stmt" := by
      cases e : s.prod != "let_stmt" with
      | true => exact absurd e is
      | false => simpa using e
    split at h
    · next a t b e c hk =>
      split at h
      · next both =>
        rw [Bool.and_eq_true] at both
        obtain ⟨ck', spawned, made⟩ := Option.map_eq_some_iff.1 h
        cases made
        have node : ∀ (q : Tok), ((Tree.leaf q).prod == "ordinary_let_rhs") = false := fun _ => by
          show (("" : String) == "ordinary_let_rhs") = false
          decide
        refine ⟨is, .leaf a, t, _, .node "ordinary_let_rhs" [e, .leaf c], e, hk, rfl, ?_, ?_, ?_⟩
        · rw [hk, List.find?_cons_of_neg (by rw [node]; decide), List.find?_cons_of_neg (by rw [node]; decide),
            List.find?_cons_of_neg (by rw [node]; decide)]
          rfl
        · exact List.find?_cons_of_pos both.1
        · unfold spawnCall? at spawned
          split at spawned
          · next kids =>
            split at spawned
            · cases spawned
              exact kids
            · cases spawned
          · cases spawned
      · cases h
    · cases h

section Arms
variable (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
include reads hf

theorem Bound.clean {r : String} {ty : σ.Ty} (b : Bound prm sp src f r ty) : Clean prm sp src f r ty :=
  want_binding reads hf b.root b.typed

theorem machine_clean {w : String} (hw : w ∈ machineWords) (q : SPos) (ty : σ.Ty) :
    Clean prm sp src f (binderName w q) ty := want_machine reads hf ⟨w, hw, q, rfl⟩ ty

theorem Bound.apart {r w : String} {ty : σ.Ty} (b : Bound prm sp src f r ty) (hw : w ∈ machineWords) (q : SPos) :
    r ≠ binderName w q := fun e => machine_no_binding reads hf ⟨w, hw, q, rfl⟩ (e ▸ b.root)

include laws

/-- The arms of a match on a call's result. -/
theorem result_arm (types : RowTypes prm sp src f pt.pos P rd B s)
    (kind : (testKind? s).getD s.prod = "match_stmt") {c : Tree}
    (found : (matched s).kids.find? (·.prod == "expr") = some c) {dc : DeclaredCall σ}
    (called : declaredCall? prm sp src f.name c = some dc) {v : String} {t : State σ} (w : WF t)
    (val : valueTy t v = some dc.decl.resultTy) {steps : List (Act σ)}
    (made : ArmStep s pt.pos v (some (.value (binderName "%scrutinee" pt.pos) v)) [] steps) {p : Prop} :
    Good p (Clean prm sp src f) t steps := by
  refine held_steps (acts := []) laws w rootless_nil rootless_nil (machine_clean reads hf (by decide) _) made
    fun _ k a hk b hb tk rest kids => ?_
  obtain ⟨ty, u, ev, path, root⟩ := types.arms kind c found k a hk b hb
  obtain ⟨ck, hk', _⟩ := declared_decl called
  have none_ : scrutineeThrough? c = none := by
    unfold scrutineeThrough?
    rw [hk']
    split
    · next e => simp at e
    · next e => simp at e
    · rfl
  have same : dispatchedExpr c = c := by
    unfold dispatchedExpr
    rw [none_]
  rw [same] at ev
  rw [none_] at root
  have root : Bound prm sp src f (binderName b.2 (pt.pos ++ [k])) u := root
  rw [kids] at path
  exact ⟨ty, u, val.trans (congrArg some (ev.decl called)), path, root.clean reads hf⟩

/-- The arms of a match on what its row evaluates. -/
theorem evaluated_arm (X : RowAt prm sp src f pt P rd B W s st) (now : P)
    (kind : (testKind? s).getD s.prod = "match_stmt") {c : Tree}
    (found : (matched s).kids.find? (·.prod == "expr") = some c) {fuel : Nat} {name v : String} {acts after : List (Act σ)}
    (h : exprActs prm sp src rd σ.truth fuel name (dispatchedExpr c) = some (acts, v))
    (last : after = (acts.drop (acts.length - 1)).filter writesRoot) {steps : List (Act σ)}
    (made : ArmStep s pt.pos v (matchedOf rd sp.refOf fuel (binderName "%scrutinee" pt.pos) v c) after steps) {p : Prop} :
    Good p (Clean prm sp src f) st (acts.take (acts.length - after.length) ++ steps) := by
  have quiet := expr_rootless h
  have rooted := X.rooted now st X.wf X.typed
  have split_ : ∃ pre, acts.take (acts.length - after.length) = pre ∧ acts = pre ++ after := by
    rcases cut_last acts after last with ⟨e, t⟩ | ⟨pre, a, e, _, e', t⟩
    · exact ⟨acts, t, by rw [e, List.append_nil]⟩
    · exact ⟨pre, t, by rw [e, e']⟩
  obtain ⟨pre, cut, whole⟩ := split_
  rw [cut]
  have quietPre : Rootless pre := fun a mem => quiet a (by rw [whole]; exact List.mem_append_left _ mem)
  have quietAfter : Rootless after := fun a mem => quiet a (by rw [whole]; exact List.mem_append_right _ mem)
  cases from_ : matchedOf rd sp.refOf fuel (binderName "%scrutinee" pt.pos) v c with
  | none =>
    rw [from_] at made
    obtain ⟨a, k, pats, n, _, rfl | ⟨m', _, _, _, e, _⟩⟩ := made
    · exact good_rootless (rootless_append quietPre (rootless_cons rfl quietAfter))
    · cases e
  | some m =>
    rw [from_] at made
    rcases matched_from from_ with ⟨rfl, no, noPlace⟩ | ⟨pl, as, q, kids, hp, hold, drop, read, refer⟩
    · have none_ : after = [] := by
        rcases cut_last acts after last with ⟨e, _⟩ | ⟨pre', a, e, is, _⟩
        · exact e
        · obtain ⟨pre'', a', e', still⟩ := expr_ends h no
          rw [(List.cons.inj (List.append_inj' (e.symm.trans e') rfl).2).1] at is
          rw [still] at is
          cases is
      rw [none_, List.append_nil] at whole
      rw [← whole]
      refine held_steps laws X.wf quiet quietAfter (machine_clean reads hf (by decide) _) made
        fun formed k a hk b hb tk rest kids => ?_
      obtain ⟨ty, u, ev, path, root⟩ := X.types.arms kind c found k a hk b hb
      have none' : (scrutineeThrough? c).isSome = false := by
        cases e : scrutineeThrough? c with
        | none => rfl
        | some pl =>
          have is := X.types.dispatch kind c found pl e
          refine absurd is (noPlace pl ?_)
          unfold dispatchedExpr
          rw [e]
          rfl
      rw [none'] at root
      have root : Bound prm sp src f (binderName b.2 (pt.pos ++ [k])) u := root
      rw [kids] at path
      exact ⟨ty, u, ev.value laws now h X.wf rooted formed, path, root.clean reads hf⟩
    · have is : (∃ w, (dispatchedExpr c).kids = [.node "atom" [.leaf w, pl]]) ∨
          (dispatchedExpr c).kids = [.node "atom" [pl]] ∧ pl.prod = "place" := kids
      have unsaved : ∀ w, (dispatchedExpr c).kids = [.node "atom" [.leaf w, pl]] → savedOffset? w pl = none :=
        fun w kids => unsaved_dispatched (X.types.unsaved kind c found) w pl kids
      have is := is.imp_left fun ⟨w, kids⟩ => (⟨w, unsaved w kids, kids⟩ :
        ∃ w, savedOffset? w pl = none ∧ (dispatchedExpr c).kids = [.node "atom" [.leaf w, pl]])
      obtain ⟨rfl, how⟩ := scrutinee_acts h is
      -- Where the scrutinee is a measure no arm binds anything.
      have placed : ∀ (k : Nat) (a : Tree), (armsOf s)[k]? = some a → ∀ tk rest, a.kids = .leaf tk :: rest →
          ∀ b ∈ armBinders a, ∃ ty u, rd.exprTy (dispatchedExpr c) = some ty ∧ PlaceTyped rd B pl (some ty) ∧
            pathTy σ ty [.payload tk.text b.1] = some u ∧
            if (scrutineeThrough? c).isSome then
              ∃ r, sp.refOf u = some r ∧ Bound prm sp src f (binderName b.2 (pt.pos ++ [k])) r
            else Bound prm sp src f (binderName b.2 (pt.pos ++ [k])) u := by
        intro k a hk tk rest kids' b hb
        obtain ⟨ty, u, ev, path, root⟩ := X.types.arms kind c found k a hk b hb
        rw [kids'] at path
        have path : pathTy σ ty [.payload tk.text b.1] = some u := path
        refine ⟨ty, u, ev.reads, ?_, path, root⟩
        rw [← ev.reads]
        refine scrutinee_place (ev.typed now) ?_
        rcases is with moved | ⟨one, _⟩
        · exact .inl moved
        · refine .inr ⟨one, ?_⟩
          cases measured : rd.measure pl with
          | none => rfl
          | some x =>
            exfalso
            have int := scrutinee_measured (ev.typed now) one (by rw [measured]; rfl)
            cases int.symm.trans ev.reads
            obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.1 path
            rw [laws.int_no_payload] at hy
            cases hy
      rcases how with ⟨as', q', act, hp', read', how⟩ | ⟨one, measured⟩
      · cases hp.symm.trans hp'
        have more : ∃ more, pre = as ++ more := by
          have stillAct := reading_still read'
          rcases how with ⟨_, e⟩ | ⟨w, _, e⟩
          · refine ⟨[act], ?_⟩
            have none_ : after = [] := by
              rw [last, e]
              simp [stillAct]
            rw [none_, List.append_nil] at whole
            exact whole.symm.trans e
          · rcases cut_last acts after last with ⟨none_, _⟩ | ⟨pre', a, e', _, e'', _⟩
            · rw [none_, List.append_nil] at whole
              exact ⟨_, whole.symm.trans e⟩
            · refine ⟨[act], ?_⟩
              have e1 : pre ++ [a] = as ++ [act, .write w [] .consumed (v ++ " consumed")] := by
                rw [← e, whole, e'']
              rw [show as ++ [act, .write w [] .consumed (v ++ " consumed")] =
                (as ++ [act]) ++ [.write w [] .consumed (v ++ " consumed")] from List.append_cons _ _ _] at e1
              exact (List.append_inj' e1 rfl).1
        obtain ⟨more, rfl⟩ := more
        have quietMore : Rootless more := fun a mem => quietPre a (List.mem_append_right _ mem)
        cases byRef : (scrutineeThrough? c).isSome with
        | false =>
          have alone : q.root = none ∨ q.through = none := by
            rcases how with ⟨one, _⟩ | ⟨r, e, _⟩
            · cases hr : q.root with
              | none => exact .inl rfl
              | some r =>
                cases ht : q.through with
                | none => exact .inr rfl
                | some t =>
                  exfalso
                  have step := through_step hp hr ht
                  have place : pl.prod = "place" := by
                    rcases is with ⟨w, e⟩ | ⟨_, e⟩
                    · rw [one] at e
                      cases e
                    · exact e
                  cases none_ : scrutineeThrough? c with
                  | some x =>
                    rw [none_] at byRef
                    cases byRef
                  | none =>
                    have same : dispatchedExpr c = c := by
                      unfold dispatchedExpr
                      rw [none_]
                    rw [same] at one
                    unfold scrutineeThrough? at none_
                    rw [one] at none_
                    split at none_
                    · cases none_
                    · next p' _ e =>
                      cases e
                      rw [place, step] at none_
                      cases none_
                    · next no => exact no pl rfl
            · right
              rw [e]
          have readOf := read byRef alone
          refine arm_place laws X.wf (W := W) (place_rootless hp) quietMore quietAfter X.typed hold drop
            (fun name tag field take pay => Formed.reading_rootless _ _ _ (readOf _ _ _ _ pay)) made
            fun S wS tS kept formed k a hk tk rest kids' takes each fS => ?_
          refine placed_wanted laws hp X.wf formed (X.rooted now) X.typed wS kept tS quietAfter (fun l mem => ?_) fS
          obtain ⟨b, hb, name', take, ver, pay, rfl⟩ := each l mem
          obtain ⟨ty, u, _, typed, path, root⟩ := placed k a hk tk rest kids' b hb
          rw [byRef] at root
          have root : Bound prm sp src f (binderName b.2 (pt.pos ++ [k])) u := root
          exact ⟨name', take, _, b.2, _, ver, ty, u, rfl, readOf _ _ _ _ pay, rfl, typed, path, root.clean reads hf⟩
        | true =>
          have referOf := refer byRef
          refine arm_place laws X.wf (W := W) (place_rootless hp) quietMore quietAfter X.typed hold drop
            (fun name tag field take pay => ?_) made
            fun S wS tS kept formed k a hk tk rest kids' takes each fS => ?_
          · obtain ⟨_, _, _, _, rfl | rfl⟩ := referOf _ _ _ _ pay <;> rfl
          refine formed_wanted laws wS quietAfter (fun l mem => ?_) fS
          obtain ⟨b, hb, name', take, ver, pay, rfl⟩ := each l mem
          obtain ⟨ty, u, reads', _, path, root⟩ := placed k a hk tk rest kids' b hb
          rw [byRef] at root
          obtain ⟨r, refers, root⟩ := (show ∃ r, sp.refOf u = some r ∧ _ from root)
          obtain ⟨r', path', ty', given, forms⟩ := referOf _ _ _ _ pay
          obtain ⟨⟨i, t⟩, field, path⟩ := Option.bind_eq_some_iff.1 path
          cases path
          rw [reads', Option.bind_some, field, Option.bind_some] at given
          cases (show sp.refOf u = some ty' from given).symm.trans refers
          exact ⟨name', take, b.2, _, ver, _, rfl, ⟨r', path', forms⟩, root.clean reads hf⟩
      · -- A measure binds no payload.
        obtain ⟨a, k, pats, n, hk, rfl | ⟨m', tk, rest, takes, e, kids', rfl, each⟩⟩ := made
        · exact good_rootless (rootless_append quietPre (rootless_cons rfl quietAfter))
        · cases e
          have none_ : takes = [] := by
            cases takes with
            | nil => rfl
            | cons l ls =>
              exfalso
              obtain ⟨b, hb, _⟩ := each l List.mem_cons_self
              obtain ⟨ty, u, ev, path, _⟩ := X.types.arms kind c found k a hk b hb
              cases (scrutinee_measured (ev.typed now) one measured).symm.trans ev.reads
              obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.1 path
              rw [laws.int_no_payload] at hy
              cases hy
          rw [none_, hold, drop]
          exact good_rootless (rootless_append quietPre (rootless_cons rfl (rootless_append (rootless_append
            (rootless_append (rootless_append rootless_nil rootless_nil) quietAfter) rootless_nil) rootless_nil)))

end Arms

end Kernel.DescribeProof.RootTypes
