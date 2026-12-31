module

public import Whitefoot.ConcurrencyProof.SettledRows
public import Whitefoot.ConcurrencyProof.HeldEnds
public import Whitefoot.OwnProofs.HandleCount

/-! # What a step is over runs that differ at cells and temporaries

The value an assignment takes is of one of the kinds temporaries hold: the value of
a cell or a temporary, one operation over a cell's present value and an operand
that touches no place at which the runs differ, or such an operand alone
(`Yields`). A function a member calls reaches the cell through a reference
parameter: its row reads the parameter first, where the runs agree, and goes on
from the place it leads to (`settle`). A step of a member touches none of these places, or is the row of an
assignment to one of them, the release of a temporary, or the end of an activation
that has some (`HeldStep`). Each such step of the base is one step of every run,
and says what temporaries there are after it (`held_step`), and so the runs go on
together (`follow_held`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the comparison of runs in part L12 (#2186).
-/

@[expose] public section


namespace Kernel
namespace Varied

open MoreHandles FrameStep Operand

variable {ι : Type}

/-! ## The value of an assignment -/

/-- The place at the root `q` holds what `t` says: a temporary, or an operation's
cell itself, its present value. -/
def Tracks (cells : CellMap) (temps : Temps) (q : Root) (t : Temp) : Prop :=
  temps q = some t ∨ t = ⟨q, .old⟩ ∧ ∃ identity combine T, cells q = some (.op identity combine, T)

/-- The row `whole` takes a value of the kind told and goes on with it as `k`. -/
inductive Yields {Q : Type} (r : StrandReach) (cells : CellMap) (temps : Temps) (s : Store) :
    Row Q → (Held → Row Q) → Option Temp → Prop
  | copy {whole : Row Q} {k : Held → Row Q} {T : Place} {act : ActId} {x : String} {t : Temp} : whole = .read T k →
      T.redirectBy r.redirect = .binding act x → Tracks cells temps (.binding act x) t →
      Yields r cells temps s whole k (some t)
  | over {whole : Row Q} {k : Held → Row Q} {left : Bool} {eval : List Owned → Except String Owned} {T : Place} {E : Row Held} {act : ActId} {x : String}
      {c : Root} {identity : Owned} {combine : Owned → Owned → Owned} {Ty : Owned → Prop} :
      whole = accRow left eval T E k → T.redirectBy r.redirect = .binding act x →
      Tracks cells temps (.binding act x) ⟨c, .old⟩ → cells c = some (.op identity combine, Ty) →
      Combines left eval combine Ty →
      (∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl →
        ∀ a ∈ RowEvent.accesses evs, differs cells temps a.place.root = false) →
      Yields r cells temps s whole k (some ⟨c, .result⟩)
  | operand {whole : Row Q} {k : Held → Row Q} {E : Row Held} : whole = graft k E →
      (∀ s' evs h, execRow r E s [] = .ok s' evs (.goto h) → ∃ d, h = .owned d) →
      (∀ s' evs ctl, execRow r E s [] = .ok s' evs ctl →
        ∀ a ∈ RowEvent.accesses evs, differs cells temps a.place.root = false) →
      Yields r cells temps s whole k none
  /-- It first reads a binding at which the runs agree. -/
  | led {P : Place} {act : ActId} {x : String} {whole : Row Q} {k : Held → Row Q} {kind : Option Temp} :
      P.redirectBy r.redirect = .binding act x → differs cells temps (.binding act x) = false →
      Yields r cells temps s whole k kind → Yields r cells temps s (.read P fun _ => whole) k kind
  /-- It reads one once it has the value. -/
  | after {P : Place} {act : ActId} {x : String} {whole : Row Q} {k k' : Held → Row Q} {kind : Option Temp} :
      P.redirectBy r.redirect = .binding act x → differs cells temps (.binding act x) = false →
      (∀ u, k (.owned u) = .read P fun _ => k' (.owned u)) →
      Yields r cells temps s whole k kind → Yields r cells temps s whole k' kind
  /-- It goes on from what such a binding, which it leaves, holds. -/
  | known {P : Place} {act : ActId} {x : String} {w : Held} {whole : Row Q} {k : Held → Row Q} {kind : Option Temp} :
      P.redirectBy r.redirect = .binding act x → differs cells temps (.binding act x) = false →
      s.root? (.binding act x) = some w →
      (∀ s' evs ctl, execRow r whole s [] = .ok s' evs ctl → Leaves (.binding act x) evs) →
      Yields r cells temps s (settle P w whole) k kind → Yields r cells temps s whole k kind

section Tracks

variable {cells : CellMap} {temps : Temps} {start h : ι → Root → Option Held}

theorem Tracks.varied {q : Root} {t : Temp} (tracks : Tracks cells temps q t) : differs cells temps q = true := by
  rcases tracks with temp | ⟨_, _, _, _, cell⟩
  · simp [differs, temp]
  · simp [differs, cell]

/-- What each run holds at a place that is told of. -/
theorem Tracks.holds {q : Root} {t : Temp} (tracks : Tracks cells temps q t) (hold : Holding cells temps start h)
    (laws : cells.Lawful) : ∃ v : ι → Owned, (∀ i, h i q = some (.owned (v i))) ∧ Computes cells h (some t) v := by
  rcases tracks with temp | ⟨rfl, identity, combine, T, cell⟩
  · obtain ⟨_, _, _, _, each⟩ := hold.tempTyped laws temp
    exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec.2,
      hold.readTemp temp fun i => (each i).choose_spec.2⟩
  · have each := hold.cellTyped laws cell
    exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec.2,
      Holding.readCell ⟨identity, combine, T, cell⟩ fun i => (each i).choose_spec.2⟩

end Tracks

section Step

variable {C P : Type} {cells : CellMap} {temps temps' : Temps} {start : ι → Root → Option Held} {s : StrandId}
  {m m' : Machine P} {n : ι → Machine P} {es : List Effect}

theorem Kept.stores (h : Kept cells temps start m n) (i : ι) :
    ∃ ks ls, Alike cells.varied (differs cells temps) ks ls m.store (n i).store := by
  obtain ⟨ks, ls, al⟩ := h.alike i
  exact ⟨ks, ls, al.store⟩

/-- The values the runs take, of the kind told. -/
theorem Yields.gives {Q : Type} {r : StrandReach} {whole : Row Q} {k : Held → Row Q} {kind : Option Temp}
    (yields : Yields r cells temps m.store whole k kind) (h : Kept cells temps start m n) (laws : cells.Lawful)
    {base : ι} (here : n base = m) {s' : Store} {evs : List RowEvent} {ctl : Control Q}
    (ok : execRow r whole m.store [] = .ok s' evs ctl) :
    ∃ v : ι → Owned, Gives cells.varied r (differs cells temps) m.store (fun i => (n i).store) whole k (v base) v s' evs ctl ∧
      Computes cells (fun i r => (n i).store.root? r) kind v := by
  induction yields generalizing s' evs ctl with
  | copy row at_ tracks =>
    obtain ⟨v, now, computes⟩ := tracks.holds h.holds laws
    refine ⟨v, ?_, computes⟩
    rw [row] at ok ⊢
    exact gives_copy h.stores at_ (by rw [← here]; exact now base) now ok
  | over row at_ tracks cell combines still =>
    rename_i left eval T E act x c identity combine Ty
    obtain ⟨v, now, computes⟩ := tracks.holds h.holds laws
    have typed : ∀ i, Ty (v i) := by
      intro i
      obtain ⟨u, tu, at_⟩ := h.holds.cellTyped laws cell i
      obtain ⟨_, _, _, _, same⟩ := computes
      have same : some (Held.owned (v i)) = (n i).store.root? c := same i
      rw [at_] at same
      cases same
      exact tu
    rw [row] at ok
    obtain ⟨d, td, gives⟩ := gives_over base h.stores combines at_ tracks.varied (by rw [← here]; exact now base)
      (typed base) (fun i => ⟨typed i, now i⟩) still ok
    refine ⟨fun i => combine (v i) d, ?_, h.holds.over laws cell computes td⟩
    rw [row]
    exact gives
  | operand row owned still =>
    rw [row] at ok
    obtain ⟨d, gives⟩ := gives_operand h.stores owned still ok
    refine ⟨fun _ => d, ?_, fun _ _ => rfl⟩
    rw [row]
    exact gives
  | led at_ free _ ih =>
    obtain ⟨begun, w, held, rest⟩ := of_read at_ ok
    obtain ⟨more, rfl, all⟩ := execRow_after _ rest
    obtain ⟨v, gives, value⟩ := ih (all [])
    exact ⟨v, gives.led at_ free begun held h.stores, value⟩
  | after at_ free same _ ih =>
    obtain ⟨v, gives, value⟩ := ih ok
    exact ⟨v, gives.after same at_ free, value⟩
  | known at_ free holds leaves _ ih =>
    have leaves := leaves _ _ _ ok
    obtain ⟨v, gives, value⟩ := ih ((settle_run at_ _ holds leaves).2 ok)
    exact ⟨v, gives.settled at_ free holds leaves h.stores, value⟩

/-! ## Steps -/

/-- The temporaries once an activation has ended. -/
def Temps.leave (temps : Temps) (act : ActId) : Temps := fun r => if stays act r then temps r else none

/-- Each value of an operation's cell has nothing to release. -/
def CellMap.Plain (cells : CellMap) : Prop :=
  ∀ r identity combine T, cells r = some (.op identity combine, T) → ∀ v, T v → v.releaseWork = false

/-- What a step that touches no place at which the runs differ is asked. -/
structure Beside (V : Root → Bool) (cells : CellMap) (m : Machine P) (s : StrandId) (m' : Machine P) : Prop where
  still : Quiet V m.trace.size m'
  began : ∀ act x, V (.binding act x) = true → act ∈ m.store.acts
  live : ∀ act x, V (.binding act x) = true → act ∈ m'.store.acts
  copies : ∀ st f, m.strand? s = some st → st.frames = [f] → ∀ x, (cells (.binding f.act x)).isSome = true →
    (st.redirect.map (·.2)).any (fun p => p.root == .binding f.act x) = true
  guards : ∀ st o hd seen next, m.strand? s = some st → st.mode = .atomic o hd seen next → hd.words = []

/-- A step of strand `s` from `m` to `m'`, where the temporaries are `temps`, and
the temporaries after it. -/
inductive HeldStep [Code C P] (c : C) (cells : CellMap) (temps : Temps) (s : StrandId) (m m' : Machine P) :
    Temps → Prop
  /-- It touches no cell and no temporary. -/
  | quiet : Beside (differs cells temps) cells m s m' → HeldStep c cells temps s m m' temps
  /-- It writes a binding that is no cell, and displaces nothing there. -/
  | fresh {st : Strand P} {f : Frame P} {fs : List (Frame P)} {k : Held → Row P} {T : Place} {ctl : Control P}
      {act : ActId} {x : String} {kind : Option Temp} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Yields st.reach cells temps m.store (Code.rowAt c f.point f.act) k kind →
      (∀ u, k (.owned u) = .write T (.owned u) (.finish ctl)) → Transfers ctl →
      T.redirectBy st.reach.redirect = .binding act x → cells (.binding act x) = none →
      HeldStep c cells temps s m m' (temps.put (.binding act x) kind)
  /-- It writes a binding that is no cell, whose value before it keeps. -/
  | again {st : Strand P} {f : Frame P} {fs : List (Frame P)} {k : Held → Row P} {T O : Place} {hold : Held → Held}
      {ctl : Control P} {act own : ActId} {x y : String} {kind : Option Temp} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Yields st.reach cells temps m.store (Code.rowAt c f.point f.act) k kind →
      (∀ u, k (.owned u) = displace hold T O ctl (.owned u)) → (∀ w, hold (.owned w) = .owned w) → Transfers ctl →
      T.redirectBy st.reach.redirect = .binding act x → O.redirectBy st.reach.redirect = .binding own y →
      cells (.binding act x) = none → differs cells temps (.binding own y) = false →
      HeldStep c cells temps s m m' ((temps.put (.binding own y) (temps (.binding act x))).put (.binding act x) kind)
  /-- It writes an operation's cell the result over its present value. -/
  | cell {st : Strand P} {f : Frame P} {fs : List (Frame P)} {k : Held → Row P} {T O : Place} {hold : Held → Held}
      {ctl : Control P} {act own : ActId} {x y : String} {identity : Owned} {combine : Owned → Owned → Owned}
      {Ty : Owned → Prop} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Yields st.reach cells temps m.store (Code.rowAt c f.point f.act) k (some ⟨.binding act x, .result⟩) →
      (∀ u, k (.owned u) = displace hold T O ctl (.owned u)) → (∀ w, hold (.owned w) = .owned w) → Transfers ctl →
      T.redirectBy st.reach.redirect = .binding act x → O.redirectBy st.reach.redirect = .binding own y →
      cells (.binding act x) = some (.op identity combine, Ty) → differs cells temps (.binding own y) = false →
      HeldStep c cells temps s m m'
        ((temps.spoil (.binding act x)).put (.binding own y) (some ⟨.binding act x, .varied⟩))
  /-- It writes a mark's constant. -/
  | mark {st : Strand P} {f : Frame P} {fs : List (Frame P)} {T : Place} {ctl : Control P} {act : ActId} {x : String}
      {v : Owned} {Ty : Owned → Prop} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Code.rowAt c f.point f.act = .write T (.owned v) (.finish ctl) → Transfers ctl →
      T.redirectBy st.reach.redirect = .binding act x → cells (.binding act x) = some (.mark v, Ty) →
      HeldStep c cells temps s m m' temps
  /-- It releases a temporary. -/
  | release {st : Strand P} {own : ActId} {y : String} {t : Temp} {walk : Owned → List ObjId} {rest : List Pending} :
      temps (.binding own y) = some t → m.strand? s = some st →
      st.pending = .release (.binding own y) walk :: rest →
      (∀ identity combine T, cells t.cell = some (.op identity combine, T) → ∀ v, T v → Plain walk v) →
      HeldStep c cells temps s m m' (temps.put (.binding own y) none)
  /-- It ends an activation that has no cell. -/
  | ends {act : ActId} : Ending c m s act → Quiet (differs cells temps) m.trace.size m' →
      (∀ x, cells (.binding act x) = none) → HeldStep c cells temps s m m' (temps.leave act)

theorem differs_leave {act : ActId} (none_ : ∀ x, cells (.binding act x) = none) :
    differs cells (temps.leave act) = leaving (differs cells temps) act := by
  funext r
  unfold differs leaving Temps.leave
  cases on : stays act r with
  | true => simp
  | false =>
    cases r with
    | binding a x =>
      have e : a = act := by simpa [stays] using on
      subst e
      simp [none_ x]
    | _ => exact absurd on (by simp [stays])

variable [Code C P] {c : C} {env : Env}

/-- The entries at which the runs differ, in the base and in another run, that are
no cell hold a value with nothing to release. -/
theorem Kept.plain (h : Kept cells temps start m n) (laws : cells.Lawful) (plain : cells.Plain) {base : ι}
    (here : n base = m) (one : HandleCount.Unique m.store) {i : ι} {ks ls : List (Root × Held)}
    (al : Vary cells.varied (differs cells temps) ks ls m (n i)) {r : Root} {v : Held} (mem : (r, v) ∈ ks ++ ls)
    (free : cells r = none) : v.releaseWork = false := by
  have uniqueBase : (order cells.varied m.store).Nodup :=
    List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) one
  have each : ∀ (j : ι), (order cells.varied (n j).store).Nodup → (r, v) ∈ goneRoots (differs cells temps) (n j).store →
      v.releaseWork = false := by
    intro j unique mem
    obtain ⟨among, varied⟩ := List.mem_filter.mp mem
    have visible : cells.varied r = false := by simp [CellMap.varied, free]
    have now : (n j).store.root? r = some v := by
      rw [← root?_without _ visible]
      exact Store.root?_of_mem unique (List.mem_filter.mpr ⟨among, by simp [visible]⟩)
    have temp : (temps r).isSome = true := by
      have varied : ((cells r).isSome || (temps r).isSome) = true := varied
      rw [free] at varied
      exact varied
    obtain ⟨t, temp⟩ := Option.isSome_iff_exists.mp temp
    obtain ⟨identity, combine, T, cell, typed⟩ := h.holds.tempTyped laws temp
    obtain ⟨u, tu, at_⟩ := typed j
    have at_ : (n j).store.root? r = some (.owned u) := at_
    rw [now] at at_
    cases at_
    exact plain _ _ _ _ cell u tu
  rcases List.mem_append.mp mem with mem | mem
  · refine each base (by rw [here]; exact uniqueBase) ?_
    rw [here, al.store.left]
    exact mem
  · refine each i ?_ ?_
    · show (order cells.varied (n i).store).Nodup
      rw [al.store.ordered]
      exact uniqueBase
    · rw [al.store.right]
      exact mem

/-- The runs' stores after a step, where each says how it differs and what it
keeps there. -/
theorem Kept.gather {V : Root → Bool} (is : differs cells temps' = V)
    (each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧ (∃ ks ls, Vary cells.varied V ks ls m' n₁) ∧
      ∀ r, V r = true → n₁.store.root? r = (n i).store.root? r)
    (holds : Holding cells temps' start fun i r => (n i).store.root? r) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Kept cells temps' start m' n' := by
  subst is
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, fun i => (each i).choose_spec.2.1,
    holds.kept fun i r at_ => (each i).choose_spec.2.2 r at_⟩

/-- A step of the base is one step of every run. -/
theorem held_step [RecordFree C P] (h : Kept cells temps start m n) {base : ι} (here : n base = m) (laws : cells.Lawful)
    (plain : cells.Plain) (roots : ∀ r, differs cells temps r = true → ∃ act x, r = .binding act x)
    (one : HandleCount.Unique m.store) (raw : stepStrand c env m s = .next m' es) (bare : m.unrecorded = m)
    (kind : HeldStep c cells temps s m m' temps') (inv : Inv m) (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Kept cells temps' start m' n' := by
  cases kind with
  | quiet beside =>
    refine Kept.gather rfl (fun i => ?_) h.holds
    obtain ⟨ks, ls, al⟩ := h.alike i
    have loose : ∀ st f, m.strand? s = some st → st.frames = [f] → Loose (ks ++ ls) st f.act := by
      intro st f found frames x v mem
      cases cell : cells (.binding f.act x) with
      | none => exact .inr (h.plain laws plain here one al mem cell)
      | some _ => exact .inl (beside.copies st f found frames x (by rw [cell]; rfl))
    obtain ⟨n₁, e₁, al₁⟩ := stepAlikeLoose al raw bare inv roots beside.began beside.guards loose beside.still beside.live
      inOrder
    exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r at_ => kept_right al.store al₁.store at_⟩
  | fresh found run idle frames yields ends goes at_ free =>
    obtain ⟨s₁, evs, ctl, row⟩ := row_of_step raw found run idle frames
    obtain ⟨v, gives, value⟩ := yields.gives h laws here row
    obtain ⟨n', steps, kept, _⟩ := h.toTemp raw bare found run idle frames goes at_ free row (gives.congr ends) value
    exact ⟨n', steps, kept⟩
  | again found run idle frames yields ends owned goes at_ old free apart =>
    rename_i st f fs k T O hold C' act own x y kind
    obtain ⟨s₁, evs, ctl, row⟩ := row_of_step raw found run idle frames
    obtain ⟨v, gives, value⟩ := yields.gives h laws here row
    have gives := gives.congr (k' := displace hold T O C') ends
    cases temp : temps (.binding act x) with
    | some before =>
      obtain ⟨n', steps, kept, _⟩ :=
        h.toTempOver laws here raw bare found run idle frames goes owned at_ old temp apart row gives value
      exact ⟨n', steps, kept⟩
    | none =>
      have same : temps.put (.binding own y) none = temps := by
        funext q
        unfold Temps.put
        split
        · rename_i e
          simp only [differs, Bool.or_eq_false_iff] at apart
          rw [e]
          exact (Option.isNone_iff_eq_none.mp (by simpa using apart.2)).symm
        · rfl
      rw [same]
      obtain ⟨n', steps, kept, _⟩ := h.toTemp raw bare found run idle frames goes at_ free row
        (gives.beside at_ old (by simp [differs, free, temp]) apart) value
      exact ⟨n', steps, kept⟩
  | cell found run idle frames yields ends owned goes at_ old cell free =>
    obtain ⟨s₁, evs, ctl, row⟩ := row_of_step raw found run idle frames
    obtain ⟨v, gives, value⟩ := yields.gives h laws here row
    obtain ⟨n', steps, kept, _⟩ :=
      h.toCell laws here raw bare found run idle frames goes owned at_ old cell free row (gives.congr ends) value
    exact ⟨n', steps, kept⟩
  | mark found run idle frames row goes at_ cell =>
    exact h.toMark base raw bare found run idle frames row goes at_ cell
  | release temp found owed flat =>
    obtain ⟨identity, combine, T, cell, typed⟩ := h.holds.tempTyped laws temp
    exact h.release here raw temp found owed fun i => by
      obtain ⟨u, tu, at_⟩ := typed i
      exact ⟨u, at_, flat _ _ _ cell u tu⟩
  | ends ending still none_ =>
    rename_i act
    have holds : Holding cells (temps.leave act) start fun i r => (n i).store.root? r := by
      refine ⟨h.holds.cell, fun q t temp => ?_⟩
      unfold Temps.leave at temp
      split at temp
      · exact h.holds.temp q t temp
      · cases temp
    refine Kept.gather (differs_leave none_) (fun i => ?_) holds
    obtain ⟨ks, ls, al⟩ := h.alike i
    have away : Away cells.varied act := fun x => by simp [CellMap.varied, none_ x]
    exact endsAlike al raw bare away inv ending still fun x v mem => h.plain laws plain here one al mem (none_ x)

end Step

/-! ## Runs -/

section Runs

variable {C P : Type} [Code C P] {c : C} {env : Env} {cells : CellMap} {temps : Temps}
  {start : ι → Root → Option Held} {s : StrandId} {inside : Machine P → Prop} {base : ι}

/-- The runs together, where `At temps x` says what the temporaries are at a machine
`x` the base's own run reaches. Where one of them runs from `n j` to `u`, the base
and every other machine run under that same input order, and at the end they
differ at the cells and the temporaries there are then. `free` says of the base's
run that no step is stuck or waits at a guard, and `kind` what each step of it is. -/
theorem follow_held [RecordFree C P] {At : Temps → Machine P → Prop} {a : Machine P} (first : a.unrecorded = a)
    (laws : cells.Lawful) (plain : cells.Plain)
    (inOrder : ∀ o k, env.overlap o k = false)
    (strands : ∀ x y : Machine P, y.strands = x.strands → inside x → inside y)
    (free : ∀ x, StepsAlone c env s inside a x → inside x → (Inv x ∧ HandleCount.Unique x.store) ∧
      (∀ why, stepStrand c env x s ≠ .stop (.stuck why)) ∧
      ∀ st o hd seen next, x.strand? s = some st → st.mode ≠ .atomic o hd seen next)
    (roots : ∀ temps x, At temps x → ∀ r, differs cells temps r = true → ∃ act y, r = .binding act y)
    (commits : ∀ temps x es, At temps x → At temps (Kernel.commit x es))
    (kind : ∀ temps x x' es, StepsAlone c env s inside a x → inside x → At temps x →
      stepStrand c env x s = .next x' es → ∃ temps', HeldStep c cells temps s x x' temps' ∧ At temps' x')
    {m : Machine P} (reached : StepsAlone c env s inside a m) {n : ι → Machine P} (at_ : At temps m)
    (h : Kept cells temps start m n) (here : n base = m) (j : ι) {v u : Machine P} (from_ : n j = v)
    (run : StepsAlone c env s inside v u) :
    ∃ (m' : Machine P) (n' : ι → Machine P), StepsAlone c env s inside a m' ∧
      (∀ i, StepsAlone c env s inside (n i) (n' i)) ∧ n' j = u ∧ n' base = m' ∧
      ∃ temps', At temps' m' ∧ Kept cells temps' start m' n' :=
  follow (T := fun x k => ∃ temps, At temps x ∧ Kept cells temps start x k) strands
    (fun x path atX => (free x path atX).2)
    (fun _ _ ⟨_, _, kept⟩ i => by obtain ⟨_, _, al⟩ := kept.alike i; exact al.rest)
    (fun _ _ es ⟨temps, holds, kept⟩ => ⟨temps, commits _ _ es holds, kept.commit es⟩)
    (fun x _ _ _ path atX ⟨temps, holds, kept⟩ here raw => by
      obtain ⟨temps', step, holds'⟩ := kind temps x _ _ path atX holds raw
      obtain ⟨k', steps, kept'⟩ := held_step kept here laws plain (roots temps x holds) (free x path atX).1.2 raw
        (path.bare first) step
        (free x path atX).1.1 inOrder
      exact ⟨k', steps, temps', holds', kept'⟩)
    reached ⟨temps, at_, h⟩ here j from_ run

end Runs

end Varied
end Kernel
