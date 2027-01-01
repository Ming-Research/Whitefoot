module

public import Whitefoot.ReadProgram.Parallel.Defs
public import Whitefoot.ReadProgram.WindowProof
public import Whitefoot.Prelude.ReaderCode
public import Whitefoot.Prelude.LinkedSupply
public import Whitefoot.Prelude.LinkedWait
public import Whitefoot.Prelude.LinkedPlaces

/-! # From the program's concrete applications to its supplied rows -/

@[expose] public section

namespace Kernel.ReadProgram
open Prelude

private theorem mapped {A B : Type} {f : A → Option B} (xs : List A)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, head⟩ := each x List.mem_cons_self
    obtain ⟨ys, tail⟩ := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
    rw [List.mapM_cons, head, tail]
    exact ⟨y :: ys, rfl⟩

/-- The reader has already checked specialization and deduplicated the
instance names. It remains to construct the executable row of each
specialization. It suffices to do this for a single choice of map inputs. -/
theorem Parallel.link {r : Parallel} (outer : r.outer = outerOf r.built)
    {R : Reader} {src : SourceProgram} {formal : String → Nat → Option String}
    (library : R.library src = r.library formal)
    (build : ∀ i app s, r.outer.apps[i]? = some (app, s) →
      ∀ z, specializationOf app.name app.types app.consts r.built.parts.inv = some z →
      s.fn.boundary = z.fn.boundary →
      ∃ d, supply (executionCells r.built.parts.inv {}) {} z.fn app.types z.consts
        (suppliedPt i) (resumePt i) = some d)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  let apps := r.outer.apps.map Prod.fst
  have unique : (apps.map (·.id)).Nodup := by
    rw [show apps = (outerOf r.built).apps.map Prod.fst by rw [← outer], List.map_map]
    exact application_ids _
  have defs : ∃ ds, sourceDefinitions r.built.parts.inv {} apps = some ds := by
    unfold sourceDefinitions linkDefinitions
    simp only [guard, unique, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    apply mapped
    rintro ⟨app, i⟩ mem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_zipIdx] at hj
    obtain ⟨a, atIndex, eq⟩ := Option.map_eq_some_iff.mp hj
    have pos : i = j := by simpa using (congrArg Prod.snd eq).symm
    subst i
    have found : apps[j]? = some app := atIndex.trans (congrArg some (congrArg Prod.fst eq))
    unfold apps at found
    rw [List.getElem?_map] at found
    obtain ⟨⟨a, s⟩, index, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨z, chosen, same⟩ := (application_member (b := r.built)
      (by rw [← outer]; exact List.mem_of_getElem? index) (a := a) (s := s)).2
    obtain ⟨d, made⟩ := build j a s index z chosen same
    simp only [chosen, Option.bind_some, made]
    exact ⟨_, rfl⟩
  obtain ⟨ds, linked⟩ := defs
  have initial : ∃ c, R.codeFor src {} = some c := by
    unfold Reader.codeFor
    rw [library]
    change ∃ c, R.executionCode src r.built.parts.inv apps {} = some c
    unfold Reader.executionCode
    rw [linked]
    exact ⟨_, rfl⟩
  obtain ⟨c, ready⟩ := initial
  obtain ⟨d, ok, _⟩ := Reader.codeFor_inputs ready inputs
  exact ⟨d, ok⟩

end Kernel.ReadProgram

namespace Kernel.Reader
open Prelude DescribeProof.Returns

variable {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
  {start : EntryStart}

/-- Read the formal at the original token. The lookup uses the saved
member continuation, while the definition index selects the operands. -/
theorem codeFor_window_token {inputs : Inputs} {r : ReadProgram.Parallel}
    {formal : String → Nat → Option String} {saved : SourcePt} {token i : Nat}
    {d : Definition SourcePt} (prepared : R.codeFor src inputs = some c)
    (library : R.library src = r.library formal) (selected : c.definitions[i]? = some d)
    (found : token ∈ r.code.returnTokens saved)
    (agree : ∀ k ∈ r.code.returnTokens saved, (formal saved.fn k).isSome = (formal saved.fn token).isSome) :
    Code.windowEntry c (suppliedPt i) saved = d.windowEntry (!(formal saved.fn token).isSome) := by
  rw [codeFor_window prepared selected, library]
  exact congrArg (fun bit : Bool => d.windowEntry (!bit)) (SiteCode.indirectAt_token found agree)

theorem codeFor_rows (prepared : R.codeFor src env.inputs = some c)
    (formed : start.Formed) :
    RowsFromSupplyFor c (c.layout (R.layout src)) ∧
    SuppliedGuardsDefinedFor c (c.layout (R.layout src)) env start := by
  have link := (execution_parts prepared).1
  exact ⟨LinkedSites.rowsFromSupplyFor link _, LinkedSites.guards_defined link formed⟩

/-- The source proof only owes the site rows. Keep reachability on the
actual started machine even when the current row is a site row. -/
theorem codeFor_controls (prepared : R.codeFor src env.inputs = some c)
    (formed : start.Formed) (m : Machine SourcePt) (r : Realization R.BodyTy SourcePt)
    (source : ∀ s st f store events ctl,
      RunningFrame (⟨c, start, formed⟩ : Started LinkedSites) env m s st f →
      suppliedRow? c.definitions f.point = none →
      execRow st.reach (Code.rowAt c.sites f.point f.act) m.store [] = .ok store events ctl →
      ∀ q ∈ ctl.ownPlaces, ((∃ d x, (st.reached q).root = .binding d x) ∨ ∃ o, (st.reached q).root = .state o) ∧
        ∀ fn i g b, AtNode (R.functions src) r f.point fn i g b →
          CopyRoot (st.reached q).root ∨ ¬ PassedIn (r.states fn i).openedNames m.store f.act (st.reached q)) :
    ControlsNameOwnAt (⟨c, start, formed⟩ : Started LinkedSites) env (R.functions src) r m := by
  intro s st f store events ctl running ran q mem
  change execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl at ran
  rcases c.rowAt_cases f.point f.act with ⟨absent, eq⟩ | ⟨name, row, found, _⟩
  · rw [eq] at ran
    exact source _ _ _ _ _ _ running absent ran q mem
  · have mark : (c.layout (R.layout src)).supplied f.point = some name := by
      simp only [LinkedSites.layout, found, Option.map_some]
    obtain ⟨binding, safe⟩ := LinkedSites.control_places (execution_parts prepared).1 mark running ran mem
    exact ⟨.inl binding, fun _ _ _ _ _ => safe.imp_right fun h => h _⟩

end Kernel.Reader
