import Whitefoot.DescribeProof.LedArms

/-!
# Offset sources when a statement binds several values (#2191)

Destructuring evaluates the place once for all the fields. Its reads
use that same prefix. The payload of an outcome and the fields of a
result tuple are read from local binders.
-/

namespace Kernel.LedAlike

open DescribeProof

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ}
  {as bs : List (Act σ)} {es fs : List (SymEdge σ)}

theorem EdgesSources.append (left : EdgesSources f es) (right : EdgesSources f fs) :
    EdgesSources f (es ++ fs) := by
  intro e mem
  exact (List.mem_append.1 mem).elim (left e) (right e)

theorem flat_edges {α : Type} {xs : List α} {g : α → List (SymEdge σ)}
    (each : ∀ x ∈ xs, EdgesSources f (g x)) : EdgesSources f (xs.flatMap g) := by
  intro e mem
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 mem
  exact each x hx e h

theorem flat_sources {α : Type} {xs : List α} {g : α → List (Act σ)}
    (each : ∀ x ∈ xs, PathSources f (g x)) : PathSources f (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact (each x List.mem_cons_self).append (ih fun y h => each y (List.mem_cons_of_mem _ h))

theorem PathSources.local_read (name x : String) (pos : SPos) (path : SPath) :
    PathSources f [Act.read (σ := σ) name (binderName x pos) path] := by
  intro a mem r p place y _ eq
  cases List.mem_singleton.1 mem
  cases place
  exact False.elim (RootTypes.binder_no_referent x y pos eq)

theorem PathSources.prepend {a : Act σ} (h : ∀ r p, a.place? = some ⟨.root r, p⟩ → p = [])
    (tail : PathSources f as) : PathSources f (a :: as) :=
  (PathSources.short h).append tail

theorem fields_sources {p : Tree} {q : PlaceAt} {name : String} {fuel : Nat}
    (source : EvaluationSources f rd) (place : placeActs rd name fuel p = some (as, q))
    {fields : List (String × String)} {pairs : List (Act σ × Act σ)}
    {nm : String → String} {pos : SPos}
    (made : fields.mapM (fun (fld, b) => do
      let value := nm s!"field {b}"
      let read : Act σ ← match q.root, q.through with
        | some root, _ => some (Act.read value root (q.path ++ [SStep.field fld]))
        | none, some ref => some (Act.readThrough value ref (q.path ++ [SStep.field fld]))
        | none, none => none
      return (read, Act.declare b (binderName b pos) value (nm s!"version {b}"))) = some pairs)
    (ends : PathSources f bs) :
    PathSources f (as ++ pairs.map (·.1) ++ bs ++ pairs.map (·.2)) := by
  have each : ∀ x ∈ pairs, UsesPath f as x.1 ∧ PathSources f [x.2] := by
    refine Formed.gives_mapM (P := fun x : Act σ × Act σ => UsesPath f as x.1 ∧ PathSources f [x.2])
      fields (fun ⟨fld, b⟩ _ x got => ?_) pairs made
    dsimp only at got
    split at got
    · next root hr =>
      cases got
      refine ⟨?_, .short (fun _ _ h => by cases h)⟩
      intro _ _ h
      cases h
      obtain ⟨direct, subs⟩ := source.direct place hr
      exact ⟨direct, by simpa [SPath.subscripts] using subs⟩
    · cases got
      exact ⟨(fun _ _ h => by cases h), .short (fun _ _ h => by cases h)⟩
    · cases got
  refine PathSources.append (PathSources.append ?_ ends) ?_
  · apply ((evaluated source fuel).place _ _ _ place).1.insert (fun _ h => List.mem_append_left _ h)
    intro a mem
    rcases List.mem_append.1 mem with h | h
    · exact .inl h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact .inr (each x hx).1
  · have decl := fun x (h : x ∈ pairs) => (each x h).2
    clear each made
    induction pairs with
    | nil => exact .nil
    | cons x xs ih =>
      exact (decl x List.mem_cons_self).append (ih fun y h => decl y (List.mem_cons_of_mem _ h))

end Kernel.LedAlike
