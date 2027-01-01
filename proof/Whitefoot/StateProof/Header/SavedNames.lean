module

public import Whitefoot.StateProof.Header.SavedPaths
public import Whitefoot.StateProof.Header.Summaries
public import Whitefoot.StateProof.ReadKey

/-!
# The names a loop's header gives a saved path's subscripts (part L8, #2020)

A header names each subscript of a location's path by the holder, the location's root and the shape above
the subscript (`HeaderInfo.indexPath`), and an arrival gives it the value of the subscript at the same
position of the incoming target's path (`HeaderInfo.indexValues`). This file proves that no two subscripts
of one header have one name (`indexNames_base`, `named_nodup`), so each has the value of its own position
(`indexValues_at`), and that the header's path then is of the shape and the values of a prefix of the
incoming target's (`described_path`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace SavedPaths

open ReadKey HeaderSummary

variable {σ : StateSetting}

/-! ## The names along a path -/

/-- A path with its subscripts named from the name `k` of what is above it. -/
def namedFrom : String → SPath → SPath
  | _, [] => []
  | k, .index _ :: p => .index (k ++ "[]") :: namedFrom (k ++ "[]") p
  | k, .field f :: p => .field f :: namedFrom (k ++ SStep.key (.field f)) p
  | k, .payload v f :: p => .payload v f :: namedFrom (k ++ SStep.key (.payload v f)) p

/-- What a header's names of the subscripts of a holder's location start with. -/
def nameBase (h : HeaderInfo) (r root : String) : String :=
  h.name ++ " index " ++ readComponent r ++ "@" ++ readComponent root

/-- One step of `HeaderInfo.indexPath`. -/
def nameStep (acc : String × List SStep) (step : SStep) : String × List SStep :=
  match step with
  | .index _ =>
    let k := acc.1 ++ "[]"
    (k, .index k :: acc.2)
  | s => (acc.1 ++ s.key, s :: acc.2)

theorem nameStep_all : ∀ (p : SPath) (k : String) (acc : List SStep),
    (p.foldl nameStep (k, acc)).2.reverse = acc.reverse ++ namedFrom k p
  | [], _, acc => (List.append_nil _).symm
  | .index i :: p, k, acc => by
    have h := nameStep_all p (k ++ "[]") (.index (k ++ "[]") :: acc)
    rw [List.reverse_cons, List.append_assoc] at h
    exact h
  | .field f :: p, k, acc => by
    have h := nameStep_all p (k ++ SStep.key (.field f)) (.field f :: acc)
    rw [List.reverse_cons, List.append_assoc] at h
    exact h
  | .payload v f :: p, k, acc => by
    have h := nameStep_all p (k ++ SStep.key (.payload v f)) (.payload v f :: acc)
    rw [List.reverse_cons, List.append_assoc] at h
    exact h

theorem indexPath_named (h : HeaderInfo) (r root : String) (p : SPath) :
    h.indexPath r root p = namedFrom (nameBase h r root) p :=
  nameStep_all p (nameBase h r root) []

theorem named_shape : ∀ (p : SPath) (k : String), (namedFrom k p).shape = p.shape
  | [], _ => rfl
  | s :: p, k => by
    cases s <;> simp only [namedFrom, SPath.shape, List.map_cons] <;> exact congrArg (List.cons _) (named_shape p _)

/-- Renaming the subscripts of a path leaves its shape. -/
theorem indexPath_shape (h : HeaderInfo) (r root : String) (p : SPath) : (h.indexPath r root p).shape = p.shape := by
  rw [indexPath_named]
  exact named_shape _ _

/-- `x` is `k` and more, which starts with a character no component has. -/
def Extends (k x : String) : Prop := ∃ c t, Delim c ∧ x.toList = k.toList ++ c :: t

theorem Extends.trans {a b c : String} (h : Extends a b) (h' : Extends b c) : Extends a c := by
  obtain ⟨d, t, hd, h1⟩ := h
  obtain ⟨e, u, _, h2⟩ := h'
  exact ⟨d, t ++ e :: u, hd, by rw [h2, h1, List.append_assoc]; rfl⟩

theorem Extends.ne {a b : String} (h : Extends a b) : a ≠ b := by
  rintro rfl
  obtain ⟨_, _, _, h1⟩ := h
  have h2 := congrArg List.length h1
  rw [List.length_append, List.length_cons] at h2
  omega

theorem extends_index (k : String) : Extends k (k ++ "[]") :=
  ⟨'[', [']'], Or.inr (Or.inr (Or.inl rfl)), by
    rw [String.toList_append, show "[]".toList = ['[', ']'] by decide]⟩

theorem extends_field (k f : String) : Extends k (k ++ SStep.key (.field f)) :=
  ⟨'.', (readComponent f).toList, Or.inl rfl, by
    show (k ++ ("." ++ readComponent f)).toList = _
    rw [String.toList_append, String.toList_append, show ".".toList = ['.'] by decide]
    rfl⟩

theorem extends_payload (k v f : String) : Extends k (k ++ SStep.key (.payload v f)) :=
  ⟨'@', (readComponent v).toList ++ (".".toList ++ (readComponent f).toList), Or.inr (Or.inl rfl), by
    show (k ++ ("@" ++ readComponent v ++ "." ++ readComponent f)).toList = _
    simp only [String.toList_append, show "@".toList = ['@'] by decide, List.append_assoc, List.cons_append,
      List.nil_append]⟩

theorem named_extends : ∀ (p : SPath) (k : String), ∀ x ∈ (namedFrom k p).subscripts, Extends k x
  | [], _, _, hx => by cases hx
  | .index i :: p, k, x, hx => by
    have hx' : x ∈ (k ++ "[]") :: (namedFrom (k ++ "[]") p).subscripts := hx
    rcases List.mem_cons.1 hx' with rfl | hx'
    · exact extends_index k
    · exact (extends_index k).trans (named_extends p _ x hx')
  | .field f :: p, k, x, hx => (extends_field k f).trans (named_extends p (k ++ SStep.key (.field f)) x hx)
  | .payload v f :: p, k, x, hx =>
    (extends_payload k v f).trans (named_extends p (k ++ SStep.key (.payload v f)) x hx)

theorem named_nodup : ∀ (p : SPath) (k : String), (namedFrom k p).subscripts.Nodup
  | [], _ => List.nodup_nil
  | .index i :: p, k => by
    have h : ((k ++ "[]") :: (namedFrom (k ++ "[]") p).subscripts).Nodup :=
      List.nodup_cons.2 ⟨fun hm => (named_extends p _ _ hm).ne rfl, named_nodup p _⟩
    exact h
  | .field f :: p, k => named_nodup p (k ++ SStep.key (.field f))
  | .payload v f :: p, k => named_nodup p (k ++ SStep.key (.payload v f))

/-- A subscript's name gives back its holder and its location's root. -/
theorem indexNames_base {h : HeaderInfo} {r r' root root' : String} {p p' : SPath} {x : String}
    (hx : x ∈ (h.indexPath r root p).subscripts) (hx' : x ∈ (h.indexPath r' root' p').subscripts) :
    r = r' ∧ root = root' := by
  rw [indexPath_named] at hx hx'
  obtain ⟨c, t, hc, h1⟩ := named_extends _ _ x hx
  obtain ⟨c', t', hc', h2⟩ := named_extends _ _ x hx'
  rw [h1] at h2
  have base : ∀ (a b : String) (u : List Char), (nameBase h a b).toList ++ u =
      (h.name ++ " index ").toList ++ (a.toList.flatMap esc ++ '@' :: (b.toList.flatMap esc ++ u)) := by
    intro a b u
    unfold nameBase
    rw [String.toList_append, String.toList_append, String.toList_append, readComponent_toList, readComponent_toList,
      show "@".toList = ['@'] by decide]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [base, base] at h2
  have at_ : Delim '@' := Or.inr (Or.inl rfl)
  obtain ⟨h3, h4⟩ := component_split _ _ (stops_cons at_ _) (stops_cons at_ _) (List.append_cancel_left h2)
  obtain ⟨h5, _⟩ := component_split _ _ (stops_cons hc _) (stops_cons hc' _) (List.cons.inj h4).2
  exact ⟨String.toList_injective h3, String.toList_injective h5⟩

/-! ## A location that describes a target -/

variable {i j : String → Option Int}

theorem same_length {p q : SPath} (h : SamePath i j p q) : p.length = q.length := by
  induction h with
  | nil => rfl
  | field _ _ ih => simp only [List.length_cons, ih]
  | payload _ _ _ ih => simp only [List.length_cons, ih]
  | index _ _ ih => simp only [List.length_cons, ih]

theorem named_length : ∀ (p : SPath) (k : String), (namedFrom k p).length = p.length
  | [], _ => rfl
  | .index _ :: p, k => congrArg (· + 1) (named_length p (k ++ "[]"))
  | .field f :: p, k => congrArg (· + 1) (named_length p (k ++ SStep.key (.field f)))
  | .payload v f :: p, k => congrArg (· + 1) (named_length p (k ++ SStep.key (.payload v f)))

/-- A path whose shape is a prefix of another's has the steps of a prefix of
it, and its named subscripts have the values there that `j` gives the other's. -/
theorem named_same : ∀ (l p : SPath) (k : String), l.shape <+: p.shape →
    (∀ x y, (x, y) ∈ (namedFrom k l).subscripts.zip p.subscripts → i x = j y) →
      ∃ p1 p2, p = p1 ++ p2 ∧ SamePath i j (namedFrom k l) p1
  | [], p, _, _, _ => ⟨[], p, rfl, .nil⟩
  | s :: l, [], _, h, _ => by
    have h' : SPath.shape (s :: l) = [] := List.prefix_nil.1 h
    exact absurd h' (by simp [SPath.shape])
  | .index a :: l, .index b :: p, k, h, hv => by
    obtain ⟨p1, p2, rfl, h1⟩ := named_same l p (k ++ "[]") (List.cons_prefix_cons.1 h).2
      fun x y hm => hv x y (List.mem_cons_of_mem _ hm)
    exact ⟨.index b :: p1, p2, rfl, .index (hv _ _ List.mem_cons_self) h1⟩
  | .field a :: l, .field b :: p, k, h, hv => by
    obtain ⟨h0, h2⟩ := List.cons_prefix_cons.1 h
    have h0' : ShapeStep.place (.field a) = .place (.field b) := h0
    cases h0'
    obtain ⟨p1, p2, rfl, h1⟩ := named_same l p (k ++ SStep.key (.field a)) h2 hv
    exact ⟨.field a :: p1, p2, rfl, .field a h1⟩
  | .payload a c :: l, .payload b d :: p, k, h, hv => by
    obtain ⟨h0, h2⟩ := List.cons_prefix_cons.1 h
    have h0' : ShapeStep.place (.payload a c) = .place (.payload b d) := h0
    cases h0'
    obtain ⟨p1, p2, rfl, h1⟩ := named_same l p (k ++ SStep.key (.payload a c)) h2 hv
    exact ⟨.payload a c :: p1, p2, rfl, .payload a c h1⟩
  | .index _ :: _, .field b :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.index "*") = .place (.field b) from (List.cons_prefix_cons.1 h).1)
  | .index _ :: _, .payload b b' :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.index "*") = .place (.payload b b') from (List.cons_prefix_cons.1 h).1)
  | .field a :: _, .index _ :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.field a) = .place (.index "*") from (List.cons_prefix_cons.1 h).1)
  | .field a :: _, .payload b b' :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.field a) = .place (.payload b b') from (List.cons_prefix_cons.1 h).1)
  | .payload a a' :: _, .index _ :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.payload a a') = .place (.index "*") from (List.cons_prefix_cons.1 h).1)
  | .payload a a' :: _, .field b :: _, _, h, _ =>
    nomatch (show ShapeStep.place (.payload a a') = .place (.field b) from (List.cons_prefix_cons.1 h).1)

/-- What a location that describes a target says of the target's path and
capture. -/
theorem described_path {l : HeaderLoc} {t : RefTarget} (h : l.describes t = true) (k : String)
    (hv : ∀ x y, (x, y) ∈ (namedFrom k l.path).subscripts.zip t.path.subscripts → i x = j y) :
    l.root = t.root ∧ ∃ p1 p2, t.path = p1 ++ p2 ∧ SamePath i j (namedFrom k l.path) p1 ∧
      (l.plain = true → t.capture = .plain ∧ p2 = []) ∧ (l.plain = false → t.capture.mode? = l.mode) := by
  unfold HeaderLoc.describes at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  cases hp : l.plain with
  | true =>
    rw [ite_eq_left hp, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    have hpre : l.path.shape <+: t.path.shape := ⟨[], by rw [List.append_nil, h.2]⟩
    obtain ⟨p1, p2, h1, h2⟩ := named_same l.path t.path k hpre hv
    refine ⟨p1, p2, h1, h2, fun _ => ⟨h.1, ?_⟩, fun hn => absurd hn (by simp)⟩
    have h3 := congrArg List.length h.2
    unfold SPath.shape at h3
    rw [List.length_map, List.length_map, h1, List.length_append, ← same_length h2, named_length] at h3
    exact List.eq_nil_of_length_eq_zero (by omega)
  | false =>
    have hn : ¬ l.plain = true := by rw [hp]; exact Bool.false_ne_true
    rw [ite_eq_right hn, Bool.and_eq_true] at h
    have h := h.1
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p1, p2, h1, h2⟩ := named_same l.path t.path k (List.isPrefixOf_iff_prefix.1 h.2) hv
    exact ⟨p1, p2, h1, h2, fun hn => absurd hn (by simp), fun _ => h.1⟩

/-! ## The value each name has at an arrival -/

theorem findSome_unique {α β : Type} {f : α → Option β} {c : β} : ∀ {l : List α},
    (∀ a ∈ l, ∀ b, f a = some b → b = c) → (∃ a ∈ l, f a = some c) → l.findSome? f = some c
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: l, hall, ⟨b, hb, hf⟩ => by
    rw [List.findSome?_cons]
    cases ha : f a with
    | some x => exact congrArg some (hall a List.mem_cons_self x ha)
    | none =>
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [ha] at hf
        cases hf
      · exact findSome_unique (fun a' h' => hall a' (List.mem_cons_of_mem _ h')) ⟨b, hb, hf⟩

theorem findSome_mem {α β : Type} {f : α → Option β} {c : β} : ∀ {l : List α}, l.findSome? f = some c →
    ∃ a ∈ l, f a = some c
  | [], h => nomatch h
  | a :: l, h => by
    rw [List.findSome?_cons] at h
    cases ha : f a with
    | some x =>
      rw [ha] at h
      exact ⟨a, List.mem_cons_self, ha.trans h⟩
    | none =>
      rw [ha] at h
      obtain ⟨b, hb, hf⟩ := findSome_mem h
      exact ⟨b, List.mem_cons_of_mem _ hb, hf⟩

theorem zip_unique {α β : Type} {x : α} {y y' : β} : ∀ {l : List α} {m : List β}, l.Nodup →
    (x, y) ∈ l.zip m → (x, y') ∈ l.zip m → y = y'
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: l, b :: m, hd, h, h' => by
    rw [List.zip_cons_cons] at h h'
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    rcases List.mem_cons.1 h with h1 | h1 <;> rcases List.mem_cons.1 h' with h2 | h2
    · cases h1
      cases h2
      rfl
    · cases h1
      exact absurd (List.of_mem_zip h2).1 hn
    · cases h2
      exact absurd (List.of_mem_zip h1).1 hn
    · exact zip_unique hd h1 h2

theorem map_inj_mem {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | c :: l, hd, a, ha, b, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · rw [ha1, hb1]
    · exact absurd (List.mem_map.2 ⟨b, hb1, by rw [← he, ha1]⟩) hd.1
    · exact absurd (List.mem_map.2 ⟨a, ha1, by rw [he, hb1]⟩) hd.1
    · exact map_inj_mem hd.2 a ha1 b hb1 he

theorem flatMap_nodup {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ a ∈ l, (f a).Nodup
  | [], _, _, h => absurd h List.not_mem_nil
  | c :: l, hd, a, ha => by
    rw [List.flatMap_cons] at hd
    obtain ⟨h1, h2, _⟩ := List.nodup_append.1 hd
    rcases List.mem_cons.1 ha with ha1 | ha1
    · rw [ha1]
      exact h1
    · exact flatMap_nodup h2 a ha1

/-- The number of entries a parameter refers to lies right at the root, so its
location has no subscript to name. -/
theorem numbered_path {l : HeaderLoc} (h : l.numbered = true) : l.path = [] :=
  List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 h).2

theorem numbered_length {l : HeaderLoc} (h : l.numbered = true) : l.entriesLength = true :=
  (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2

theorem numbered_none {l : HeaderLoc} (h : l.entriesLength = false) : l.numbered = false := by
  simp [HeaderLoc.numbered, h]

theorem target_numbered_none {t : RefTarget} (h : t.entriesLength = false) : t.numbered = false := by
  simp [RefTarget.numbered, h]

theorem numbered_nonplain {l : HeaderLoc} (h : l.numbered = true) : l.plain = false := by
  have exact_ := numbered_length h
  unfold HeaderLoc.entriesLength at exact_
  have steps := beq_iff_eq.1 (Bool.and_eq_true_iff.1 exact_).2
  unfold HeaderLoc.plain
  rw [steps]
  simp

/-- A location with a named subscript is no such number. -/
theorem unnumbered {h : HeaderInfo} {r : String} {l : HeaderLoc} {x : String}
    (hx : x ∈ (h.indexPath r l.root l.path).subscripts) : l.numbered = false := by
  cases number : l.numbered with
  | false => rfl
  | true =>
    rw [numbered_path number] at hx
    cases hx

/-- A holder has one location for a root, and one for the number of the
entries the root's parameter refers to. -/
theorem one_location {h : HeaderInfo} {st : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts)
    {r : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries) {l l' : HeaderLoc} (hl : l ∈ ls)
    (hl' : l' ∈ ls) (he : l.root = l'.root) (number : l.numbered = l'.numbered) : l = l' := by
  have h1 : (Extend.captureNames h).Nodup := (List.nodup_append.1 (List.nodup_append.1 ok.nodup).1).2.1
  have h2 : (h.choiceNames r ls).Nodup := flatMap_nodup h1 (r, ls) hr
  exact map_inj_mem h2 l hl l' hl' (by rw [he, number])

/-- A header summarizes a root once. -/
theorem one_summary {h : HeaderInfo} (ap : HeaderSummary.Apart h) {r : String} {ls ls' : List HeaderLoc}
    (hr : (r, ls) ∈ h.summaries) (hr' : (r, ls') ∈ h.summaries) : ls = ls' :=
  congrArg Prod.snd (map_inj_mem ap.roots (r, ls) hr (r, ls') hr' rfl)

/-- An arrival gives each subscript of a holder's location the value of the
subscript at its position in the incoming target's path. -/
theorem indexValues_at {h : HeaderInfo} {st input : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts)
    {v : SValuation} {r : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc} (hl : l ∈ ls)
    {t : RefTarget} (ht : incomingTargets input v r = [t]) (root : l.root = t.root) {x y : String}
    (hm : (x, y) ∈ (h.indexPath r l.root l.path).subscripts.zip t.path.subscripts) {c : Held}
    (hc : contentIn (evalAll σ v input) y = some c) : h.indexValues input v x = some c := by
  have nodup : (h.indexPath r l.root l.path).subscripts.Nodup := by
    rw [indexPath_named]
    exact named_nodup _ _
  have inner : ∀ b, ((((h.indexPath r l.root l.path).subscripts.zip t.path.subscripts).lookup x).bind
      (contentIn (evalAll σ v input))) = some b → b = c := by
    intro b hb
    obtain ⟨y', h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    rw [← zip_unique nodup hm (mem_of_lookup _ h1), hc] at h2
    exact (Option.some.inj h2).symm
  have found : ((((h.indexPath r l.root l.path).subscripts.zip t.path.subscripts).lookup x).bind
      (contentIn (evalAll σ v input))) = some c := by
    rw [lookup_agreed hm fun z hz he => ?_]
    · exact hc
    · obtain ⟨x', y'⟩ := z
      have he' : x' = x := he
      subst he'
      exact zip_unique nodup hz hm
  unfold HeaderInfo.indexValues
  refine findSome_unique (fun p hp b hb => ?_) ⟨(r, ls), hr, ?_⟩
  · obtain ⟨r', ls'⟩ := p
    obtain ⟨l', hl', hb1⟩ := findSome_mem hb
    obtain ⟨t', ht', hb2'⟩ := findSome_mem hb1
    have hb2 : (if (t'.root == l'.root) = true then
        (((h.indexPath r' l'.root l'.path).subscripts.zip t'.path.subscripts).lookup x).bind
          (contentIn (evalAll σ v input)) else none) = some b := hb2'
    split at hb2
    · next hroot =>
      obtain ⟨y', h1, _⟩ := Option.bind_eq_some_iff.1 hb2
      have h2 := (List.of_mem_zip (mem_of_lookup _ h1)).1
      obtain ⟨h3, h4⟩ := indexNames_base h2 (List.of_mem_zip hm).1
      subst h3
      obtain rfl := one_summary ok.apart hp hr
      obtain rfl := one_location ok hr hl' hl h4 ((unnumbered h2).trans (unnumbered (List.of_mem_zip hm).1).symm)
      rw [ht] at ht'
      obtain rfl := List.mem_singleton.1 ht'
      exact inner b hb2
    · cases hb2
  · refine findSome_unique (fun l' hl' b hb => ?_) ⟨l, hl, ?_⟩
    · obtain ⟨t', ht', hb2'⟩ := findSome_mem hb
      have hb2 : (if (t'.root == l'.root) = true then
          (((h.indexPath r l'.root l'.path).subscripts.zip t'.path.subscripts).lookup x).bind
            (contentIn (evalAll σ v input)) else none) = some b := hb2'
      split at hb2
      · next hroot =>
        rw [ht] at ht'
        obtain rfl := List.mem_singleton.1 ht'
        obtain ⟨y', h1, _⟩ := Option.bind_eq_some_iff.1 hb2
        have h2 := (List.of_mem_zip (mem_of_lookup _ h1)).1
        obtain rfl := one_location ok hr hl' hl ((beq_iff_eq.1 hroot).symm.trans root.symm)
          ((unnumbered h2).trans (unnumbered (List.of_mem_zip hm).1).symm)
        exact inner b hb2
      · cases hb2
    · show (incomingTargets input v r).findSome? _ = _
      rw [ht, List.findSome?_cons, ite_eq_left (beq_iff_eq.2 root.symm), found]

end SavedPaths
end StateProof
end Kernel
