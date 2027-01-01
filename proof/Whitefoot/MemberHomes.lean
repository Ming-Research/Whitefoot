module

public import Whitefoot.CalleeSteps
public import Whitefoot.ConcurrencyProof.SoloNames

/-!
# Whose bindings a member's statements read (PAR-1, PAR-2)

A frame of a member reads the bindings declared outside the member in the
activations its launch resolved their names to. Each is of an origin at or
above the frame's own (`CalleeRows.Seated`), and no context lies between,
since the activation is one of the strand's or of a strand that waits for it
(`homesAbove`). So is the activation whose statement the frame stands at. No
step has to read a binding for this: it holds where the frame stands.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.MemberHomes

open Lineage CalleeRows StrandOrigins

variable {c : Started SiteCode} {env : Env} {ty : SourceTyping} {r b : Machine SourcePt} {y : StrandId}
  {x : Strand SourcePt} {g : Frame SourcePt} {fs : Frames} {a : ActId}

/-- The activations a frame's statement reads bindings in. -/
def Reads (g : Frame SourcePt) (a : ActId) : Prop :=
  a = g.act ∨ a = g.readAct ∨ ∃ name, a = homeIn g.point.inside g.act name

/-- A name a frame's statement reads is a binding of one of them. -/
theorem binding_reads (g : Frame SourcePt) (name : String) :
    ∃ a, memberBinding g name = Place.binding a name ∧ Reads g a := by
  unfold memberBinding
  split
  · rename_i act call
    have called : g.point.callAct? = some act := by
      simp only [SourcePt.callAct?, call]
    exact ⟨act, rfl, .inr (.inl
      (congrArg (fun z => Option.getD z ((g.point.inside.map (·.base)).getD g.act)) called).symm)⟩
  · rename_i w call
    have inside : g.point.inside = some w := by
      simp only [SourcePt.inside, call]
    exact ⟨_, rfl, .inr (.inr ⟨name, (congrArg (homeIn · g.act name) inside).symm⟩)⟩
  · exact ⟨_, rfl, .inl rfl⟩

/-- Each of them is on the strand's side of each context. The climb goes from
a strand to the one that waits for it. -/
private theorem side (state : Ordinary.State r b) (every : Everyone b) (inv : FrameStep.Inv b)
    (aligned : Aligned b.members c b) :
    ∀ (n : Nat) (x : Strand SourcePt) (g : Frame SourcePt) (fs : Frames), x.id.length < n →
      b.strand? x.id = some x → x.completed = false → x.frames = g :: fs →
      ∀ a, Reads g a → Ordinary.Same r x.id a.1 := by
  intro n
  induction n with
  | zero => intro x _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro x g fs bound look active frames a reads
    have mem := List.mem_of_find?_eq_some look
    have ok := state.strands x mem
    have held : ∀ f ∈ x.frames, Ordinary.Same r x.id f.act.1 := by
      intro f hf
      have frame := ok.frames f hf
      rw [frame.act]
      exact frame.same
    obtain ⟨p, wait, stack, _⟩ := aligned _ _ look
    have climb : ∀ h, p = some h → ∀ a, Reads h a → Ordinary.Same r x.id a.1 := by
      intro h parent a reads
      have member : x.member = true := by
        cases flag : x.member with
        | true => rfl
        | false => cases (wait.1 flag).symm.trans parent
      obtain ⟨_, z, h', rest, ids, cells, next, get, live, _, head, same, joining, child⟩ := wait.2 member active
      obtain rfl := Option.some.inj (parent.symm.trans same)
      obtain ⟨par, hpar, over⟩ := state.parent x mem active member
      obtain ⟨_, _, _, mode, listed⟩ := over.waiting
      have memZ := List.mem_of_find?_eq_some get
      have idZ : z.id = x.starter := foundId get
      have getZ : b.strand? z.id = some z := by rw [idZ]; exact get
      have getPar := state.index.lookup par hpar
      obtain ⟨i, eq⟩ := ((state.strands par hpar).joining _ _ _ mode).1 _ listed
      obtain ⟨j, eq'⟩ := ((state.strands z memZ).joining _ _ _ joining).1 _ child
      have origin : par.origin = z.origin := (List.append_inj' (eq.symm.trans eq') rfl).1
      have own : ∀ t : Strand SourcePt, b.strand? t.id = some t → Owner b t.id t.origin := by
        intro t at_
        have h := (every _ _ at_).origin inv at_
        unfold Machine.originOf at h
        rw [at_] at h
        exact h
      have one : par.id = z.id := (own par getPar).unique (by rw [origin]; exact own z getZ) ⟨par, getPar⟩ ⟨z, getZ⟩
      have less := over.shorter
      have up := over.same
      rw [one] at less up
      exact up.trans (ih z _ rest (by omega) getZ live head a reads)
    have homes := stack.homes
    have seats := stack.seats
    rw [frames] at homes seats
    rcases reads with rfl | rfl | ⟨name, rfl⟩
    · exact held g (by rw [frames]; exact List.mem_cons_self)
    · rcases seats.2.1 with ⟨f, hf, eq⟩ | ⟨h, parent, eq⟩
      · rw [← eq]
        exact held f (by rw [frames]; exact hf)
      · exact climb h parent _ (.inr (.inl eq.symm))
    · rcases homes.resolve name with ⟨f, hf, eq⟩ | ⟨h, parent, eq⟩
      · rw [← eq]
        exact held f (by rw [frames]; exact hf)
      · exact climb h parent _ (.inr (.inr ⟨name, eq.symm⟩))

/-- Where a strand stands, each activation its statement reads bindings in is of
an origin at or above the one the strand runs in, on its side of each context. -/
theorem homesAbove (state : Ordinary.State r b) (every : Everyone b) (inv : FrameStep.Inv b)
    (aligned : Aligned b.members c b) (look : b.strand? y = some x) (frames : x.frames = g :: fs)
    (reads : Reads g a) : a.1 <+: b.originOf y ∧ Ordinary.Same r y a.1 := by
  have id : x.id = y := foundId look
  have active : x.completed = false := by
    cases over : x.completed with
    | false => rfl
    | true =>
      have none_ := (every y x look).done over
      rw [heldOf, frames] at none_
      exact absurd none_ (by simp)
  constructor
  · obtain ⟨_, _, stack, _⟩ := aligned _ _ look
    have seats := stack.seats
    rw [frames] at seats
    have at_ : b.originOf y = g.origin := by
      unfold Machine.originOf
      rw [look]
      show x.origin = g.origin
      rw [Strand.origin, frames]
    rw [at_]
    rcases reads with rfl | rfl | ⟨name, rfl⟩
    · rw [seats.1.act]
      exact List.prefix_refl _
    · exact seats.1.read
    · exact seats.1.home name
  · have h := side state every inv aligned _ x g fs (Nat.lt_succ_self _) (by rw [id]; exact look) active frames
      a reads
    rwa [id] at h

/-- The frames of a strand that runs alone stay aligned. -/
theorem alignedAlone {env' : Env} (inputs : Inputs c ty) (reach : Reaches c env' (Machine.start c) r)
    (path : StepsAlone c env.solo y (fun _ => True) r b) : Known b ∧ Aligned b.members c b := by
  have start : Ready b.members c r :=
    reaches_invariant (c := c) (env := env') (m₀ := Machine.start c) (Ready b.members c) inputs.ready
      (fun _ _ _ _ h step => h.step inputs step) reach
  have last : Ready b.members c b := by
    have all : ∀ {u v : Machine SourcePt} {ms : CalleeRows.Ledger}, StepsAlone c env.solo y (fun _ => True) u v →
        Ready ms c u → Ready ms c v := by
      intro u v ms path
      induction path with
      | refl => exact id
      | step _ _ _ _ first _ ih => exact fun h => ih (h.step (env := env.solo) (src := .strand y) inputs first)
    exact all path start
  exact ⟨last.1, last.2 (Future.refl b)⟩

#print axioms homesAbove
#print axioms alignedAlone

end Kernel.MemberHomes
