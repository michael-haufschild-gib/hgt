import GaloisForLFunctions.HTGeometry.UniformObservations.BinaryTrials

/-!
# When changing setting twice is the same as changing once

Alternatives at one setting are mutually exclusive. Between any two
different settings each alternative excludes a unique alternative.
This determines a reversible change of setting. It need not respect
routes. The missing triangle law is exactly the absence of a claw.

Such settings need not be given. They exist on every connected graph
satisfying the three local conditions. Either recovered role works.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E I : Type*} {N : Set (Set E)} {c : E → I} {x y z : E}

def Across (N : Set (Set E)) (c : E → I) (x y : E) : Prop :=
  x = y ∨ c x ≠ c y ∧ Touch N x y

/-- One alternative at each other setting blocks a given alternative. -/
def Settings (N : Set (Set E)) (c : E → I) : Prop :=
  (∀ x y, c x = c y → Touch N x y) ∧
  ∀ x i, ∃! y, c y = i ∧ Across N c x y

theorem Across.flip (p : Across N c x y) : Across N c y x := by
  rcases p with e|⟨ne,t⟩
  · exact .inl e.symm
  · exact .inr ⟨ne.symm,t.flip⟩

theorem Across.touch (p : Across N c x y) : Touch N x y :=
  p.elim Or.inl And.right

namespace Settings

variable (h : Settings N c)

def send (x : E) (i : I) := (h.2 x i).choose

theorem setting (x : E) (i : I) : c (h.send x i) = i := (h.2 x i).choose_spec.1.1

theorem moves (x : E) (i : I) : Across N c x (h.send x i) := (h.2 x i).choose_spec.1.2

theorem unique {i : I} (a : c y = i) (p : Across N c x y) : y = h.send x i :=
  (h.2 x i).choose_spec.2 y ⟨a,p⟩

theorem stay (x : E) : h.send x (c x) = x := (h.unique rfl (.inl rfl)).symm

theorem undo (x : E) (i : I) : h.send (h.send x i) (c x) = x :=
  (h.unique rfl (h.moves _ _).flip).symm

include h in
theorem same (u : Across N c x y) (v : Across N c x z) (e : c y = c z) : y = z :=
  (h.unique e u).trans (h.unique rfl v).symm

include h in
theorem chain (k : NoClaw N) (a : Across N c x y) (b : Across N c y z) : Across N c x z := by
  rcases a with rfl|⟨l,u⟩
  · exact b
  rcases b with rfl|⟨r,v⟩
  · exact .inr ⟨l,u⟩
  have xy : Across N c x y := .inr ⟨l,u⟩
  have yz : Across N c y z := .inr ⟨r,v⟩
  by_cases e : c x = c z
  · exact .inl (h.same xy.flip yz e)
  refine .inr ⟨e,?_⟩
  by_contra xz
  let w := h.send x (c z)
  let q := h.send w (c y)
  have qw : Across N c q w := (h.moves _ _).flip
  have qy : c q = c y := h.setting _ _
  have ne : q ≠ y := by
    intro f
    rw [f] at qw
    have wz : w = z := h.same qw yz (h.setting _ _)
    exact xz (wz ▸ (show Touch N x w from (h.moves _ _).touch))
  have xq : ¬ Touch N x q := fun t =>
    ne (h.same (.inr ⟨fun p => l (p.trans qy),t⟩) xy qy)
  have zq : ¬ Touch N z q := fun t =>
    ne (h.same (.inr ⟨fun p => r (p.trans qy).symm,t⟩) yz.flip qy)
  exact (k u.flip v (h.1 _ _ qy.symm)).elim xz (fun p => p.elim zq xq)

theorem route_iff : (∀ x i j, h.send (h.send x i) j = h.send x j) ↔ NoClaw N := by
  constructor
  · intro p
    have eqv : Equivalence (Across N c) := by
      refine ⟨fun _ => .inl rfl,fun a => a.flip,?_⟩
      intro x y z u v
      have e : z = h.send x (c z) :=
        (h.unique rfl v).trans ((congrArg (fun a => h.send a (c z))
          (h.unique rfl u)).trans (p x (c y) (c z)))
      exact e.symm ▸ h.moves x (c z)
    have cover (x y) : Touch N x y ↔ c x = c y ∨ Across N c x y := by
      refine ⟨fun t => ?_,fun q => q.elim (h.1 _ _) Across.touch⟩
      by_cases e : c x = c y
      · exact .inl e
      exact .inr (.inr ⟨e,t⟩)
    let s : Roles N := ⟨Setoid.ker c,⟨_,eqv⟩,cover,
      fun _ _ e p => p.elim id (fun a => (a.1 e).elim)⟩
    exact s.noClaw
  · intro k x i j
    exact h.unique (h.setting _ _) (h.chain k (h.moves _ _) (h.moves _ _))

end Settings

namespace Binary.Responds

variable {m : E → E → E} (h : Responds N m)

theorem across_iff : Across N h.roles.row x y ↔ h.roles.right x y := by
  rw [Across,Roles.row,Roles.row,ne_eq,Quotient.eq,h.roles.cover]
  constructor
  · rintro (rfl|⟨n,t⟩)
    · exact h.roles.right.iseqv.refl _
    exact t.resolve_left n
  · intro t
    by_cases e : h.roles.left x y
    · exact .inl (h.roles.separate e t)
    exact .inr ⟨e,.inr t⟩

theorem settings : Settings N h.roles.row := by
  refine ⟨fun x y e => (h.roles.touch _ _).mpr (.inl e),?_⟩
  intro x i
  obtain ⟨y,rfl⟩ := h.roles.row_onto i
  refine ⟨m y x,⟨(Quotient.sound (h.incident y x).1).symm,h.across_iff.mpr
    (h.incident y x).2⟩,?_⟩
  rintro z ⟨a,b⟩
  exact (h.output_iff.mpr ⟨Quotient.exact a.symm,h.across_iff.mp b⟩).symm

theorem send_eq (x y : E) : h.settings.send x (h.roles.row y) = m y x :=
  (h.settings.unique (Quotient.sound (h.incident y x).1).symm
    (h.across_iff.mpr (h.incident y x).2)).symm

end Binary.Responds

#print axioms Settings.undo
#print axioms Settings.route_iff
#print axioms Binary.Responds.settings
#print axioms Binary.Responds.send_eq

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
