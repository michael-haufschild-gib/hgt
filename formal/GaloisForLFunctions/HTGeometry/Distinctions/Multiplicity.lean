import GaloisForLFunctions.HTGeometry.Distinctions.MinimumCover

/-!
# Factorial multiplicities of a visible support

If a finite possible support of a first distinction has size 2d,
the minimum number of moves is d. There are d! minimum covers,
d! involutions and (d!)² internal realizations. The source outside
the support may be infinite.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X}

def splitSupport (f : X → Y) (s : Set X) (o : X) :
    Left f s o ⊕ Right f s o ≃ s := by
  let k : Left f s o ⊕ Right f s o → s :=
    Sum.elim (fun x => ⟨x.val,x.property.1⟩) (fun x => ⟨x.val,x.property.1⟩)
  refine Equiv.ofBijective k ⟨?_,?_⟩
  · rintro (x|x) (y|y) e <;> have eq : x.val = y.val := congrArg (fun z : s => z.val) e
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (y.property.2 ((congrArg f eq.symm).trans x.property.2)).elim
    · exact (x.property.2 ((congrArg f eq).trans y.property.2)).elim
    exact congrArg Sum.inr (Subtype.ext eq)
  intro x
  by_cases p : f x.val = f o
  · exact ⟨.inl ⟨x.val,x.property,p⟩,rfl⟩
  exact ⟨.inr ⟨x.val,x.property,p⟩,rfl⟩

namespace First

variable (h : First f) [Finite s]
include h

theorem finite_possible (o : X) :
    Possible f s ↔ Nat.card (Left f s o) = Nat.card (Right f s o) :=
  (h.possible o).trans Finite.card_eq.symm

theorem even_size (o : X) (p : Possible f s) : s.ncard = 2 * Nat.card (Left f s o) := by
  have e := Nat.card_congr (splitSupport f s o)
  rw [Nat.card_sum,Nat.card_coe_set_eq,← (h.finite_possible o).mp p,← two_mul] at e
  exact e.symm

theorem size_assembly (A : Assembly f s) : s.ncard = 2 * Nat.card A.val := by
  obtain ⟨o,_,_⟩ := detected.mp h.1
  have p := h.assembles.mpr ⟨A⟩
  have eq := Nat.le_antisymm ((h.joint_iff_cost o A.property.2 p).mp A.property.1)
    (h.cost_bounds o A.property.2).1
  rw [eq]
  exact h.even_size o p

theorem history_size (p : Possible f s) :
    Nat.card (Assembly f s) = (s.ncard / 2).factorial := by
  obtain ⟨o,_,_⟩ := detected.mp h.1
  let u := ((h.possible o).mp p).some
  let k : Pairing f s o ≃ Equiv.Perm (Left f s o) :=
    Equiv.equivCongr (Equiv.refl _) u.symm
  rw [Nat.card_congr (h.pairings s o),Nat.card_congr k,Nat.card_perm,h.even_size o p,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem reversal_size (p : Possible f s) :
    Nat.card (Reversals f s) = (s.ncard / 2).factorial := by
  rw [Nat.card_congr (h.decompose s),h.history_size p]

theorem full_size (p : Possible f s) :
    Nat.card (Actual f s) = (s.ncard / 2).factorial ^ 2 := by
  obtain ⟨o,_,_⟩ := detected.mp h.1
  rw [Nat.card_congr (h.full s o),Nat.card_prod,h.history_size p,pow_two]

theorem attained_cost (p : Possible f s) :
    (∃ A : Set (Move f), extent A = s ∧ A.ncard = s.ncard / 2) ∧
      ∀ A : Set (Move f), extent A = s →
        s.ncard / 2 ≤ A.ncard ∧ (A ∈ joint f ↔ A.ncard = s.ncard / 2) := by
  obtain ⟨B⟩ := h.assembles.mp p
  have e : B.val.ncard = s.ncard / 2 := by
    rw [h.size_assembly B,Nat.mul_div_cancel_left _ (by decide : 0 < 2),Nat.card_coe_set_eq]
  refine ⟨⟨_,B.property.2,e⟩,fun A r => ?_⟩
  have k := ((h.optimal B.property.2).mp B.property.1).2 A r
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,e] at k
  refine ⟨k,?_,?_⟩
  · intro g
    exact le_antisymm (by
      have l := ((h.optimal r).mp g).2 _ B.property.2
      rwa [Nat.card_coe_set_eq,Nat.card_coe_set_eq,e] at l) k
  intro g
  apply (h.optimal r).mpr
  refine ⟨p,fun C q => ?_⟩
  have l := ((h.optimal B.property.2).mp B.property.1).2 _ q
  rwa [Nat.card_coe_set_eq (s := B.val),e,← g,← Nat.card_coe_set_eq] at l

end First

#print axioms First.finite_possible
#print axioms First.size_assembly
#print axioms First.history_size
#print axioms First.reversal_size
#print axioms First.full_size
#print axioms First.attained_cost

end GaloisForLFunctions.HTGeometry.Distinctions
