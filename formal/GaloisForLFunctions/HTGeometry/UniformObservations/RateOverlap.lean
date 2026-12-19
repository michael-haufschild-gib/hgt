import GaloisForLFunctions.HTGeometry.UniformObservations.Coordinates
import GaloisForLFunctions.HTGeometry.UniformObservations.Frequencies

/-!
# Coordinate compatibility is independence of the two clocks

The rational spaces of the two endpoint clocks add to that of the
rectangle. Their intersection is the whole clock space at the size
of the common divisor. The prescribed coordinates coexist in an exact
observation family iff this intersection vanishes.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem rates_finite : Module.Finite ℚ (rates X) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

theorem rate_image :
    Set.range (atomicRate (X := X)) =
      (fun p : ℕ => Real.log p) '' ((Fintype.card X).primeFactors : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val.width,Nat.mem_primeFactors.mpr
      ⟨p.val.atom_iff.mp p.property,p.val.uniform.dvd_card,Fintype.card_ne_zero⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q,hq⟩ := Shape.cut_exists d
    exact ⟨⟨q,q.atom_iff.mpr (hq.symm ▸ pr)⟩,by rw [atomicRate,hq]⟩

theorem rates_mono (d : Fintype.card X ∣ Fintype.card Y) : rates X ≤ rates Y := by
  rw [rates,rates,rate_image,rate_image]
  exact Submodule.span_mono (Set.image_mono (Nat.primeFactors_mono d Fintype.card_ne_zero))

theorem rates_product : rates (X × Y) = rates X ⊔ rates Y := by
  simp only [rates,rate_image,Fintype.card_prod,
    Nat.primeFactors_mul Fintype.card_ne_zero Fintype.card_ne_zero,Finset.coe_union,
    Set.image_union,Submodule.span_union]

theorem rank_balance :
    Module.finrank ℚ (rates (X × Y)) + Module.finrank ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) =
      Module.finrank ℚ (rates X) + Module.finrank ℚ (rates Y) := by
  haveI := rates_finite X
  haveI := rates_finite Y
  rw [rates_product,Submodule.finrank_sup_add_finrank_inf_eq]

theorem rank_overlap :
    Module.finrank ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) =
      ((Fintype.card X).gcd (Fintype.card Y)).primeFactors.card := by
  apply Nat.add_left_cancel (n := Module.finrank ℚ (rates (X × Y)))
  rw [rank_balance,rates_rank,rates_rank,rates_rank,atom_count,atom_count,atom_count,
    Fintype.card_prod,Nat.primeFactors_mul Fintype.card_ne_zero Fintype.card_ne_zero,
    Nat.primeFactors_gcd Fintype.card_ne_zero Fintype.card_ne_zero,card_union_add_card_inter]

theorem overlap_finite : Module.Finite ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) := by
  haveI := rates_finite X
  have le : rates X ⊓ rates Y ≤ rates X := inf_le_left
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

/-- Equality of actual rational subspaces in the same real line. -/
theorem rates_common (Z : Type*) [Fintype Z] [Nonempty Z]
    (size : Fintype.card Z = (Fintype.card X).gcd (Fintype.card Y)) :
    rates X ⊓ rates Y = rates Z := by
  haveI := overlap_finite X Y
  symm
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (rates_mono Z X ?_) (rates_mono Z Y ?_)) ?_
  · rw [size]
    exact Nat.gcd_dvd_left _ _
  · rw [size]
    exact Nat.gcd_dvd_right _ _
  · rw [rates_rank,atom_count,size,rank_overlap]

theorem joint_iff_disjoint :
    JointCoordinates X Y ↔ Disjoint (rates X) (rates Y) := by
  haveI := overlap_finite X Y
  have nz : (Fintype.card X).gcd (Fintype.card Y) ≠ 0 :=
    Nat.gcd_ne_zero_left Fintype.card_ne_zero
  rw [jointCoordinates_iff,Nat.coprime_iff_gcd_eq_one,disjoint_iff,
    ← Submodule.finrank_eq_zero,rank_overlap,Finset.card_eq_zero,
    Nat.primeFactors_eq_empty,or_iff_right nz]

theorem joint_iff_additive_rank :
    JointCoordinates X Y ↔ Module.finrank ℚ (rates (X × Y)) =
      Module.finrank ℚ (rates X) + Module.finrank ℚ (rates Y) := by
  haveI := overlap_finite X Y
  rw [joint_iff_disjoint,disjoint_iff,← Submodule.finrank_eq_zero,← rank_balance]
  omega

#print axioms rates_product
#print axioms rank_balance
#print axioms rank_overlap
#print axioms rates_common
#print axioms joint_iff_disjoint
#print axioms joint_iff_additive_rank

end GaloisForLFunctions.HTGeometry.UniformObservations
