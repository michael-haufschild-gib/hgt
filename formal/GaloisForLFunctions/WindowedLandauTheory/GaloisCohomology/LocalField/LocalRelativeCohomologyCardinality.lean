import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CyclicLocalUnitCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalGaloisSolvability
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalIntermediateFields
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness
import Mathlib.LinearAlgebra.Quotient.Card

/-! Solvable induction and inflation–restriction bound the order of relative second cohomology by the degree. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField

universe u

private theorem natCard_groupCohomology_two_galUnits_dvd_in_tower
    (K E L : Type u) [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [Normal K E] [FiniteDimensional K L] [IsGalois K L]
    (hLE : Nat.card (groupCohomology (galUnits E L) 2) ∣ Module.finrank E L)
    (hEK : Nat.card (groupCohomology (galUnits K E) 2) ∣ Module.finrank K E) :
    Nat.card (groupCohomology (galUnits K L) 2) ∣ Module.finrank K L := by
  let res := (unitsRes K E L 2).hom
  let infl := (unitsInfl K E L 2).hom
  have hcard : Nat.card (groupCohomology (galUnits K L) 2) =
      Nat.card (LinearMap.range res) * Nat.card (LinearMap.ker res) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker res),
      Nat.card_congr (LinearMap.quotKerEquivRange res).toEquiv, mul_comm]
  have hker : Nat.card (LinearMap.ker res) = Nat.card (groupCohomology (galUnits K E) 2) := by
    rw [← range_unitsInfl_two_eq_ker_unitsRes K E L]
    exact (Nat.card_congr (LinearEquiv.ofInjective infl (unitsInfl_two_injective K E L)).toEquiv).symm
  have hrange : Nat.card (LinearMap.range res) ∣ Nat.card (groupCohomology (galUnits E L) 2) :=
    AddSubgroup.card_addSubgroup_dvd_card (LinearMap.range res).toAddSubgroup
  rw [hcard, hker, ← Module.finrank_mul_finrank K E L, mul_comm (Module.finrank K E)]
  exact Nat.mul_dvd_mul (hrange.trans hLE) hEK

section Solvable

theorem exists_normal_ne_bot_ne_top_of_not_isCyclic {G : Type*} [Group G] [IsSolvable G]
    (h : ¬IsCyclic G) : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_contra hN
  push Not at hN
  have : Nontrivial G := by
    by_contra ht
    rw [not_nontrivial_iff_subsingleton] at ht
    exact h inferInstance
  have : IsSimpleGroup G :=
    { eq_bot_or_eq_top_of_normal := fun N hN' => by
        by_cases hb : N = ⊥
        · exact Or.inl hb
        · exact Or.inr (hN N hN' hb) }
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := G)).2 inferInstance
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact h IsSimpleGroup.isCyclic

end Solvable

section Bound

theorem natCard_groupCohomology_two_galUnits_dvd_of_finrank (n : ℕ) :
    ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K]
      [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L],
      Module.finrank K L = n → Nat.card (groupCohomology (galUnits K L) 2) ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ hn
  subst hn
  by_cases hcyc : IsCyclic Gal(L/K)
  · exact (natCard_groupCohomology_two_galUnits_of_isCyclic K L).dvd
  have := GroundTheory.LocalField.isSolvable_algEquiv K L
  obtain ⟨N, hN, hbot, htop⟩ := exists_normal_ne_bot_ne_top_of_not_isCyclic hcyc
  have hpos : 0 < Module.finrank K (fixedField N) := Module.finrank_pos
  have hLE : Module.finrank (fixedField N) L = Nat.card N := finrank_fixedField_eq_card N
  have hmul := Module.finrank_mul_finrank K (fixedField N) L
  have hcardG : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hNlt : Nat.card N < Module.finrank K L := by
    rw [← hcardG]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group N)
      fun h => htop ((Subgroup.card_eq_iff_eq_top N).1 h)
  have hN1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hbot
  apply natCard_groupCohomology_two_galUnits_dvd_in_tower K (fixedField N) L
  · exact ih _ (by rw [hLE]; exact hNlt) (fixedField N) L rfl
  · refine ih _ ?_ K (fixedField N) rfl
    rw [← hmul, hLE]
    exact lt_mul_right hpos hN1

end Bound

section Main

variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem natCard_groupCohomology_two_galUnits_dvd :
    Nat.card (groupCohomology (galUnits K L) 2) ∣ Module.finrank K L :=
  natCard_groupCohomology_two_galUnits_dvd_of_finrank _ K L rfl

theorem finite_groupCohomology_two_galUnits :
    Finite (groupCohomology (galUnits K L) 2) :=
  Nat.finite_of_card_ne_zero fun h =>
    Module.finrank_pos.ne' (Nat.eq_zero_of_zero_dvd (h ▸ natCard_groupCohomology_two_galUnits_dvd))

end Main

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd
