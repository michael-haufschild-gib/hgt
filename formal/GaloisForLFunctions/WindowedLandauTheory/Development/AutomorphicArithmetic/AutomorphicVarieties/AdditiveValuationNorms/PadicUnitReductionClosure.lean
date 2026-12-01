import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicCongruenceDepth
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicUnitReductionSection
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! Closed subgroups of p-adic units are determined by their images
under all finite reductions. -/

open UpperTheory.V.FW

namespace UpperTheory.V.PropA

variable {l : ℕ} [Fact l.Prime]

theorem exists_redU_ker_subset {S : Set ℤ_[l]ˣ} (hS : S ∈ nhds (1 : ℤ_[l]ˣ)) :
    ∃ a, ((redU l a).ker : Set ℤ_[l]ˣ) ⊆ S := by
  have h := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hS
  simp only [Units.val_one] at h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hl)
  refine ⟨a, fun u hu => ?_⟩
  have hdiv : (l : ℤ_[l]) ^ a ∣ (u : ℤ_[l]) - 1 := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p]
    simpa using (mem_ker_redU_iff a u).mp hu
  have hnorm : ‖(u : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-a : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (p := l) _ a).mpr
      (Ideal.mem_span_singleton.mpr hdiv)
  have hm : (u : ℤ_[l]) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine hnorm.trans_lt ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  obtain ⟨v, hv, he⟩ := hb hm
  rwa [← Units.val_injective he]

theorem mem_closed_subgroup_of_redU {H : Subgroup ℤ_[l]ˣ} (hH : IsClosed (H : Set ℤ_[l]ˣ))
    {u : ℤ_[l]ˣ} (hu : ∀ b, ∃ v ∈ H, redU l b v = redU l b u) : u ∈ H := by
  change u ∈ (H : Set ℤ_[l]ˣ)
  rw [← hH.closure_eq, mem_closure_iff_nhds]
  intro S hS
  have h : (fun x => u * x) ⁻¹' S ∈ nhds (1 : ℤ_[l]ˣ) := by
    have hc : Continuous (fun x : ℤ_[l]ˣ => u * x) := continuous_const.mul continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [mul_one] using hS
  obtain ⟨b, hb⟩ := exists_redU_ker_subset h
  obtain ⟨v, hv, he⟩ := hu b
  have hker : u⁻¹ * v ∈ (redU l b).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  refine ⟨v, ?_, hv⟩
  have hmem : u * (u⁻¹ * v) ∈ S := hb hker
  rwa [mul_inv_cancel_left] at hmem

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.mem_closed_subgroup_of_redU
