import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.GaussianTwoSided
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.LayerCeilings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CubicMass

/-!
# Exact horizons of Gaussian fits of spread 1, 2 and 3

For Gaussian couplings the sums Σ|u|, Σu², Σ|u|³ are extensive, so the layer
fits give unitaries of spread 0, 2, 3 within 1/5 of U_t = e^{-itH} while
K t, K t², K t³ are small. With the two-sided floor this pins the horizon:
almost surely, for all large K and R = 1, 2, 3,

  K t^R ≤ c ⇒ some unitary of spread R is within 1/5 of U_t,
  K t^R ≥ C ⇒ no unitary of spread R is within 2/5 of U_t up to a phase.

Spread 0 and spread 1 share the horizon t ≍ 1/K.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open NonFolding UntouchedSites LocalPatches
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {n : ℕ}

/-- **Gaussian fits of spread 0, 2 and 3.** There is c > 0 such that almost
surely, for all large chains of K = n+2 sites and t ≥ 0: if K t ≤ c a unitary
of spread 0, if K t² ≤ c one of spread 2, and if K t³ ≤ c one of spread 3 is
within 1/5 of exp(-itH). -/
theorem gaussian_layer_ceilings : ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw,
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, 0 ≤ t →
      ((((n:ℝ)+2)*t ≤ c → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 0 V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5) ∧
        (((n:ℝ)+2)*t^2 ≤ c → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 2 V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5) ∧
        (((n:ℝ)+2)*t^3 ≤ c → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 3 V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5)) := by
  obtain ⟨B₁,hB₁,h₁⟩ := gaussian_power_mass 1
  obtain ⟨B₂,hB₂,h₂⟩ := gaussian_power_mass 2
  obtain ⟨B₃,hB₃,h₃⟩ := gaussian_power_mass 3
  obtain ⟨D,hD⟩ : ∃ D : ℝ, D=5*(B₁+42*B₂+264600*B₃) := ⟨_,rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have k₁ : B₁*(1/D) ≤ 1/5 := by
    rw [mul_one_div,div_le_iff₀ hD0,hD]
    linarith only [hB₂,hB₃]
  have k₂ : 42*(B₂*(1/D)) ≤ 1/5 := by
    rw [mul_one_div,←mul_div_assoc,div_le_iff₀ hD0,hD]
    linarith only [hB₁,hB₃]
  have k₃ : 264600*(B₃*(1/D)) ≤ 1/5 := by
    rw [mul_one_div,←mul_div_assoc,div_le_iff₀ hD0,hD]
    linarith only [hB₁,hB₂]
  refine ⟨1/D,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with ω hω₁ hω₂ hω₃
  filter_upwards [hω₁,hω₂,hω₃] with n hn₁ hn₂ hn₃
  intro t ht
  have hK : ((n+2:ℕ):ℝ)=(n:ℝ)+2 := by push_cast; ring
  rw [hK] at hn₁ hn₂ hn₃
  have hs₁ : ∑ l, |pathPauliDisorderShell ω n l| ≤ B₁*((n:ℝ)+2) := by
    simpa only [pow_one] using hn₁
  have hs₂ : ‖pathPauliDisorderShell ω n‖^2 ≤ B₂*((n:ℝ)+2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs] using hn₂
  refine ⟨fun hc => ⟨_,unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t,
      fieldTerms_spread _ t,fit_field _ ht hB₁.le hs₁ hc k₁⟩,
    fun hc => ⟨_,mul_mem (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t)
        (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t),
      ((pairTerms_spread _ t).mul (crossTerms_spread _ t)).mono' le_rfl,fit_lie _ ht hB₂.le hs₂ hc k₂⟩,
    fun hc => ⟨_,mul_mem (mul_mem (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) (t/2))
        (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t))
        (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) (t/2)),
      (((pairTerms_spread _ (t/2)).mul (crossTerms_spread _ t)).mul
        (pairTerms_spread _ (t/2))).mono' le_rfl,
      fit_strang _ ht hB₃.le hn₃ hc k₃⟩⟩

/-- **Exact horizons for spread 1, 2, 3.** There are 0 < c ≤ C such that
almost surely, for all large chains of K = n+2 sites, R = r+1 ∈ {1,2,3} and
0 < t ≤ t_r: if K t^R ≤ c some unitary of spread R is within 1/5 of exp(-itH),
and if C ≤ n t^R no unitary of spread R is within 2/5 of it up to a phase. -/
theorem gaussian_exact_horizons : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw,
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, r ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ twoTime r →
      ((((n:ℝ)+2)*t^(r+1) ≤ c → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread (r+1) V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5) ∧
        (C ≤ (n:ℝ)*t^(r+1) → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → HasSpread (r+1) V →
          ∀ z : ℂ, ‖z‖=1 →
            2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖)) := by
  obtain ⟨c,hc,hceil⟩ := gaussian_layer_ceilings
  obtain ⟨c₀,hc₀,hf₀⟩ := gaussian_two_sided_floor 0
  obtain ⟨c₁,hc₁,hf₁⟩ := gaussian_two_sided_floor 1
  obtain ⟨c₂,hc₂,hf₂⟩ := gaussian_two_sided_floor 2
  refine ⟨c,max c₀ (max c₁ c₂),hc,lt_max_of_lt_left hc₀,?_⟩
  filter_upwards [hceil,hf₀,hf₁,hf₂] with ω hω h₀ h₁ h₂
  filter_upwards [hω,h₀,h₁,h₂] with n hn hn₀ hn₁ hn₂
  intro r hr t ht ht₀
  obtain ⟨k0,k2,k3⟩ := hn t ht.le
  interval_cases r
  · refine ⟨fun hct => ?_,fun hC => hn₀ t ht ht₀ ((le_max_left _ _).trans hC)⟩
    obtain ⟨V,hV,hs,hd⟩ := k0 (by simpa using hct)
    exact ⟨V,hV,hs.mono' (by norm_num),hd⟩
  · exact ⟨k2,fun hC => hn₁ t ht ht₀ (((le_max_left _ _).trans (le_max_right _ _)).trans hC)⟩
  · exact ⟨k3,fun hC => hn₂ t ht ht₀ (((le_max_right _ _).trans (le_max_right _ _)).trans hC)⟩

/-- **Spread 0 has the same horizon.** Almost surely, for all large K and
0 < t ≤ t_0: if K t ≤ c a product of single-site unitaries is within 1/5 of
exp(-itH), and if C ≤ n t none is within 2/5 of it up to a phase. -/
theorem gaussian_product_horizon : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᵐ ω ∂pathPauliDisorderLaw,
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, 0 < t → t ≤ spreadTime 0 →
      ((((n:ℝ)+2)*t ≤ c → ∃ V : Reg (n+2), V ∈ unitary (Reg (n+2)) ∧ HasSpread 0 V ∧
          ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-V‖ ≤ 1/5) ∧
        (C ≤ (n:ℝ)*t → ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → HasSpread 0 V →
          ∀ z : ℂ, ‖z‖=1 →
            2/5 < ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖)) := by
  obtain ⟨c,hc,hceil⟩ := gaussian_layer_ceilings
  obtain ⟨C,hC,hf⟩ := gaussian_spread_floor 0
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hceil,hf] with ω hω h₀
  filter_upwards [hω,h₀] with n hn hn₀
  intro t ht ht₀
  exact ⟨(hn t ht.le).1,fun hCt => hn₀ t ht ht₀ (by simpa using hCt)⟩

#print axioms gaussian_layer_ceilings
#print axioms gaussian_exact_horizons
#print axioms gaussian_product_horizon
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
