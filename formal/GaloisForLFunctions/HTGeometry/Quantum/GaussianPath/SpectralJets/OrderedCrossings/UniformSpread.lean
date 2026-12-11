import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.GaussianSpread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.ChargeOscillation

/-! # A common probability bound over all balanced ordered spectral charges -/

open Finset MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- All balanced ℓ¹-unit charges escape every translated slab with a single
explicit probability lower bound. The entire witnessing event stays inside
the unit coupling box. -/
theorem uniform_gaussian_spread (n : ℕ) (c : Fin (2^(n+2))→ℝ) (z : ℝ) (hc : ∑ i,c i=0)
    (hn : ∑ i,|c i|=1) :
    let D := (2:ℝ)^(n+2)
    let p := Fintype.card (PathLabel n)
    let B := (n+1:ℕ)*(2^(n+1):ℝ)^2+1
    let F : ℝ := 1/(D*(D-1)*(16*((n+1:ℕ):ℝ)^2*B))
    let h : ℝ := min (1/2) (F/(2*(p:ℝ)))
    ((2*gaussianDensityFloor)*h)^p ≤ pathPauliDisorderLaw.real
      {ω | (∀ l, |pathPauliDisorderShell ω n l|≤1) ∧
        F/2≤|∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i-z|} := by
  classical
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  intro D p B F h
  have hD : 2≤(2:ℕ)^(n+2) := by rw [pow_add]; have := Nat.two_pow_pos n; omega
  obtain ⟨i,j,hij,hjump⟩ := balanced_jump hD c hc hn
  have hD' : (2:ℝ)≤D := by dsimp only [D]; exact_mod_cast hD
  let M := 16*((n+1:ℕ):ℝ)^2*B
  have hB : 0<B := by dsimp only [B]; positivity
  have hM : 0<M := by dsimp only [M]; positivity
  have hG : 0<D*(D-1) := mul_pos (by linarith only [hD']) (by linarith only [hD'])
  have he : 1 ≤ D*(D-1)*|c j-c i| := by
    push_cast at hjump
    exact hjump
  have hF : F≤|c j-c i|/M := by
    change 1/(D*(D-1)*M)≤_
    rw [←div_div]
    apply div_le_div_of_nonneg_right _ hM.le
    exact (div_le_iff₀ hG).mpr (by simpa only [mul_comm |c j-c i|] using he)
  have hδ : h ≤ min (1/2) ((|c j-c i|/M)/(2*p)) :=
    min_le_min_left _ (div_le_div_of_nonneg_right hF (by positivity))
  have hp : 0 ≤ h := le_min (by norm_num) (div_nonneg (one_div_nonneg.mpr (mul_pos hG hM).le) (by positivity))
  have hg : 0≤2*gaussianDensityFloor := mul_nonneg (by norm_num) gaussianDensityFloor_pos.le
  have hprob := gaussian_charge_spread n c z i j hij
  simp only [hn,mul_one] at hprob
  refine le_trans (pow_le_pow_left₀ (mul_nonneg hg hp)
    (mul_le_mul_of_nonneg_left hδ hg) p) (hprob.trans ?_)
  refine measureReal_mono ?_
  intro ω hω
  exact ⟨hω.1,(div_le_div_of_nonneg_right hF (by norm_num : 0≤(2:ℝ))).trans hω.2⟩

#print axioms uniform_gaussian_spread
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
