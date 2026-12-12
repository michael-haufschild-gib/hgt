import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Schedule
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.PrecisionDates

/-! # Exponential windows with individual origins

A finite grid resolves the whole window because the circuit distance
moves at speed at most the spectral radius of the frozen generator. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
open PrescribedTimes PrescribedTimes.ResonantDraws SharpOccupation
noncomputable section
open FiniteDates
open PrescribedTimes.ShortWindows BoundaryField.NestedPrefixes.SingleObservation

def width (K : ℕ) : ℕ := 2^(K+K/64)
def count (K : ℕ) : ℕ := 2^(K/64)
def mesh (K : ℕ) : ℕ := 40*K^2
abbrev probes (K : ℕ) := Fin (count K) × Fin (mesh K*width K+1)

private theorem probe_count {K : ℕ} (hK : 4096 ≤ K) :
    Fintype.card (probes K) ≤ 2^(K+K/16) := by
  have hp : 0 < K := by omega
  have h₀ : 0 < mesh K*width K := by unfold mesh width; positivity
  have h₁ : mesh K ≤ 2^(6+(16+2*(K/256))) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) (square_price K)
  unfold probes
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ count K*(2*(mesh K*width K)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ count K*(2*(2^(6+(16+2*(K/256)))*width K)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁))
    _ ≤ _ := by
      unfold count width
      rw [←pow_add,←pow_succ',←pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

private def sample_time {K : ℕ} (d : Fin (count K) → ℝ) (i : probes K) :=
  max (cutoff K) (d i.1) + (i.2.val:ℝ)/mesh K

private theorem near_probe {K : ℕ} (hp : 0 < K) (d : Fin (count K) → ℝ)
    (j : Fin (count K)) {u : ℝ}
    (hu : u ∈ Icc (max (cutoff K) (d j)) (max (cutoff K) (d j)+width K)) :
    ∃ i : probes K, i.1 = j ∧ |sample_time d i-u| ≤ 1/(40*(K:ℝ)^2) := by
  let a := max (cutoff K) (d j)
  let m : ℝ := mesh K
  have hm : 0 < m := by unfold m mesh; positivity
  let y := m*(u-a)
  have hy : 0 ≤ y := mul_nonneg hm.le (sub_nonneg.mpr hu.1)
  have hz : y ≤ ((mesh K*width K:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu.2) hm.le
  let r := ⌊y⌋₊
  have hr : r ≤ mesh K*width K := by exact_mod_cast (Nat.floor_le hy).trans hz
  refine ⟨(j,⟨r,Nat.lt_succ_of_le hr⟩),rfl,?_⟩
  change |a+(r:ℝ)/m-u| ≤ _
  have h₁ : (r:ℝ)/m ≤ u-a := (div_le_iff₀' hm).mpr (Nat.floor_le hy)
  have h₂ : u-a ≤ ((r:ℝ)+1)/m := (le_div_iff₀' hm).mpr (Nat.lt_floor_add_one y).le
  rw [add_div] at h₂
  have he : m = 40*(K:ℝ)^2 := by simp only [m,mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [←he,abs_of_nonpos (by linarith only [h₁])]
  linarith only [h₂]

theorem covariant_windows (d : ∀ k : ℕ, Fin (count (k+3)) → ℝ)
    (o : ∀ k, Fin (count (k+3)) → (PrefixIndex (k+1) → ℝ) → ℝ)
    (ho : ∀ k j, Measurable (o k j))
    (hcov : ∀ k j, ∀ a > (0:ℝ), ∀ x, a*o k j (a • x)=o k j x) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ∀ j, ∀ u ∈
      Icc (max (cutoff (k+3)) (d k j)) (max (cutoff (k+3)) (d k j)+width (k+3)),
      1/10 < pathGateDistance (k+1) (budget (k+3)) (prefixPoint k ω)
        (o k j (prefixPoint k ω)+u) := by
  let t (k : ℕ) : probes (k+3) → ℝ := sample_time (d k)
  have ht (k i) : cutoff (k+3) ≤ t k i := by
    unfold t sample_time
    exact (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))
  have hn : ∀ᶠ k : ℕ in atTop, Fintype.card (probes (k+3)) ≤ 2^(k+3+(k+3)/16) := by
    filter_upwards [eventually_ge_atTop 4096] with k hk
    exact probe_count (by omega)
  filter_upwards [schedule t (fun k i => o k i.1) (fun k i => ho k i.1)
    (fun k i => hcov k i.1) hn ht,gaussian_size] with ω hω hw
  filter_upwards [hω,hw] with k hk hsize j u hu
  obtain ⟨i,rfl,hi⟩ := near_probe (by omega : 0 < k+3) (d k) j hu
  let H : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
    isSelfAdjoint_pathHamiltonian _⟩
  let a := o k i.1 (prefixPoint k ω)
  let S := budget (k+3)
  have he (v : ℝ) : pathGateDistance (k+1) S (prefixPoint k ω) v =
      orbitCircuitDistance H S v := by
    rw [pathGateDistance,show numberedGenerator (k+1) (prefixPoint k ω) = H.val from
      numberedGenerator_shell _]
    rfl
  have h := (orbitCircuitDistance_lipschitz H S).dist_le_mul (a+t k i) (a+u)
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub] at h
  have hp : ‖H.val‖*|t k i-u| ≤ 1/40 := by
    apply (mul_le_mul hsize hi (abs_nonneg _) (sq_nonneg _)).trans_eq
    field_simp
  have hh : 1/8 < orbitCircuitDistance H S (a+t k i) := (hk i).trans_eq (he _)
  rw [show budget (k+3) = S from rfl,he]
  change 1/10 < orbitCircuitDistance H S (a+u)
  linarith only [hh,(abs_le.mp (h.trans hp)).2]

/-- A single draw eventually avoids all prescribed windows on both
clocks. The delays may grow arbitrarily fast and need not be distinct. -/
theorem gaussian_windows (d : ∀ k : ℕ, Fin (count (k+3)) → ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ∀ j, ∀ u ∈
      Icc (max (cutoff (k+3)) (d k j)) (max (cutoff (k+3)) (d k j)+width (k+3)),
      let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      let s := budget (k+3)
      ¬HasProjectiveCircuitApproximation (k+3) (1/10) s (unitaryEvolution H u) ∧
      ¬HasProjectiveCircuitApproximation (k+3) (1/10) s (unitaryEvolution H (prefixCrossing k ω+u)) := by
  let o (k : ℕ) := crossingOrigin (k+1) (nearHilbertContinuousCircuitBudget (k+3)) (9/80)
  have h₁ := covariant_windows d (fun _ _ _ => 0) (fun _ _ => measurable_const)
    (fun _ _ _ _ _ => mul_zero _)
  have h₂ := covariant_windows d (fun k _ => o k) (fun _ _ => measurable_crossingOrigin ..)
    (fun _ _ _ ha => smul_crossingOrigin _ _ _ ha)
  filter_upwards [h₁,h₂] with ω hw hz
  filter_upwards [hw,hz] with k hk hl j u hu H s
  have he : numberedGenerator (k+1) (prefixPoint k ω) = H := numberedGenerator_shell _
  have h := hk j u hu
  have g := hl j u hu
  rw [pathGateDistance,he,zero_add] at h
  rw [pathGateDistance,he] at g
  rw [hasProjectiveCircuitApproximation_iff_infDist,hasProjectiveCircuitApproximation_iff_infDist]
  exact ⟨h.not_ge,g.not_ge⟩

#print axioms gaussian_windows
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
