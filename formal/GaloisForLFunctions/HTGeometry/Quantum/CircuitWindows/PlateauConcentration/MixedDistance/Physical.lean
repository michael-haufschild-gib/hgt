import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Quantiles
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Transport
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.MedianWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.HighPrecision.ScalarWindows

/-! # Concentration around the physical gate median

On every prefix and at every admissible precision, any broad central
band forces an interval of gate counts with almost identical median
precisions. Outside a zero-dimensional exceptional set the band can
be taken narrow, up to a polynomial times the Hilbert dimension. -/

open MeasureTheory Set Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
open SharpOccupation
variable {K d q : ℕ}

def chain (ω : PathPauliDisorder) (k : ℕ) : selfAdjoint (Register (k+3)) :=
  ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩

def heights (ω : PathPauliDisorder) (k : ℕ) : ℕ → ℝ :=
  threshold ((qubitConfigFin (k+3)).trans (prefixPhaseEnergyEquiv k))
    (hermitianEigenbasisUnitary (chain ω k).2.isHermitian)

/-- The least gate budget covering at least half of physical time,
with the limit taken from any moving observation origin. -/
def PhysicalMedian (H : selfAdjoint (Register K)) (ε : ℝ) (m : ℕ) :=
  ∀ j : ℕ, (∃ p : ℝ, 1/2 ≤ p ∧ ∀ a : ℝ → ℝ,
    Tendsto (fun T => visitFraction H j ε (a T) (a T+T)) atTop (𝓝 p)) ↔ m ≤ j

def RecordBand (H : selfAdjoint (Register K)) (G ε : ℝ) (q r s t : ℕ) :=
  (∃ m ∈ Icc s t, PhysicalMedian H ε m) ∧
  ∀ n : ℕ, 1 ≤ n → ∃ F : Set ℝ, MeasurableSet F ∧
    (∀ a T : ℝ, 0 ≤ T →
      volume.real (Icc a (a+T) \ F) ≤ (n:ℝ)*(8/2^r)*(T+G)) ∧
    ∀ z ∈ F, ∀ h : ℝ, |h| ≤ (n:ℝ)*radius H (8/q) →
      z+h ∉ visitSet H (s-1) ε ∧ z+h ∈ visitSet H t ε

private theorem small (hK : 64 ≤ K) (e : Reg K ≃ Fin (d+1))
    (V : unitaryGroup (Reg K) ℂ) {r : ℕ} (hr : r ≤ 31*(2^K/64))
    {η : ℝ} (he : η ≤ 3/20) :
    (2:ℝ)^r * occupied e V (nearHilbertContinuousCircuitBudget K) η ≤ 2 := by
  apply le_trans _ ((FixedError.near_hilbert_buffered_bound hK e V).trans (by norm_num : (1:ℝ) ≤ 2))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr) (occupied_mono e V le_rfl he)
    (occupied_nonneg e V _ _) (by positivity)

private theorem records (H : selfAdjoint (Register K)) (hK : 64 ≤ K)
    (e : Reg K ≃ Fin (d+1)) (V : unitaryGroup (Reg K) ℂ)
    (hl : ∀ j η (a : ℝ → ℝ),
      Tendsto (fun T => visitFraction H j η (a T) (a T+T)) atTop (𝓝 (occupied e V j η)))
    {δ G : ℝ} (hG : 0 < G)
    (hc : ∀ u : ℝ, ∃ τ ∈ Icc u (u+G), τ ∈ visitSet H 0 δ)
    (hq : 4 ≤ q) (hd : δ ≤ 8/q)
    {ε : ℝ} (he : 16/(q:ℝ) ≤ ε) (he' : ε+16/q ≤ 3/20)
    {r : ℕ} (hr : 3 ≤ r) (hr' : r ≤ 31*(2^K/64)) :
    ∃ s > nearHilbertContinuousCircuitBudget K, ∃ t ≤ 35*(2^K)^2,
      Interior K q r s t (threshold e V) ε ∧ RecordBand H G ε q r s t := by
  obtain ⟨s,hP,t,ht,hx,hy,hi,m,hst,hm⟩ :=
    band e V (by omega) hq he hr (small hK e V hr' he')
  refine ⟨s,hP,t,ht,hi,⟨m,hst,?_⟩,?_⟩
  · intro j
    rw [←hm j]
    constructor
    · rintro ⟨p,hp,h⟩
      exact hp.trans_eq (tendsto_nhds_unique (h (fun _ => 0)) (hl j ε (fun _ => 0)))
    · exact fun h => ⟨_,h,hl j ε⟩
  intro n hn
  have hzero (j η) : Tendsto (visitFraction H j η 0) atTop (𝓝 (occupied e V j η)) := by
    simpa only [zero_add] using hl j η (fun _ => 0)
  apply windows H (s-1) t r n hn hG hd hc (hzero _ _) (hzero _ _)
  · rwa [show 2*(8/(q:ℝ))=16/q by ring]
  · rwa [show 2*(8/(q:ℝ))=16/q by ring]

/-- The quantitative alternative holds at all precisions on one
draw, including the prescribed tenth. -/
theorem gaussian_bands :
    ∃ c : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let G := (2:ℝ)^(D^c)
      ∀ q : ℕ, 4 ≤ q → 1/(2:ℝ)^D ≤ 8/q →
      ∀ ε : ℝ, 16/(q:ℝ) ≤ ε → ε+16/q ≤ 3/20 →
      ∀ r : ℕ, 3 ≤ r → r ≤ 31*(D/64) →
      ∃ s > nearHilbertContinuousCircuitBudget K, ∃ t ≤ 35*D^2,
        Interior K q r s t (heights ω k) ε ∧ RecordBand (chain ω k) G ε q r s t := by
  obtain ⟨c,hc⟩ := SpectralJets.HighPrecision.gaussian_fine_scalar_windows
  refine ⟨c,?_⟩
  filter_upwards [hc,PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hw ho
  filter_upwards [hw,eventually_ge_atTop 64] with k hk hk'
  intro K D G q hq hd ε he he' r hr hr'
  exact records (chain ω k) (by omega)
    ((qubitConfigFin (k+3)).trans (prefixPhaseEnergyEquiv k))
    (hermitianEigenbasisUnitary (chain ω k).2.isHermitian) (ho k)
    (by positivity) hk hq hd he he' hr hr'

#print axioms gaussian_bands

private theorem scales (p : ℕ) {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) (3/20)) :
    ∀ᶠ K : ℕ in atTop, let q := mesh (p+1) K
      4 ≤ q ∧ mesh p K ≤ q ∧ 1/(2:ℝ)^(2^K:ℕ) ≤ 8/q ∧
      16/(q:ℝ) ≤ ε ∧ ε+16/q ≤ 3/20 := by
  let b := min ε (3/20-ε)
  have hb : 0 < b := lt_min he.1 (sub_pos.mpr he.2)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/b)
  have hslow := tendsto_pow_const_div_const_pow_of_one_lt (p+1) (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,
    hslow.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with K hk hn hs
  intro q
  have hkq := (Nat.le_self_pow (by omega : p+1≠0) K)
  have hsize : 32*K ≤ q := Nat.mul_le_mul_left _ hkq
  have hq : 4 ≤ q := by omega
  have hpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hbig : 32*(N:ℝ) ≤ q := by exact_mod_cast (show 32*N ≤ q by omega)
  have hfit : 16/(q:ℝ) ≤ b := by
    have h := (div_lt_iff₀ hb).mp hN
    apply (div_le_iff₀ hpos).mpr
    linarith only [h,mul_le_mul_of_nonneg_right hbig hb.le]
  refine ⟨hq,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega)),?_,
    hfit.trans (min_le_left ..),?_⟩
  · have hpow : (2:ℝ)^K ≤ 2^(2^K:ℕ) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      Nat.lt_two_pow_self.le
    apply (div_le_div_iff₀ (by positivity) hpos).mpr
    have ha := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^K)).mp hs
    rw [show q = 32*K^(p+1) from rfl]
    push_cast
    linarith only [ha,hpow]
  · have h := hfit.trans (min_le_right ε (3/20-ε))
    linarith only [h]

/-- For every regular physical error the median and the entire window
use one band of relative width 1/K plus O(D r K^p) gates. -/
theorem gaussian_concentration :
    ∃ c : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw,
      ∃ E : Set ℝ, dimH E = 0 ∧ ∀ ε ∈ Ioo (0:ℝ) (3/20), ε ∉ E →
      ∃ p : ℕ, ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let D : ℕ := 2^K
        let G := (2:ℝ)^(D^c)
        let q := mesh p K
        ∀ r : ℕ, 3 ≤ r → r ≤ 31*(D/64) →
        ∃ s > nearHilbertContinuousCircuitBudget K, ∃ t ≤ upper K q r s,
          RecordBand (chain ω k) G ε q r s t := by
  obtain ⟨c,hc⟩ := gaussian_bands
  refine ⟨c,?_⟩
  filter_upwards [hc] with ω hw
  refine ⟨exceptional (heights ω),dim_exceptional _,?_⟩
  intro ε he hE
  obtain ⟨p,hp⟩ := regular hE
  refine ⟨p+1,?_⟩
  filter_upwards [hw,hp,(tendsto_add_atTop_nat 3).eventually (scales p he)] with k hk hh hm
  intro K D G q r hr hr'
  obtain ⟨hq,hq',hδ,hε,hε'⟩ := hm
  obtain ⟨s,hs,t,ht,hi,hw'⟩ := hk q hq hδ ε hε hε' r hr hr'
  refine ⟨s,hs,t,squeeze (by omega) ht ?_ hi,hw'⟩
  intro i h₁ j h₂
  have hn : 0 < (mesh p (k+3) : ℝ) := by unfold mesh; positivity
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 32) hn
    (Nat.cast_le.mpr hq')).trans_lt (hh i h₁ j h₂)

#print axioms gaussian_concentration

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
