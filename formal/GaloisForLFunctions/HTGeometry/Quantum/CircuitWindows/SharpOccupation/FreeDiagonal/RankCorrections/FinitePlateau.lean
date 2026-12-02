import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.GaussianPlateau
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.FiniteTransfer

/-! # Rank-corrected gate occupation on every sufficiently long physical record -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open private power_slack dimension_tendsto from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.FiniteWindows
noncomputable section

/-- A finite deadline works for every origin, including the distinguished
crossing, and for every allowed choice of gates and singular directions. -/
theorem gaussian_finite_rank_corrected_occupation :
    ∃ m : ℕ, ∀ ε a b : ℝ, ε∈Ioo (0:ℝ) (Real.sqrt 2) → 0<a → a<physicalArc ε → physicalArc ε<b →
    ∃ c > (0:ℝ), ∃ ρ > (0:ℝ), ∃ g > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ r s l : ℕ, (r:ℝ)≤c*K → ((K:ℝ)+1)*s ≤ g*D → (l:ℝ)≤ρ*D → ∀ u T : ℝ,
        2*(2:ℝ)^(D^m) ≤ T → a^D < fraction H r s l ε u T ∧ fraction H r s l ε u T < b^D := by
  obtain ⟨n,hn⟩ := SpectralJets.HighPrecision.gaussian_fine_scalar_windows
  obtain ⟨j,hj⟩ := FiniteRecords.gaussian_finite_physical_rates_full
  refine ⟨max n j,?_⟩
  intro ε a b hε ha hax hxb
  obtain ⟨q,hxq,hqb⟩ := exists_between hxb
  let A := Ioo (0:ℝ) (Real.sqrt 2) ∩ physicalArc ⁻¹' Ioo a q
  have hcont : Continuous physicalArc := by unfold physicalArc; fun_prop
  have hA : IsOpen A := isOpen_Ioo.inter (isOpen_Ioo.preimage hcont)
  obtain ⟨v,w,⟨hv,hw⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds (show ε∈A from ⟨hε,hax,hxq⟩))
  obtain ⟨f,hef,hfw⟩ := exists_between hw
  obtain ⟨hf,haf,hfq⟩ := hsub (show f∈Ioo v w from ⟨hv.trans hef,hfw⟩)
  obtain ⟨c,hc,ρ,hρ,g,hg,hupper⟩ := gaussian_rank_corrected_occupation hf ha haf hfq
  refine ⟨c,hc,ρ,hρ,g,hg,?_⟩
  let u₀ := (ε+f)/2
  have hu : ε<u₀ := by dsimp only [u₀]; linarith only [hef]
  have huf : u₀<f := by dsimp only [u₀]; linarith only [hef]
  have hδ : Tendsto (fun k : ℕ => (1/2:ℝ)^((2:ℕ)^(k+3))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp dimension_tendsto
  have he' : ε∈Ioo (0:ℝ) 2 := ⟨hε.1,hε.2.trans (by norm_num)⟩
  filter_upwards [hn,hj,hupper] with ω hclock hphysical hω
  filter_upwards [hclock,hphysical _ (polynomial_subcritical 0) ε he' a b ha hax hxb,hω,
    power_slack (ha.trans (hax.trans hxq)) hqb,hδ.eventually_lt_const (sub_pos.mpr huf)]
    with k hper hlow hhigh hbase hmargin
  intro K D H r s l hr hs hl u T hT
  have hD : 1 ≤ D := one_le_pow₀ (by decide)
  have hpow (i : ℕ) (hi : i ≤ max n j) : (2:ℝ)^(D^i) ≤ (2:ℝ)^(D^(max n j)) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pow_le_pow_right (by omega : 0 < D) hi)
  let G := (2:ℝ)^(D^n)
  have hG : 0<G := pow_pos (by norm_num) _
  have hG' : G≤T := by
    have hm := (mul_le_mul_of_nonneg_left (hpow n (le_max_left ..)) (by norm_num : (0:ℝ)≤2)).trans hT
    change 2*G≤T at hm
    linarith only [hG,hm]
  have hpos := hG.trans_le hG'
  have hlowT := (hlow 0 (Nat.zero_le _) u).1 T
    ((mul_le_mul_of_nonneg_left (hpow j (le_max_right ..)) (by norm_num : (0:ℝ)≤2)).trans hT)
  refine ⟨hlowT.1.trans_le (scalar_fraction_le H r s l ε u T hpos.le),?_⟩
  dsimp only [D] at hs hl
  have hbudget := hhigh r s l hr (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hs)
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hl) (fun _ => 0)
  have hδ' : 1/(2:ℝ)^D+u₀≤f := by
    rw [one_div_pow] at hmargin
    change 1/(2:ℝ)^D<f-u₀ at hmargin
    linarith only [hmargin]
  have hlen := finite_corrected_duration H hu hδ' hG hper (hbudget.mono fun _ h => h.2.le) u T hpos.le
  have hq : 0<q := ha.trans (hax.trans hxq)
  change 2*q^D<b^D at hbase
  change _ / T < b^D
  apply (div_lt_iff₀ hpos).mpr
  calc
    _ ≤ q^D*(T+G) := hlen
    _ ≤ q^D*(T+T) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hG') (pow_pos hq D).le
    _ = (2*q^D)*T := by ring
    _ < _ := mul_lt_mul_of_pos_right hbase hpos

#print axioms gaussian_finite_rank_corrected_occupation
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
