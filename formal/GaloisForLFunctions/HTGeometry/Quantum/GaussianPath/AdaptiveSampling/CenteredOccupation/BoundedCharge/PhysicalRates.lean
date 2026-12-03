import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.CubeFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.ScalarCapture
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.GaussianRate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ResonantOccupation.OccupationLaw

/-! # Sharp low-gate occupation on every clock through the identity -/

open MeasureTheory Filter Set Real Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
open SharpOccupation
open private prefix_preimage from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ArcLaw
noncomputable section

/-- The zero-gate lower bound holds for all nonzero periods on one draw.
Taking the long-record limit precedes increasing the register size. -/
theorem gaussian_identity_clock_lower :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε∈Ioo (0:ℝ) (sqrt 2), ∀ a∈Ioo (0:ℝ) (physicalArc ε),
      ∀ᶠ k : ℕ in atTop, let K := k+3
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ τ : ℝ, τ≠0 → ∀ᶠ M : ℕ in atTop, a^(2^K:ℕ)<(timeLaw 0 τ M).real (visitSet H 0 ε) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hmax
  intro ε hε a ha
  let y := physicalArc ε
  obtain ⟨hy,htol⟩ := physicalArc_spec hε.1 hε.2
  obtain ⟨c,hc,hcube⟩ := origin_cube_floor hy.1 (hy.2.le.trans (by norm_num))
  let C := min c 1
  have hfin : C≠⊤ := ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne
  have hpos : 0<C.toReal := ENNReal.toReal_pos (lt_min hc zero_lt_one).ne' hfin
  have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.1.le hy.1.le)
    ((div_lt_one hy.1).mpr ha.2)
  have hD : Tendsto (fun k : ℕ => (2:ℕ)^(k+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 3)
  filter_upwards [hD.eventually (hratio.eventually_lt_const hpos)] with k hsmall
  intro K H τ hτ
  let D := (2:ℕ)^K
  let p : Fin K→Bool := fun _ => false
  let w := projectiveFrequency (fun j => -H.2.isHermitian.eigenvalues j) p
  have hi : RationallyIndependentFrequency w := maximallyProjectiveEnergy_projectiveFrequency_independent _
    (maximallyProjectiveEnergy_neg (hmax k)) p
  have hd : Fintype.card {j : Fin K→Bool // j≠p}=D-1 := by
    rw [Fintype.card_subtype_compl (fun j => j=p),Fintype.card_subtype_eq,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin]
  have hlt : a^D<y^D*C.toReal := by
    change (a/y)^D<C.toReal at hsmall
    rw [div_pow,div_lt_iff₀ (pow_pos hy.1 _),mul_comm] at hsmall
    exact hsmall
  have hnum : ENNReal.ofReal (a^D)<ENNReal.ofReal y^(D-1)*c := by
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg ha.1.le _)).mpr hlt
    rw [ENNReal.ofReal_mul (pow_nonneg hy.1.le _),ENNReal.ofReal_pow hy.1.le,ENNReal.ofReal_toReal hfin] at h
    exact h.trans_le (mul_le_mul' (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr (hy.2.le.trans (by norm_num)))
      (Nat.sub_le D 1)) (min_le_left ..))
  have hh := hcube _ w hi τ hτ
  rw [hd] at hh
  have hm := eventually_lt_of_lt_liminf (hnum.trans_le hh)
  filter_upwards [hm] with M hM
  apply (ENNReal.ofReal_lt_iff_lt_toReal (pow_nonneg ha.1.le _) (measure_ne_top _ _)).mp
  apply hM.trans_le
  have he := prefix_preimage w 0 τ M (isOpen_arcBox 0 (fun _ => y)).measurableSet
  simp only [zero_add] at he
  rw [←he]
  apply measure_mono
  intro t ht
  rw [←htol]
  exact (zeroGateApproximation_iff_clock_shortArc H p t ⟨y,hy.1.le,hy.2.le⟩).mpr
    (centered_capture p hy.1 ht)

/-- On the same frozen chain, the affordable fraction is squeezed between
a^D and b^D on every nonzero clock through the identity. The budget includes
a fixed fraction of D/(K+1) depending on the requested upper base b. -/
theorem gaussian_identity_clock_rates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε∈Ioo (0:ℝ) (sqrt 2), ∀ a∈Ioo (0:ℝ) (physicalArc ε),
      ∀ b>physicalArc ε, ∃ q : ℕ, 0<q ∧ ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := (2:ℕ)^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ τ : ℝ, τ≠0 → ∀ᶠ M : ℕ in atTop, ∀ j≤D/(q*(K+1)),
          (timeLaw 0 τ M).real (visitSet H j ε)∈Ioo (a^D) (b^D) := by
  filter_upwards [gaussian_identity_clock_lower,gaussian_hilbert_budget] with ω hlow hhigh
  intro ε hε a ha b hb
  let y := physicalArc ε
  obtain ⟨hy,htol⟩ := physicalArc_spec hε.1 hε.2
  have hgap := sub_pos.mpr (Real.log_lt_log hy.1 hb)
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (32*Real.log 2)
  obtain ⟨q,hq,hprice⟩ := ((eventually_gt_atTop (0:ℕ)).and (hlim.eventually_lt_const hgap)).exists
  have hlog : log y+32*log 2/q<log b := by linarith only [hprice]
  refine ⟨q,hq,?_⟩
  filter_upwards [hlow ε hε a ha,hhigh q hq y hy b (hy.1.trans hb) hlog] with k hlo hhi
  intro K D H τ hτ
  filter_upwards [hlo τ hτ,hhi 0 τ hτ] with M hm hM
  intro j hj
  refine ⟨hm.trans_le (measureReal_mono ?_ (measure_ne_top _ _)),?_⟩
  · rintro t ⟨z,hz,C,hC,hfit⟩
    exact ⟨z,hz,C,hC.trans (Nat.zero_le j),hfit⟩
  · simpa only [y,htol] using hM j hj

/-- The reciprocal rate is the mean spacing in ticks on the same clock.
In particular the step may be the actual first positive-budget visit date. -/
theorem gaussian_identity_clock_spacing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ ε∈Ioo (0:ℝ) (sqrt 2), ∀ a∈Ioo (0:ℝ) (physicalArc ε),
      ∀ b>physicalArc ε, ∃ q : ℕ, 0<q ∧ ∀ᶠ k : ℕ in atTop, let K := k+3
        let D := (2:ℕ)^K
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        ∀ τ : ℝ, τ≠0 → ∀ j≤D/(q*(K+1)), let A := visitSet H j ε
          ∃ p∈Icc (a^D) (b^D), Tendsto (fun N => (timeLaw 0 τ N).real A) atTop (𝓝 p) ∧
            Tendsto (fun n : ℕ => (Nat.nth (fun i : ℕ => (i:ℝ)*τ∈A) n:ℝ)/n) atTop (𝓝 p⁻¹) := by
  filter_upwards [gaussian_identity_clock_rates] with ω hw
  intro ε hε a ha b hb
  obtain ⟨q,hq,h⟩ := hw ε hε a ha b hb
  refine ⟨q,hq,?_⟩
  filter_upwards [h] with k hk
  intro K D H τ hτ j hj A
  have hD : 0<D := Nat.two_pow_pos _
  let e := (qubitConfigFin K).trans (finCongr (show D=(D-1)+1 by omega))
  obtain ⟨p,hp⟩ := ResonantOccupation.physical_gate_frequency e H 0 τ j ε
  have he := (hk τ hτ).mono fun N hN => hN j hj
  have hl : a^D≤p := ge_of_tendsto hp (he.mono fun _ hh => hh.1.le)
  have hu : p≤b^D := le_of_tendsto hp (he.mono fun _ hh => hh.2.le)
  have hA : IsClosed A := by
    change IsClosed (visitSet H j ε)
    rw [show visitSet H j ε = {t | orbitCircuitDistance H j t ≤ ε} from
      Set.ext fun _ => hasProjectiveCircuitApproximation_iff_infDist _ _ _]
    exact isClosed_le (orbitCircuitDistance_lipschitz H j).continuous continuous_const
  have hn := EntrySensitivity.PrescribedCharacters.VisitIndices.return_index_spacing
    (fun i : ℕ => 0+(i:ℝ)*τ) A hA.measurableSet ((pow_pos ha.1 _).trans_le hl) hp
  exact ⟨p,⟨hl,hu⟩,hp,by simpa only [zero_add] using hn.2⟩

#print axioms gaussian_identity_clock_rates
#print axioms gaussian_identity_clock_spacing
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
