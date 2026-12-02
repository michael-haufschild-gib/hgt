import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RelativeHaar
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ArcMass
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ExactTail

/-! # Optimal discarded rank for sparse circuits on the physical ascent -/

open Matrix MeasureTheory Finset Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private basis unit_fourier from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.SpectralLaw
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- Number of relative eigenvalues outside the allowed chordal error. -/
def tailRank {N : ℕ} (U : unitary (Reg N)) (e : ℝ) :=
  (univ.filter fun i => e<‖1-values U i‖).card

/-- The tail count is the minimum rank even among corrections that mix eigenvectors. -/
theorem tailRank_exact {N : ℕ} (U : unitary (Reg N)) {e : ℝ} (he : 0≤e) (r : ℕ) :
    (∃ R : Reg N, R.rank≤r ∧ ‖1-U.val-R‖≤e) ↔ tailRank U e≤r := by
  let V := basis U
  have h : V.val*diagonal (values U)*star V.val=U.val := by
    rw [←(values_spec U).2]
    dsimp only [V]
    simp only [mul_assoc,←mul_assoc (basis U).val (star (basis U).val),(basis U).2.2,one_mul,mul_one]
  have hh := corrected_diagonal_iff V (values U) r he
  rwa [h] at hh

/-- The exact same rank minimum applies to the physical residual U−V. -/
theorem physical_rank_iff {N : ℕ} (U V : unitary (Reg N)) {e : ℝ} (he : 0≤e) (r : ℕ) :
    (∃ R : Reg N, R.rank≤r ∧ ‖U.val-V.val-R‖≤e) ↔ tailRank (V⁻¹*U) e≤r := by
  rw [←tailRank_exact _ he]
  constructor
  · rintro ⟨R,hr,hh⟩
    refine ⟨(-star V.val)*R,(rank_mul_le_right ..).trans hr,?_⟩
    change ‖1-star V.val*U.val-(-star V.val)*R‖≤e
    have h : 1-star V.val*U.val-(-star V.val)*R = -(star V.val*(U.val-V.val-R)) := by
      rw [neg_mul,mul_sub,mul_sub,V.2.1]
      abel
    rwa [h,norm_neg,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)]
  · rintro ⟨Q,hq,hh⟩
    refine ⟨(-V.val)*Q,(rank_mul_le_right ..).trans hq,?_⟩
    have h : U.val-V.val-(-V.val)*Q= -(V.val*(1-star V.val*U.val-Q)) := by
      rw [neg_mul,mul_sub,mul_sub,mul_one,←mul_assoc,V.2.2,one_mul]
      abel
    rwa [h,norm_neg,CStarRing.norm_mem_unitary_mul _ V.2]

private theorem retained_fraction {N : ℕ} (U : unitary (Reg N)) (e : ℝ) :
    (spectralLaw U : Measure Angle).real {z | chord z≤e} =
      1-(tailRank U e:ℝ)/(2:ℝ)^N := by
  classical
  let S := {z : Angle | chord z≤e}
  let f (i : Fin N→Bool) := _root_.RHTower.PrimeCirclePeriodization.phase 1 (values U i).arg
  have hs : MeasurableSet S := measurableSet_le
    ((continuous_const.sub (fourier (1:ℤ)).continuous).norm.measurable) measurable_const
  have hch (i) : chord (f i)=‖1-values U i‖ := by
    dsimp only [f,chord]
    simpa only [Nat.cast_one,pow_one] using congrArg (fun w : ℂ => ‖1-w‖) (unit_fourier ((values_spec U).1 i) 1)
  rw [measureReal_def,spectralLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable (measurable_of_finite _).aemeasurable hs]
  change ((PMF.uniformOfFintype _).toMeasure (f ⁻¹' S)).toReal=_
  rw [PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage (measurable_of_finite f)),
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Fintype.card_subtype,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  let E := univ.filter fun i => e<‖1-values U i‖
  have hset : (univ.filter fun i => i∈f ⁻¹' S)=Eᶜ := by
    ext i
    simp only [E,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,
      Set.mem_preimage,S,mem_setOf_eq,hch,not_lt]
  rw [hset,Finset.card_compl,Nat.cast_sub E.card_le_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity)]
  rfl

/-- At bounded times with Kt² diverging, every sublinear circuit and every
chosen phase have the very same asymptotic minimum discarded rank. -/
theorem gaussian_tail_rank_law :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ)
      (z : ℕ→ℂ) (hz : ∀ n, ‖z n‖=1) (T : ℝ),
      (∀ᶠ n in atTop, |t n|≤T) → Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop atTop →
      Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) →
      ∀ a∈Ioo (0:ℝ) Real.pi, Tendsto (fun n =>
        (tailRank (relativeUnitary (pathPauliDisorderShell ω n) (C n) (t n) (z n) (hz n))
          (2*Real.sin (a/2)):ℝ)/(2:ℝ)^(n+2)) atTop (𝓝 (1-a/Real.pi)) := by
  filter_upwards [gaussian_relative_haar] with ω hw
  intro C t z hz T ht hlate hc a ha
  have h := chord_mass_of_haar _ (hw C t z hz T ht hlate hc) ha
  simpa only [retained_fraction,sub_sub_cancel] using h.const_sub 1

#print axioms tailRank_exact
#print axioms gaussian_tail_rank_law
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
