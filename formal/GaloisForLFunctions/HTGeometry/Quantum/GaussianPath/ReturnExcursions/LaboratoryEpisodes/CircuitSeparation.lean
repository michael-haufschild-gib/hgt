import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LaboratoryEpisodes.FixedTargets

/-! # Separated implementing circuits across a robust complexity crossing -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LaboratoryEpisodes
open AngularWindings.PhysicalTubes FirstAscent.ThermodynamicEdges
noncomputable section

private abbrev Mat (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

private theorem transfer {N : ℕ} (H : selfAdjoint (Mat N)) (P Q : unitary (Mat N))
    {t : ℝ} (ht : t∈laboratoryDates H P (1/10)) (z : ℂ) (hz : ‖z‖=1)
    (h : ‖P.val-z • Q.val‖≤1/50) : t∈laboratoryDates H Q (3/25) := by
  obtain ⟨w,hw,he⟩ := ht
  refine ⟨w*z,by rw [norm_mul,hw,hz,one_mul],?_⟩
  rw [←smul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w • P.val) _).trans
  rw [←smul_sub,norm_smul,hw,one_mul]
  linarith only [he,h]

/-- If two tenth-error visits are separated by a 9/80 crossing in a
superlinear window, every pair of their implementing circuits at that
budget is farther than 1/50 apart in projective operator norm. -/
theorem gaussian_robust_crossing_separates_circuits :
    ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ (s : ℕ) (a b : ℝ), a<b → b-a≤δ*K^(65/64:ℝ) →
        (∃ t∈Icc a b, 9/80≤orbitCircuitDistance H s t) →
        ∀ C D : TwoQubitCircuit (n+2), C.gateCount ≤ s → D.gateCount ≤ s →
          a∈laboratoryDates H C.eval (1/10) → b∈laboratoryDates H D.eval (1/10) →
          ∀ z : ℂ, ‖z‖=1 → 1/50<‖C.eval.val-z • D.eval.val‖ := by
  obtain ⟨δ,hδ,hh⟩ := gaussian_same_target_secant
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn
  intro K H s a b hab hw hc C D hC hD ha hb z hz
  obtain ⟨t,ht,hfloor⟩ := hc
  by_contra! hnear
  have hz₀ : z≠0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hi : ‖D.eval.val-z⁻¹ • C.eval.val‖≤1/50 := by
    rw [←one_mul ‖D.eval.val-z⁻¹ • C.eval.val‖,←hz,←norm_smul,smul_sub,smul_smul,
      mul_inv_cancel₀ hz₀,one_smul,norm_sub_rev]
    rwa [hz]
  have ha' := transfer H C.eval D.eval ha z hz hnear
  have hb' := transfer H D.eval C.eval hb z⁻¹ (by rw [norm_inv,hz,inv_one]) hi
  let r := (t-a)/(b-a)
  have hr : r∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩
  have hdate : a+r*(b-a)=t := by dsimp only [r]; rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; ring
  obtain ⟨p,hp,hpfit⟩ := hn C.eval a b (1/10) (3/25) hab.le hw (by norm_num) (by norm_num) (by norm_num) ha hb' r hr
  obtain ⟨q,hq,hqfit⟩ := hn D.eval a b (3/25) (1/10) hab.le hw (by norm_num) (by norm_num) (by norm_num) ha' hb r hr
  rw [hdate] at hpfit hqfit
  have lower (B : TwoQubitCircuit (n+2)) (hB : B.gateCount ≤ s) (c : ℂ) (hc : ‖c‖=1) :
      (9/80:ℝ)^2≤‖unitaryEvolution H.val t-c • B.eval.val‖^2 :=
    pow_le_pow_left₀ (by norm_num) (hfloor.trans ((hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨c,hc,B,hB,le_rfl⟩)) 2
  linarith only [(lower C hC p hp).trans hpfit,(lower D hD q hq).trans hqfit]

#print axioms gaussian_robust_crossing_separates_circuits
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LaboratoryEpisodes
