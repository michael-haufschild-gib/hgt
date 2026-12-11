import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.Multiplicity.ProductSigns
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.Multiplicity.Rounding
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis

/-! # Odd reflection rank excludes product circuits at fixed error -/
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
open DensityWitnesses.Polar DisconnectedSpectra
open private equal_trace_of_perturbation from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.Multiplicity.Rounding
noncomputable section

private theorem root_packet_sign {p : ℂ} {r : ℝ} (hp : ‖p‖=1) (h : ‖p*p-1‖ ≤ r) :
    ∃ b : ℂ, (b=1 ∨ b=(-1)) ∧ ‖p-b‖ ≤ 3*r/4 := by
  have hprod : ‖p-1‖*‖p+1‖ ≤ r := by rwa [←norm_mul,show (p-1)*(p+1)=p*p-1 by ring]
  have hsum := parallelogram_law_with_norm ℂ p (1:ℂ)
  rw [hp,norm_one] at hsum
  by_cases he : 4/3 ≤ ‖p+1‖
  · refine ⟨1,Or.inl rfl,?_⟩
    linarith only [(mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans hprod]
  · have hs := pow_lt_pow_left₀ (lt_of_not_ge he) (norm_nonneg _) (by decide : 2≠0)
    have he' : 4/3 ≤ ‖p-1‖ := by
      by_contra! h'
      linarith only [hs,hsum,pow_lt_pow_left₀ h' (norm_nonneg _) (by decide : 2≠0)]
    refine ⟨-1,Or.inr rfl,?_⟩
    rw [sub_neg_eq_add]
    linarith only [(mul_le_mul_of_nonneg_right he' (norm_nonneg _)).trans hprod]

private theorem rounded_packet {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (R : Matrix I I ℂ) (hR : R*R=1) (hRn : ‖R‖ ≤ 1) (V : unitaryGroup I ℂ)
    (p : I → ℂ) (hp : ∀ i, ‖p i‖=1) {δ : ℝ} (hδ : δ<1/3)
    (he : ‖R-V.val*diagonal p*star V.val‖ ≤ δ) :
    ∃ s : I → ℂ, (∀ i, s i=1 ∨ s i=(-1)) ∧ (∀ i, ‖p i-s i‖ ≤ 3*(2*δ)/4) ∧ R.trace=∑ i, s i := by
  let F := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) V
  let Q := F (diagonal p)
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans he
  have hnorm (f : I → ℂ) : ‖F (diagonal f)‖=‖f‖ := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply,l2_opNorm_unitary_conj_eq V.property,Matrix.l2_opNorm_diagonal]
  have hQ : ‖Q‖ ≤ 1 := (hnorm p).le.trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hp i).le)
  have hQR : ‖Q-R‖ ≤ δ := (norm_sub_rev ..).le.trans he
  have h₂ : ‖Q*Q-1‖ ≤ 2*δ := by
    rw [←hR,show Q*Q-R*R=Q*(Q-R)+(Q-R)*R by noncomm_ring]
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    have hh₁ := mul_le_mul hQ hQR (norm_nonneg _) zero_le_one
    have hh₂ := mul_le_mul hQR hRn (norm_nonneg _) hδ₀
    linarith only [hh₁,hh₂]
  have hpoint : ‖fun i => p i*p i-1‖ ≤ 2*δ := by
    rw [←hnorm,←Matrix.diagonal_sub,Matrix.diagonal_one,map_sub,←Matrix.diagonal_mul_diagonal,map_mul,map_one]
    exact h₂
  choose s hs hclose using fun i => root_packet_sign (hp i) ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*δ)).mp hpoint i)
  let S := F (diagonal s)
  have hS : S*S=1 := by
    change F (diagonal s)*F (diagonal s)=1
    rw [←map_mul,Matrix.diagonal_mul_diagonal]
    have h (i) : s i*s i=1 := by rcases hs i with hh|hh <;> simp [hh]
    rw [show (fun i => s i*s i)=fun _ => 1 from funext h,Matrix.diagonal_one,map_one]
  have hSn : ‖S‖ ≤ 1 := (hnorm s).le.trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rcases hs i with h|h <;> simp [h])
  have hQS : ‖Q-S‖ ≤ 3*(2*δ)/4 := by
    dsimp only [Q,S]
    rw [←map_sub,Matrix.diagonal_sub,hnorm]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0≤3*(2*δ)/4)).mpr hclose
  have hRS : ‖R-S‖ < 1 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub R Q S
    change ‖R-Q‖ ≤ δ at he
    linarith only [he,hQS,hh,hδ]
  let L := (2:ℝ)⁻¹ • S
  have hi : (S+S)*L=1 := by
    rw [←two_smul ℝ]
    dsimp only [L]
    rw [smul_mul_smul_comm,hS]
    norm_num
  have hi' : L*(S+S)=1 := by
    rw [←two_smul ℝ]
    dsimp only [L]
    rw [smul_mul_smul_comm,hS]
    norm_num
  have hL : ‖L‖ ≤ 1 := by
    change ‖(2:ℝ)⁻¹ • S‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(2:ℝ)⁻¹)]
    linarith only [hSn]
  have htr := equal_trace_of_perturbation hR hS hi hi' hL hRS
  refine ⟨s,hs,hclose,htr.trans ?_⟩
  dsimp only [S,F]
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,V.property.1,one_mul,Matrix.trace_diagonal]

/-- A reflection within one third of a product unitary on two even-dimensional
factors has even negative multiplicity. The target's eigenbasis is arbitrary. -/
theorem product_fit_even {m n : ℕ} [NeZero m] [NeZero n] (hm : Even m) (hn : Even n)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ) (hR : R*R=1) (hRn : ‖R‖ ≤ 1)
    (Q : unitaryGroup (Fin m × Fin n) ℂ) (hQ : Q.val=A ⊗ₖ B) {δ : ℝ}
    (hδ : δ<1/3) (hfit : ‖R-Q.val‖ ≤ δ) (r : ℕ) (ht : R.trace=(m:ℂ)*n-2*r) : Even r := by
  obtain ⟨V,p,hp,hd⟩ := unitary_phase_basis Q
  have hb : Q.val=V.val*diagonal p*star V.val := by
    rw [←hd,show V.val*(star V.val*Q.val*V.val)*star V.val=(V.val*star V.val)*Q.val*(V.val*star V.val) by
      simp only [mul_assoc],V.property.2,one_mul,mul_one]
  obtain ⟨s,hs,hclose,htr⟩ := rounded_packet R hR hRn V p hp hδ (hb ▸ hfit)
  obtain ⟨a,b,τ,htab⟩ := tensor_product_packet A B p V (hQ.symm.trans hb)
  apply even_count_of_product_shadow a b (fun i j => s (τ (i,j))) (by linarith only [hδ] : 3*(2*δ)/4<1/2)
    (fun i j => (htab i j) ▸ hp (τ (i,j))) (fun i j => hs (τ (i,j)))
    (fun i j => (htab i j) ▸ hclose (τ (i,j))) r _ (by simpa using hm) (by simpa using hn)
  rw [Fintype.card_fin,Fintype.card_fin,←ht,htr,←Fintype.sum_prod_type (fun ij => s (τ ij))]
  exact (Equiv.sum_comp τ s).symm

#print axioms product_fit_even
end
end GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
