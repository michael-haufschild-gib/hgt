import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Scale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical
import GaloisForLFunctions.HTGeometry.ContinuousCircuitMetricEntropyLaw

/-! # Linearized phases on the full register

The operator error is paid from the spectral spread at the base
field. The product of the timing adjustment and the field change
is charged separately. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open Dephasing.PairedFields
variable {n : ℕ}
open Repulsion UniformResponse
open private wave from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open private phase_lipschitz from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.PhaseStability

def shiftField (x y : Coeff n) (t z : ℝ) := x+(z/t) • y

def lineValue (x y : Coeff n) (i : Index n) :=
  ∑ l, y l*localValue x l i

def affinePhase (x y : Coeff n) (t a u z : ℝ) (i : Index n) : ℂ :=
  Complex.exp (-(Complex.I * ((((t+u)*energies x i+z*(a*energies x i+lineValue x y i)):ℝ):ℂ)))

def affineUnitary (x y : Coeff n) (t a u z : ℝ) :=
  let V := (generator x).2.isHermitian.eigenvectorUnitary.val
  V*diagonal (affinePhase x y t a u z)*star V

private theorem linear (x y : Coeff n) (t z : ℝ) (i : Index n) :
    diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
      (generator (shiftField x y t z)).val i = energies x i+z/t*lineValue x y i := by
  have h : energies x i=∑ l, x l*localValue x l i :=
    FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) i
  rw [diagonal_form,h,lineValue,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  simp only [shiftField,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

theorem lineValue_bound (x y : Coeff n) (i : Index n) : |lineValue x y i| ≤ mass y := by
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro l _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (local_bound x l i)

private theorem cross_term (x y : Coeff n) (t a u z : ℝ)
    (hc : |(t+a*z+u)*(z/t)-z| *mass y ≤ 1/160) :
    ‖diagonalPrediction (generator x).2.isHermitian.eigenvectorUnitary
      (generator (shiftField x y t z)).val (t+a*z+u) - affineUnitary x y t a u z‖ ≤ 1/160 := by
  let V := (generator x).2.isHermitian.eigenvectorUnitary
  let g := diagonalEnergy V (generator (shiftField x y t z)).val
  change ‖V.val*diagonal (fun i => wave (t+a*z+u) (g i))*star V.val -
    V.val*diagonal (affinePhase x y t a u z)*star V.val‖ ≤ _
  rw [←Matrix.sub_mul,←Matrix.mul_sub,l2_opNorm_unitary_conj_eq V.2,
    Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/160)).mpr
  intro i
  have hg : g i = energies x i+z/t*lineValue x y i := linear x y t z i
  rw [hg]
  let b := energies x i
  let v := lineValue x y i
  let m := (t+a*z+u)*(b+z/t*v)
  let w := (t+u)*b+z*(a*b+v)
  have h := phase_lipschitz 1 m w
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_one,one_mul,
    Complex.ofReal_one,one_mul,one_mul] at h
  have he : m-w=((t+a*z+u)*(z/t)-z)*v := by unfold m w; ring
  rw [he,abs_mul] at h
  have hm : (m:ℂ)=((t+a*z+u:ℝ):ℂ)*((b+z/t*v:ℝ):ℂ) := Complex.ofReal_mul _ _
  rw [hm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (lineValue_bound x y i) (abs_nonneg _)).trans hc)

private theorem hs_to_op {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (h : hsNormSq A ≤ (1/160:ℝ)^2) : ‖A‖ ≤ 1/160 := by
  apply (l2_opNorm_le_hsNorm A).trans
  apply (sq_le_sq₀ (hsNorm_nonneg A) (by norm_num : (0:ℝ) ≤ 1/160)).mp
  rw [hsNorm_sq,Finset.sum_comm]
  exact h

theorem approximation (x y : Coeff n)
    (hx : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hy : mass y ≤ ((2:ℝ)^(n+2))^2) {t a u B M z : ℝ}
    (hm : 1 ≤ M) (hb : 1 ≤ B)
    (ht : ((2:ℝ)^(n+2))^20*(M*B^2) ≤ t)
    (hz : z ∈ Set.Icc (0:ℝ) B) (ha : |a|+|u| ≤ M) :
    ‖unitaryEvolution (generator (shiftField x y t z)).val (t+a*z+u) -
      affineUnitary x y t a u z‖ ≤ 1/80 := by
  let D := (2:ℝ)^(n+2)
  have hD : 0 < D := by unfold D; positivity
  have hd : 4 ≤ D := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hp,he,hc⟩ := scaled hd hm hb ht hz ha
  have hterm := cross_term x y t a u z
    ((mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans hc)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (diagonalPrediction
    (generator x).2.isHermitian.eigenvectorUnitary (generator (shiftField x y t z)).val (t+a*z+u)) _).trans
  apply le_trans (b:=1/160+1/160) _ (by norm_num)
  refine add_le_add (hs_to_op _ ?_) hterm
  let v := (z/t) • y
  let s := t+a*z+u
  have hp' := (paired x v s).trans (mul_le_mul_of_nonneg_left (hx v) (by positivity))
  have hv : mass v ≤ z/t*D^2 := by
    have hpos := div_nonneg hz.1 hp.le
    simpa only [mass,v,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hpos,Finset.mul_sum]
      using mul_le_mul_of_nonneg_left hy hpos
  have hrate : rate n ≤ D^5 := by
    have hK : ((n+2:ℕ):ℝ) ≤ D := by unfold D; exact_mod_cast Nat.lt_two_pow_self.le
    rw [show 5=2+3 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 3) (sq_nonneg _)
  apply ((le_add_of_nonneg_right (show 0 ≤ predictionError (generator x)
    (generator (x-v)) s from hsNormSq_nonneg _)).trans hp').trans
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_left (mul_le_mul hrate
    (pow_le_pow_left₀ (show 0 ≤ mass v from sum_nonneg fun _ _ => abs_nonneg _) hv 2)
    (sq_nonneg _) (by positivity)) (by positivity)

#print axioms approximation

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
