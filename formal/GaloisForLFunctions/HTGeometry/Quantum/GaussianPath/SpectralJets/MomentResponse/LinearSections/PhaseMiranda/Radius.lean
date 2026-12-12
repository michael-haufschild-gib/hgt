import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Index
import GaloisForLFunctions.HTGeometry.DirectionalVandermondeQuantitativePhaseJet
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Jacobian
import GaloisForLFunctions.HTGeometry.LieTrotterProduct
import GaloisForLFunctions.HTGeometry.OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw

/-! # Inverting a moment matrix with a determinant floor -/

open _root_.Matrix Finset
open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}

abbrev SquareR (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def invert (A : SquareR d) (b y : Inputs d) :=
  (A.adjugate *ᵥ (y-b)) / (fun _ => A.det)

theorem smooth_invert (A : SquareR d) (b : Inputs d) :
    ContDiff ℝ 1 (invert A b) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun y : Inputs d => (∑ j, A.adjugate i j * (y j - b j)) / A.det)
  apply ContDiff.div_const
  apply ContDiff.sum
  exact fun j _ => contDiff_const.mul ((contDiff_apply ℝ ℝ j).sub contDiff_const)

/-- Real cofactors inherit the complex determinant bound. -/
theorem cofactors (A : SquareR d) (hB : 1 ≤ B)
    (ha : ∀ i j, |A i j| ≤ B) (i j : Fin d) :
    |A.adjugate i j| ≤ d.factorial * B ^ d := by
  have h (k l : Fin d) : ‖Complex.ofRealHom.mapMatrix A k l‖ ≤ B := by
    change ‖(A k l:ℂ)‖ ≤ B
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha k l
  have hh := norm_adjugate_apply_le_factorial_mul_pow _ hB h i j
  rw [←RingHom.map_adjugate] at hh
  change ‖(A.adjugate i j:ℂ)‖ ≤ _ at hh
  rwa [Complex.norm_real,Real.norm_eq_abs] at hh

theorem mul_cap (A : SquareR d) {L r : ℝ} (hL : 0 ≤ L) (ha : ∀ i j, |A i j| ≤ L)
    {z : Inputs d} (hz : z ∈ box d r) (i : Fin d) : |(A *ᵥ z) i| ≤ d*L*r := by
  refine (abs_sum_le_sum_abs (fun j => A i j*z j) Finset.univ).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, L*r := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i j) (hz j) (abs_nonneg _) hL
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

/-- Any vector within R of the affine prediction has inverse
within half the input radius at the stated determinant scale. -/
theorem recover (A : SquareR d) {b y x : Inputs d} {L R : ℝ}
    (hp : 0 < ρ) (hB : 1 ≤ B) (ha : ∀ i j, |A i j| ≤ B)
    (hl : 0 < L) (hd : L ≤ |A.det|)
    (hr : d*(d.factorial*B^d)*R ≤ ρ/2*L)
    (he : ∀ i, |y i - b i - (A *ᵥ x) i| ≤ R)
    (i : Fin d) : |invert A b y i - x i| ≤ ρ/2 := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hdet := hl.trans_le hd
  have hz : y-b-A *ᵥ x ∈ box d R := he
  have h := mul_cap A.adjugate (by positivity) (cofactors A hB ha) hz i
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [invert,Pi.div_apply,div_sub' (abs_pos.mp hdet),abs_div,div_le_iff₀ hdet]
  exact h.trans (hr.trans (mul_le_mul_of_nonneg_left hd (half_pos hp).le))

#print axioms recover

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Quantitative stability of the moment coordinates

Normalize all traces by the Hilbert dimension. The Taylor loss
then depends on the field count and the Hamiltonian norm alone. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
open private norm_pow_sub_pow_le from GaloisForLFunctions.HTGeometry.LieTrotterProduct
open private price from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Jacobian
variable [NeZero D]

def size (d : ℕ) (B : ℝ) := ((2*d:ℕ):ℝ)*B^(2*d)

def slope (A H : Mat D) (Z : Fin d → Mat D) : SquareR d :=
  (D:ℝ)⁻¹ • (secant A H Z).map Complex.re

def average (d : ℕ) (H : Mat D) : Inputs d := fun i => observable d H i / (D:ℝ)

theorem floor_slope {H : Mat D} {Z : Fin d → Mat D} {L : ℝ}
    (hh : H.IsHermitian) (hz : ∀ i, (Z i).IsHermitian)
    (hf : (D:ℝ)^d*L ≤ ‖(block H Z).det‖) : L ≤ |(slope H H Z).det| := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have h' : |((secant H H Z).map Complex.re).det| = ‖(secant H H Z).det‖ := by
    have h := RingHom.map_det Complex.ofRealHom ((secant H H Z).map Complex.re)
    rw [secant_real hh hz] at h
    rw [←h]
    exact (Complex.norm_real _).symm
  rw [slope,Matrix.det_smul,Fintype.card_fin,abs_mul,abs_pow,abs_inv,
    abs_of_pos hd,h',inv_pow,le_inv_mul_iff₀ (by positivity)]
  exact hf.trans (price H Z)

omit [NeZero D] in
theorem average_diff (H : Mat D) (Z : Fin d → Mat D) (x : Inputs d) :
    average d (affine H Z x)-average d H = slope (affine H Z x) H Z *ᵥ x := by
  have h₀ : affine H Z 0 = H := by simp [affine]
  have he := secant_apply H Z x 0
  rw [h₀,show embed (0:Inputs d) = 0 from by ext; simp [embed],sub_zero] at he
  funext i
  rw [slope,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    average,average,←sub_div,div_eq_inv_mul]
  congr 1
  have h := congrArg Complex.re (he i)
  simpa only [observable,Matrix.mulVec,dotProduct,embed,Complex.re_sum,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Matrix.map_apply]
    using h.symm

omit [NeZero D] in
private theorem trace_price (A : Mat D) : ‖trace A‖ ≤ D*‖A‖ := by
  simpa only [Fintype.card_fin] using norm_trace_le_card_mul_l2_opNorm A

private theorem each_power {A : Mat D} (hb : 1 ≤ B) (ha : ‖A‖ ≤ B)
    {k : ℕ} (hk : k ≤ 2*d) : ‖A^k‖ ≤ B^(2*d) :=
  (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) ha _).trans
    (pow_le_pow_right₀ hb hk))

private theorem power_diff {A H : Mat D} (hb : 1 ≤ B) (ha : ‖A‖ ≤ B) (hh : ‖H‖ ≤ B)
    {k : ℕ} (hk : k ≤ 2*d) : ‖A^k-H^k‖ ≤ size d B*‖A-H‖ := by
  have h₀ := zero_le_one.trans hb
  exact (norm_pow_sub_pow_le hb ha hh k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hk) (pow_le_pow_right₀ hb hk) (by positivity) (by positivity))
    (norm_nonneg _))

theorem slope_cap {H : Mat D} {Z : Fin d → Mat D} (hb : 1 ≤ B)
    (hh : ‖H‖ ≤ B) (hz : ∀ i, ‖Z i‖ ≤ 1) (i j : Fin d) :
    |slope H H Z i j| ≤ size d B := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have h₀ := zero_le_one.trans hb
  have h : ‖H^(2*i.val+1)*Z j‖ ≤ B^(2*d) :=
    (norm_mul_le ..).trans ((mul_le_mul (each_power hb hh (by omega)) (hz j)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  rw [slope,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hd,
    inv_mul_le_iff₀ hd,secant,Matrix.of_apply,cyclic]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul (Nat.cast_le.mpr (show 2*i.val+1+1 ≤ 2*d by omega))
    ((trace_price _).trans (mul_le_mul_of_nonneg_left h hd.le)) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold size; ring)

private theorem term_bound {A H Z : Mat D} (hb : 1 ≤ B) (ha : ‖A‖ ≤ B) (hh : ‖H‖ ≤ B)
    (hz : ‖Z‖ ≤ 1) {k l : ℕ} (hk : k ≤ 2*d) (hl : l ≤ 2*d) :
    ‖trace (A^k*Z*H^l) - trace (H^k*Z*H^l)‖ ≤
      D * (size d B*‖A-H‖*B^(2*d)) := by
  have h₀ := zero_le_one.trans hb
  have hs : 0 ≤ size d B := by unfold size; positivity
  rw [←trace_sub,←Matrix.sub_mul,←Matrix.sub_mul]
  apply (trace_price _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_mul_le ..).trans
  refine mul_le_mul ?_ (each_power hb hh hl) (norm_nonneg _) (by positivity)
  exact (norm_mul_le ..).trans ((mul_le_mul (power_diff hb ha hh hk) hz
    (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

theorem slope_diff {A H : Mat D} {Z : Fin d → Mat D} (hb : 1 ≤ B)
    (ha : ‖A‖ ≤ B) (hh : ‖H‖ ≤ B) (hz : ∀ i, ‖Z i‖ ≤ 1) (i j : Fin d) :
    |(slope A H Z-slope H H Z) i j| ≤ (size d B)^2 * ‖A-H‖ := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have h₀ := zero_le_one.trans hb
  have hs : 0 ≤ size d B := by unfold size; positivity
  simp only [slope,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,←mul_sub,
    ←Complex.sub_re,abs_mul,abs_inv,abs_of_pos hd,inv_mul_le_iff₀ hd]
  apply (Complex.abs_re_le_norm _).trans
  rw [secant,secant,Matrix.of_apply,Matrix.of_apply,insertions,insertions,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun k hk => term_bound hb ha hh (hz j)
    (show 2*i.val+1-k ≤ 2*d by omega) (show k ≤ 2*d from by have := mem_range.mp hk; omega))).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show 2*i.val+1+1 ≤ 2*d by omega)) (by positivity)).trans_eq
  unfold size
  ring

omit [NeZero D] in
theorem perturbation {H : Mat D} {Z : Fin d → Mat D} (hp : 0 < ρ)
    (hz : ∀ i, ‖Z i‖ ≤ 1) {x : Inputs d} (hx : x ∈ box d ρ) :
    ‖affine H Z x-H‖ ≤ d*ρ := by
  rw [affine,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  have h (i) (_ : i ∈ Finset.univ) : ‖(x i:ℂ) • Z i‖ ≤ ρ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (hx i) (hz i) (norm_nonneg _) hp.le).trans_eq (mul_one _)
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

#print axioms floor_slope
#print axioms average_diff
#print axioms slope_diff

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## A field radius independent of the observation date

A single inverse-polynomial radius suffices for any fixed number
of target phases. The estimate also allows the number to grow. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}

def radius (K d : ℕ) := ((K:ℝ)^(40*(d+1)^2))⁻¹
def cutoff (K d : ℕ) := (1/(K:ℝ)^6)^(d^2)

variable {K : ℕ}

theorem radius_pos (hK : 2 ≤ K) : 0 < radius K d := by
  have h : 0 < K := by omega
  unfold radius
  positivity

theorem radius_le (hK : 2 ≤ K) : radius K d ≤ 1 := by
  unfold radius
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ K by omega)))

private def Q (K d : ℕ) := (K:ℝ)^(6*d+2)

private theorem Q_ge (hK : 2 ≤ K) : (K:ℝ) ≤ Q K d := by
  have h : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  exact (pow_one _).ge.trans (pow_le_pow_right₀ h (by omega : 1 ≤ 6*d+2))

private theorem size_price (hK : 2 ≤ K) (hd : d ≤ K) :
    size d ((K:ℝ)^3) ≤ Q K d := by
  have h : (2*d:ℕ) ≤ K^2 := by
    rw [sq]
    exact Nat.mul_le_mul hK hd
  unfold size Q
  rw [←pow_mul,pow_add,mul_comm ((K:ℝ)^(6*d)),show 3*(2*d) = 6*d by omega]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem Q_price (hK : 2 ≤ K) :
    Q K d^(d+7) * radius K d ≤ (1:ℝ)/2*cutoff K d := by
  have hk : 2 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 1 ≤ (K:ℝ) := by linarith
  have hk0 : 0 < (K:ℝ) := by linarith
  have h : 2 * Q K d^(d+7) * ((K:ℝ)^6)^(d^2) ≤ (K:ℝ)^(40*(d+1)^2) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (show 0 ≤ Q K d^(d+7) by unfold Q; positivity)) (by positivity)).trans
    unfold Q
    rw [←pow_mul,←pow_mul,mul_comm (K:ℝ),←pow_succ,←pow_add]
    exact pow_le_pow_right₀ hp (by nlinarith only [Nat.zero_le d,Nat.zero_le (d^2)])
  unfold radius cutoff
  rw [one_div,one_div,inv_pow]
  field_simp
  linarith only [h]

private theorem combine {v u a L : ℝ} (hq : 2 ≤ L)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (h₁ : v ≤ L) (h₂ : u ≤ L) (h₃ : a ≤ L) (hp : 0 ≤ ρ) :
    v*(a*u^d)*(u*ρ^2 + v*(u^2*(v*ρ))*ρ) ≤ L^(d+7)*ρ^2 := by
  have h₀ : 1 ≤ L := by linarith
  have hL : 0 ≤ L := by linarith
  have hh : L + L^4 ≤ L^5 := by
    have ht : L ≤ L^4 := (pow_one _).ge.trans (pow_le_pow_right₀ h₀ (by decide))
    rw [pow_succ L 4]
    nlinarith only [ht,mul_le_mul_of_nonneg_left hq (pow_nonneg hL 4)]
  calc
    _ ≤ L*(L*L^d)*(L*ρ^2 + L*(L^2*(L*ρ))*ρ) := by gcongr
    _ = L^(d+2)*(L+L^4)*ρ^2 := by rw [pow_add]; ring
    _ ≤ L^(d+2)*L^5*ρ^2 := by gcongr
    _ = L^(d+7)*ρ^2 := by rw [←pow_add]

theorem price_radius (hK : 2 ≤ K) (hd : d ≤ K) :
    let P := size d ((K:ℝ)^3)
    let r := radius K d
    d*(d.factorial*P^d)*(P*r^2+d*(P^2*(d*r))*r) ≤ r/2*cutoff K d := by
  intro P r
  have h : 2 ≤ (K:ℝ) := by exact_mod_cast hK
  have hq : 2 ≤ Q K d := h.trans (Q_ge hK)
  have h₁ : (d:ℝ) ≤ Q K d := (Nat.cast_le.mpr hd).trans (Q_ge hK)
  have h₂ : (d.factorial:ℝ) ≤ Q K d := by
    have h' : d.factorial ≤ K^d :=
      (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd _)
    have hk : 1 ≤ (K:ℝ) := by linarith
    exact (show (d.factorial:ℝ) ≤ (K:ℝ)^d by exact_mod_cast h').trans
      (pow_le_pow_right₀ hk (by omega : d ≤ 6*d+2))
  have hr : 0 < r := radius_pos hK
  have hp : 0 ≤ P := by dsimp [P,size]; positivity
  refine (combine hq (Nat.cast_nonneg _) hp (Nat.cast_nonneg _) h₁
    (size_price hK hd) h₂ hr.le).trans ?_
  rw [sq r,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (Q_price hK) hr.le).trans_eq (by ring)

variable [NeZero D]

theorem identify {H : Mat D} {Z : Fin d → Mat D}
    (hK : 2 ≤ K) (hd : d ≤ K) (hd' : 1 ≤ d)
    (hb : ‖H‖ ≤ (K:ℝ)^3) (hz : ∀ j, ‖Z j‖ ≤ 1)
    (hl : cutoff K d ≤ |(slope H H Z).det|)
    {x : Inputs d} (hx : x ∈ box d (radius K d))
    (hu : ‖affine H Z x‖ ≤ (K:ℝ)^3) {y : Inputs d}
    (hy : ∀ i, |y i-average d (affine H Z x) i| ≤ size d ((K:ℝ)^3)*(radius K d)^2) :
    ∀ i, |invert (slope H H Z) (average d H) y i-x i| ≤ radius K d/2 := by
  let B := (K:ℝ)^3
  let P := size d B
  let r := radius K d
  have h₀ : 1 ≤ B := one_le_pow₀ (by exact_mod_cast (show 1 ≤ K by omega))
  have h₁ : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ 2*d by omega)) (one_le_pow₀ h₀)
  have hr : 0 < r := radius_pos hK
  have hK' : 0 < K := by omega
  refine recover _ hr h₁ (slope_cap h₀ hb hz) (by unfold cutoff; positivity) hl
    (price_radius hK hd) ?_
  intro i
  let T := slope (affine H Z x) H Z
  let A := slope H H Z
  have h (i j) : |(T-A) i j| ≤ P^2*(d*r) :=
    (slope_diff h₀ hu hb hz i j).trans
      (mul_le_mul_of_nonneg_left (perturbation hr hz hx) (sq_nonneg _))
  have hh := mul_cap (T-A) (by positivity) h hx i
  have hdiff : ((T-A) *ᵥ x) i = average d (affine H Z x) i-average d H i-(A *ᵥ x) i := by
    rw [Matrix.sub_mulVec,Pi.sub_apply,show T *ᵥ x = _ from (average_diff H Z x).symm]
    rfl
  rw [hdiff] at hh
  have he : y i - average d H i - (A *ᵥ x) i =
      y i - average d (affine H Z x) i +
        (average d (affine H Z x) i - average d H i - (A *ᵥ x) i) := by ring
  change |y i-average d H i-(A *ᵥ x) i| ≤ _
  rw [he]
  exact (abs_add_le ..).trans (add_le_add (hy i) hh)

#print axioms identify

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
