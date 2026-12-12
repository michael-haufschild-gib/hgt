import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Profile
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Approximation

/-! # Independent phase controls on the reliable levels

A Gibbs determinant is an average over spectral row selections.
Discard the rows of large curvature before inverting the minor.
One constant column allows for a common projective phase. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda

def response (hq : q ≤ n+2) (x : Coeff n) (i : Index n) (j : Fin q) :=
  if j.val=0 then (1:ℝ) else 1-localValue x (.inl (site hq j,2)) i

theorem response_bound (hq : q ≤ n+2) (x : Coeff n) (i : Index n) (j : Fin q) :
    |response hq x i j| ≤ 2 := by
  rw [response]
  split
  · norm_num
  exact (abs_sub ..).trans ((add_le_add (abs_one.le) (local_bound ..)).trans_eq (by norm_num))

private theorem read_column (hq : q ≤ n+2) (x : Coeff n) (i : Index n) (j : Fin q) :
    (frame (generator x) (column hq j) i i).re=response hq x i j := by
  let U := (generator x).2.isHermitian.eigenvectorUnitary
  have h : U.valᴴ*U.val=1 := U.2.1
  change ((U.valᴴ*column hq j*U.val) i i).re = _
  rw [column,response]
  split
  · rw [mul_one,h,Matrix.one_apply_eq,Complex.one_re]
  rw [mul_sub,mul_one,sub_mul,h,Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re]
  rfl

def populations (x : Coeff n) (B : ℝ) (i : Fin q) :=
  probability x (temperature B i)

theorem profile_eq (hq : q ≤ n+2) (B : ℝ) (x : Coeff n) :
    profile hq B x=averageMatrix (populations x B) (response hq x) := by
  ext i j
  let β := temperature B i
  let A := generator x
  change inserted A.val (column hq j) β/denominator A.val β =
    ∑ k, probability x β k*response hq x k j
  rw [inserted,trace_weighted A.2.isHermitian,denominator_eq A.2.isHermitian,Complex.re_sum,
    Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←read_column,probability,div_mul_eq_mul_div]
  rfl

def toll (q : ℕ) := tiny (q^29+2)

theorem toll_pos (q : ℕ) : 0 < toll q := tiny_pos _

theorem room_size (L : ℕ) :
    ∀ᶠ K : ℕ in atTop, (2:ℝ)^(block K^30) ≤ room L K := by
  filter_upwards [block_large (16*(L+1)),block_left] with K h hk
  unfold room
  apply pow_le_pow_right₀ (by norm_num)
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 16)).mpr
  apply le_trans (b:=K/(L+1)) _ (Nat.le_succ _)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < L+1)).mpr
  rw [mul_assoc]
  exact ((Nat.mul_le_mul_left _ h).trans_eq (pow_succ _ 30).symm).trans hk

theorem cost_bound {K : ℕ} {R : ℝ} (h : 1024 ≤ q) (ht : K ≤ q^32)
    (hr : (2:ℝ)^(q^30) ≤ R) :
    (K:ℝ)*capacity q ≤ R*toll q := by
  have hq : 0 < q := by omega
  have hk : (K:ℝ) ≤ 2^(q*32) := by
    rw [pow_mul]
    exact_mod_cast ht.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 32)
  have hc : capacity q ≤ 2^(q*q+q) := by
    rw [capacity,pow_add]
    exact mul_le_mul_of_nonneg_right (factorial_bound q) (by positivity)
  have he : q*32+(q*q+q)+(q^29+2) ≤ q^30 := by
    have h₁ : q ≤ q^29 := Nat.le_self_pow (by norm_num) _
    have h₂ : q*q ≤ q^29 := (sq q).symm.le.trans (Nat.pow_le_pow_right hq (by norm_num))
    have hh := Nat.mul_le_mul_right (q^29) h
    rw [pow_succ']
    omega
  rw [toll,tiny,mul_one_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hk hc (by unfold capacity;positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ 2^(q^29+2))).trans
  rw [←pow_add,←pow_add]
  exact (pow_le_pow_right₀ (by norm_num) he).trans hr

private theorem defect_price {K : ℕ} {R : ℝ} (h : q ≤ K) (hr : 2 ≤ R)
    (hc : (K:ℝ)*capacity q ≤ R*toll q) :
    toll q + (q*(1/R^7))*capacity q < tiny (q^29) := by
  have hp : 0 < R := by linarith only [hr]
  have hh : (q:ℝ)*capacity q ≤ R*toll q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by unfold capacity;positivity)).trans hc
  have h' : R ≤ R^7 := le_self_pow₀ (by linarith only [hr]) (by norm_num)
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (tiny_gap (a:=q^29) (b:=q^29+2) le_rfl)
  rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (tiny _)]
  exact hh.trans (mul_le_mul_of_nonneg_right h' (toll_pos _).le)

/-- The chosen rows work at every clock and for every direction.
The perturbation budget and the conditioning bound are simultaneous. -/
def Selected (hq : q ≤ n+2) (x : Coeff n) (R : ℝ) :=
  ∃ f : Fin q → Index n, toll q < |(rows (response hq x) f).det| ∧
    ∀ T : ℝ, 2^(n+2) ≤ T*R → ∀ t : ℝ, |t| ≤ 2*T →
      ∀ y : Coeff n, mass y ≤ R^2/T → ∀ j : Fin q,
        phaseError (generator x).2.isHermitian.eigenvectorUnitary
          (generator (x+y)) t (f j) ≤ 1/R

theorem select_minor {x : Coeff n} {R : ℝ} (hq : q ≤ n+2)
    (hB : 1 ≤ B) (hb : B ≤ q) (hr : 2 ≤ R)
    (hc : ((n+2:ℕ):ℝ)*capacity q ≤ R*toll q)
    (hg : reliable x B R) (hp : tiny (q^29) < |(profile hq B x).det|) :
    Selected hq x R := by
  obtain ⟨S,hs,he⟩ := hg
  have hdet := (defect_price hq hr hc).trans hp
  rw [profile_eq] at hdet
  obtain ⟨f,hf,hd⟩ := select_rows S (populations x B) (response hq x)
    (fun _ _ => (probability_pos ..).le) (fun _ => probabilities ..)
    (response_bound hq x) (toll_pos q).le
    (fun i => hs _ (temperature_bounds hB hb i).1) hdet
  exact ⟨f,hd,fun T hT t ht y hy j => he T hT t ht y hy _ (hf j)⟩

theorem gaussian_selection :
    ∃ L : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let x := draw (k+1) ω
      let q := block K
      let R := room L K
      Genuine x ∧ 2 ≤ R ∧ 2^K ≤ original x*R ∧
        (K:ℝ)*capacity q ≤ R*toll q ∧ ∃ hq : q ≤ K, Selected hq x R := by
  obtain ⟨b,_,L,ht⟩ := gaussian_thermal
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left ..
  obtain ⟨d,hd⟩ := exists_nat_gt B
  have ha := tendsto_add_atTop_nat 3
  refine ⟨L,?_⟩
  filter_upwards [ht,gaussian_profile hB] with ω hω hp
  filter_upwards [hω,hp,ha.eventually block_left,ha.eventually (block_large 1024),
    ha.eventually (block_large d),ha.eventually (room_size L)] with k hx hg hh h hid hr
  have hq := (Nat.le_self_pow (by norm_num : 31 ≠ 0) (block (k+3))).trans hh
  have hc := cost_bound h (block_right _) hr
  obtain ⟨hgen,hR,hσ,S,hs,he⟩ := hx
  exact ⟨hgen,hR,hσ,hc,hq,select_minor hq hB (hd.le.trans (Nat.cast_le.mpr hid)) hR hc
    ⟨S,fun β hβ => hs β ((le_max_right ..).trans hβ),he⟩ (hg hq)⟩

#print axioms profile_eq
#print axioms cost_bound
#print axioms select_minor
#print axioms gaussian_selection

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
