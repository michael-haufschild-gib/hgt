import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Compression
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Tubes

/-! # Simultaneous diagonal accuracy at selected energies

A normalized trace against the target on the selected columns has
score one. The score deficit is half their mean squared error. This
gives a small exceptional set even for a repeated list of columns. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open DiagonalSynthesis
variable {K d : ℕ}

abbrev Label (K : ℕ) := Fin K → Bool
abbrev Basis (K : ℕ) := unitaryGroup (Label K) ℂ

def coordinates (B : Basis K) (Y : Register K) := star B.val * Y * B.val

theorem coordinates_norm (B : Basis K) (Y : Register K) : ‖coordinates B Y‖ = ‖Y‖ := by
  rw [coordinates,CStarRing.norm_mul_mem_unitary _ B.2,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem B.2)]

theorem coordinates_unitary (B : Basis K) {Y : Register K} (hY : Y ∈ unitary (Register K)) :
    coordinates B Y ∈ unitary (Register K) :=
  mul_mem (mul_mem (Unitary.star_mem B.2) hY) B.2

private theorem column_bound {X Y : Register K} (hx : X ∈ unitary (Register K))
    (hy : Y ∈ unitary (Register K)) (i : Label K) :
    ‖X i i-Y i i‖^2 ≤ 2*(1-((star X * Y) i i).re) := by
  have he : star (X-Y) * (X-Y) = 1 - star Y * X - star X * Y + 1 := by
    rw [star_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(Unitary.mem_iff.mp hx).1,
      (Unitary.mem_iff.mp hy).1]
    abel
  have hh : ‖X i i-Y i i‖^2 ≤ ((star (X-Y)*(X-Y)) i i).re := by
    rw [Matrix.mul_apply,Complex.re_sum]
    simp only [Matrix.star_apply,Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,
      Complex.ofReal_re,Matrix.sub_apply]
    exact single_le_sum (f:=fun j => ‖X j i-Y j i‖^2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [he,show star Y * X = star (star X*Y) by rw [star_mul,star_star],Matrix.add_apply,
    Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.star_apply,Complex.star_def,
    Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.conj_re,Complex.one_re] at hh
  linarith only [hh]

def score (f : Fin d → Label K) (B : Basis K) (X : Register K) : Register K →ₗ[ℝ] ℝ where
  toFun Y := (∑ j, ((star (coordinates B X)*coordinates B Y) (f j) (f j)).re)/(d:ℝ)
  map_add' Y Z := by
    simp only [coordinates,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Complex.add_re,
      sum_add_distrib,add_div]
  map_smul' a Y := by
    simp only [RingHom.id_apply,coordinates,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Complex.smul_re,
      smul_eq_mul,←Finset.mul_sum,mul_div_assoc]

theorem score_bound (hd : 0 < d) (f : Fin d → Label K) (B : Basis K)
    {X : Register K} (hx : X ∈ unitary (Register K)) (Y : Register K) :
    score f B X Y ≤ ‖Y‖ := by
  let Z := star (coordinates B X)*coordinates B Y
  have hz : ‖Z‖ = ‖Y‖ := by
    unfold Z
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (coordinates_unitary B hx)),
      coordinates_norm]
  change (∑ j, (Z (f j) (f j)).re)/(d:ℝ) ≤ _
  rw [div_le_iff₀ (by positivity)]
  have hh (j) : (Z (f j) (f j)).re ≤ ‖Y‖ :=
    (Complex.re_le_norm _).trans ((norm_entry_le_l2_opNorm _ _ _).trans_eq hz)
  apply (sum_le_sum fun i _ => hh i).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem score_full (hd : 0 < d) (f : Fin d → Label K) (B : Basis K)
    {X : Register K} (hx : X ∈ unitary (Register K)) : score f B X X = 1 := by
  change (∑ j, ((star (coordinates B X)*coordinates B X) (f j) (f j)).re)/(d:ℝ) = 1
  rw [(Unitary.mem_iff.mp (coordinates_unitary B hx)).1]
  simp only [Matrix.one_apply_eq,Complex.one_re,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,div_self (by positivity : (d:ℝ)≠0)]

theorem few_failures (hd : 0 < d) (f : Fin d → Label K) (B : Basis K) {X W : Register K}
    (hx : X ∈ unitary (Register K)) (hw : W ∈ unitary (Register K))
    (hh : 1-score f B X W ≤ 1/6400) :
    ∃ R : Finset (Fin d), R.card ≤ d/16 ∧ ∀ j ∉ R,
      ‖coordinates B X (f j) (f j)-coordinates B W (f j) (f j)‖ ≤ 1/10 := by
  let Z := star (coordinates B X)*coordinates B W
  let e (i : Fin d) := ‖coordinates B X (f i) (f i)-coordinates B W (f i) (f i)‖
  let R := univ.filter fun j => 1/10 < e j
  refine ⟨R,?_,fun j hj => le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have he : (R.card:ℝ)*(1/100) ≤ ∑ j, e j^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _))
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun j hj => by nlinarith only [(mem_filter.mp hj).2]
  have hi (j) : e j^2 ≤ 2*(1-(Z (f j) (f j)).re) :=
    column_bound (coordinates_unitary B hx) (coordinates_unitary B hw) (f j)
  have h := he.trans (sum_le_sum fun j _ => hi j)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  change 1-(∑ j, (Z (f j) (f j)).re)/(d:ℝ) ≤ 1/6400 at hh
  have h₁ := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp
    (show 1-1/6400 ≤ (∑ j, (Z (f j) (f j)).re)/(d:ℝ) by linarith only [hh])
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  exact_mod_cast (by linarith only [h,h₁,Nat.cast_nonneg (α:=ℝ) d] : (R.card:ℝ)*16 ≤ (d:ℝ))

#print axioms few_failures

end
end GaloisForLFunctions.HTGeometry.ProductFrames
