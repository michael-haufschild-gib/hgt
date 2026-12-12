import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Vandermonde

/-! # Polarization on a finite grid

Rotate only longitudinal coordinates of two independent samples.
After multiplying each coordinate by twice the circle parameter,
the curve is quadratic and the central field is purely longitudinal.
Every sampled rotation preserves the original probability law. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open Polynomial Growth MeasureTheory
open Disorder (law mix)
variable {n : ℕ}

def first (n : ℕ) (w : ℂ) (i : Coordinates (n+2)) := if selected n i then w.re else 1
def second (n : ℕ) (w : ℂ) (i : Coordinates (n+2)) := if selected n i then w.im else 0

def turn (n : ℕ) (w : ℂ) := mix (first n w) (second n w)

private theorem unit {w : ℂ} (h : ‖w‖=1) : w.re^2+w.im^2=1 := by
  rw [sq,sq,←Complex.normSq_apply,←Complex.sq_norm,h,one_pow]

private theorem direction {w : ℂ} (h : ‖w‖=1) (i : Coordinates (n+2)) :
    first n w i^2 + second n w i^2 = 1 := by
  unfold first second
  split
  · exact unit h
  · norm_num

theorem turn_law (n : ℕ) {w : ℂ} (h : ‖w‖=1) :
    let μ := law (Coordinates (n+2))
    MeasurePreserving (turn n w) (μ.prod μ) μ :=
  Disorder.mix_law _ _ (direction h)

theorem turn_cost {w : ℂ} (h : ‖w‖=1) (x y : Coordinates (n+2) → ℝ) :
    Disorder.energy (turn n w (x,y)) ≤ Disorder.energy x+Disorder.energy y := by
  unfold Disorder.energy
  rw [←Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let a := first n w i
  let b := second n w i
  have hh : a^2+b^2 = 1 := direction h i
  change (a*x i+b*y i)^2 ≤ _
  have he : (a*x i+b*y i)^2 + (a*y i-b*x i)^2 =
      (a^2+b^2)*(x i^2+y i^2) := by ring
  rw [hh,one_mul] at he
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) he.le

private def curve (x y : Coordinates (n+2) → ℝ) (i : Coordinates (n+2)) : ℂ[X] :=
  if selected n i then
    C ((x i:ℂ)+Complex.I*y i) + C ((x i:ℂ)-Complex.I*y i)*X^2
  else C (2*(x i:ℂ))*X

private theorem quadratic (x y : Coordinates (n+2) → ℝ) (i : Coordinates (n+2)) :
    (curve x y i).natDegree ≤ 2 := by
  unfold curve
  split
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; norm_num
    · exact (natDegree_C_mul_le ..).trans_eq (natDegree_X_pow _)
  · apply (natDegree_C_mul_le ..).trans
    rw [natDegree_X]
    norm_num

private theorem multiplier_eq (w : ℂ) (hw : ‖w‖=1) (x y : ℝ) :
    (x:ℂ)+Complex.I*y + (x-Complex.I*y)*w^2 = 2*w*((w.re*x+w.im*y:ℝ):ℂ) := by
  let v := starRingEnd ℂ w
  have h₀ : w*v=1 := by
    unfold v
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  have h₁ : w+v = 2*(w.re:ℂ) := by
    unfold v
    apply Complex.ext <;> simp
    ring
  have h₂ : Complex.I*(v-w) = 2*(w.im:ℂ) := by
    unfold v
    apply Complex.ext <;> simp
    ring
  push_cast
  calc
    _ = w*((w+v)*x+Complex.I*(v-w)*y) := by
      linear_combination (-(x:ℂ) - Complex.I*y) * h₀
    _ = _ := by rw [h₁,h₂]; ring

private theorem at_circle (x y : Coordinates (n+2) → ℝ) (w : ℂ) (hw : ‖w‖=1)
    (i : Coordinates (n+2)) :
    (curve x y i).eval w = (2*w)*(turn n w (x,y) i:ℂ) := by
  simp only [curve,turn,mix,first,second]
  split
  · rw [eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X]
    exact multiplier_eq w hw _ _
  · rw [eval_mul,eval_C,eval_X,one_mul,zero_mul,add_zero]
    ring

def order (K : ℕ) := 2*K^2+1

theorem rotate (x y : Coordinates (n+2) → ℝ) (h : factors (x ∘ axis n)) :
    let K := n+2
    ∃ j ∈ range (order K),
      (target/4*(K:ℝ))^(K^2) <
        Disorder.value (test n) (turn n (root (order K)^j) (x,y)) := by
  intro K
  let p := along (test n) (curve x y)
  have hd : p.natDegree < order K := by
    have hh := along_degree (test_degree n) (quadratic x y)
    rw [Nat.mul_comm] at hh
    exact Nat.lt_succ_of_le hh
  obtain ⟨j,hj,hp⟩ := circle_sample p hd
  refine ⟨j,hj,?_⟩
  let w := root (order K)^j
  have hw : ‖w‖=1 := by rw [show w=root (order K)^j by rfl,norm_pow,root_norm,one_pow]
  have he (i) : (curve x y i).eval 0 =
      restrict n (fun l => (x l:ℂ)+Complex.I*y l) i := by
    unfold curve restrict
    split <;> simp
  change ‖p.eval 0‖ ≤ ‖p.eval w‖ at hp
  unfold p at hp
  rw [eval_along,eval_along] at hp
  simp_rw [he,at_circle x y w hw] at hp
  rw [test_homogeneous,norm_mul,norm_pow,norm_mul,hw,mul_one,Complex.norm_ofNat] at hp
  have hh := (centre x y h).trans hp
  change (target*(K:ℝ))^(K^2) ≤ 2^(K^2)*Disorder.value (test n) (turn n w (x,y)) at hh
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^(K^2))
  rw [←mul_pow]
  apply lt_of_lt_of_le _ hh
  have ht := target_pos
  have hk : 0 < (K:ℝ) := by unfold K; positivity
  exact pow_lt_pow_left₀ (by linarith only [mul_pos ht hk]) (by positivity)
    (by unfold K; positivity)

#print axioms turn_law
#print axioms rotate

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
