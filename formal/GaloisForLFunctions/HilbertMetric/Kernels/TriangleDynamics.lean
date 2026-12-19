import GaloisForLFunctions.HilbertMetric.Kernels.TriangleStates

/-!
# Dynamics in six coordinates

Two fresh scalar inputs enter at the first pair. The second pair is
the previous first pair. One more step acts on the third pair by a
two-by-two matrix whose determinant equals the measured tilt.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

def chart (r : ℝ) : State (readings r) →ₗ[ℝ] Six :=
  (readings r).liftQ (store r) fun x hx => (stored_iff r x).mpr hx

theorem chart_mk (r : ℝ) (x : VectorPolys Label) :
    chart r ((readings r).mkQ x) = store r x := rfl

theorem chart_bijective (r : ℝ) : Function.Bijective (chart r) := by
  have hi : Function.Injective (chart r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x,rfl⟩ := (readings r).mkQ_surjective y
    rw [chart_mk,stored_iff] at hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  refine ⟨hi,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj hi]
  change loss (liftLaw (system r)) = finrank ℝ Six
  simp only [volume_loss,Six,Duo,finrank_prod,finrank_self]

def stepSix (r : ℝ) : End ℝ Six where
  toFun p := (0,p.1,p.2.1.2,p.2.2.1-r*p.2.1.1)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,add_zero,mul_add,add_sub_add_comm]
  map_smul' t p := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Prod.smul_mk,smul_zero,
      smul_eq_mul]
    rw [mul_sub,mul_left_comm t r]

theorem chart_step (r : ℝ) (y : State (readings r)) :
    chart r (advance (depth_four r) y) = stepSix r (chart r y) := by
  obtain ⟨x,rfl⟩ := (readings r).mkQ_surjective y
  have hd : diff ((X:ℝ[X]) • x) = X*diff x := by
    rw [diff_def,diff_def,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]
  have he : secondDiff ((X:ℝ[X]) • x) = X*secondDiff x := by
    rw [second_def,second_def,hd,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_sub,mul_sub]
  rw [advance_mk,chart_mk,chart_mk]
  simp only [store,stepSix,LinearMap.coe_mk,AddHom.coe_mk,he,hd,coeff_X_mul_zero,coeff_X_mul]
  rfl

def pairIn (a : Label → ℝ) : Duo := (a 1-a 0,a 2-a 1-(a 1-a 0))

theorem chart_input (r : ℝ) (a : Label → ℝ) :
    chart r (input (readings r) a) = (pairIn a,0,0) := by
  rw [input_mk,chart_mk]
  simp [store,diff_def,second_def,letter,coeff_C,pairIn]

def send (b : Duo) : Label → ℝ := ![0,b.1,b.1+b.1+b.2]

theorem pair_send (b : Duo) : pairIn (send b) = b := by
  apply Prod.ext <;> simp [pairIn,send]
  ring

end Triangle

end
end HilbertMetric.PolynomialFrame
