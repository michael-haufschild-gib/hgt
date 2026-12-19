import GaloisForLFunctions.HilbertMetric.Kernels.TriangleDynamics

/-!
# The shift alone forgets the tilt

All triangle state advances are conjugate. The labelled input map
prevents this conjugacy from identifying the systems. One equality
between a two-step and a three-step response recovers the tilt.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

def shear (s : ℝ) : End ℝ Six where
  toFun p := (p.1,(p.2.1.1,p.2.1.2+s*p.1.1),(p.2.2.1+s*p.2.1.1,p.2.2.2))
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,mul_add,Prod.mk.injEq]
    exact ⟨True.intro,⟨True.intro,add_add_add_comm _ _ _ _⟩,add_add_add_comm _ _ _ _,True.intro⟩
  map_smul' t p := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Prod.smul_mk,smul_eq_mul,
      mul_add,mul_left_comm s t]

theorem shear_inverse (s : ℝ) (p : Six) : shear (-s) (shear s p) = p := by
  rcases p with ⟨⟨x,y⟩,⟨u,v⟩,⟨w,z⟩⟩
  simp [shear]

theorem conjugate_step (r t : ℝ) (p : Six) :
    shear (t-r) (stepSix r p) = stepSix t (shear (t-r) p) := by
  simp only [stepSix,shear,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_zero,
    mul_zero,add_zero,Prod.mk.injEq]
  simp
  ring

theorem shear_bijective (s : ℝ) : Function.Bijective (shear s) := by
  refine ⟨Function.LeftInverse.injective (shear_inverse s),fun x => ⟨shear (-s) x,?_⟩⟩
  simpa only [neg_neg] using shear_inverse (-s) x

theorem conjugate_advance (r t : ℝ) :
    ∃ e : State (readings r) ≃ₗ[ℝ] State (readings t),
      ∀ x, e (advance (depth_four r) x) = advance (depth_four t) (e x) := by
  let i := LinearEquiv.ofBijective (chart r) (chart_bijective r)
  let j := LinearEquiv.ofBijective (chart t) (chart_bijective t)
  let k := LinearEquiv.ofBijective (shear (t-r)) (shear_bijective _)
  refine ⟨(i.trans k).trans j.symm,fun x => ?_⟩
  have he (y) : chart t (j.symm y) = y := j.apply_symm_apply _
  apply (chart_bijective t).1
  change chart t (j.symm (shear (t-r) (chart r (advance _ x)))) =
    chart t (advance _ (j.symm (shear (t-r) (chart r x))))
  rw [he,chart_step,chart_step,he,conjugate_step]

theorem marked (r u : ℝ) :
    (advance (depth_four r) ^ 2) (input (readings r) (send (1,0))) +
      u • (advance (depth_four r) ^ 3) (input (readings r) (send (0,1))) = 0 ↔ u = r := by
  rw [← (chart_bijective r).1.eq_iff,map_add,map_smul,map_zero]
  simp only [pow_succ',pow_zero,Module.End.mul_apply,Module.End.one_apply,chart_step,
    chart_input,pair_send]
  simp [stepSix,neg_add_eq_zero]
  exact eq_comm

theorem marked_map (r t : ℝ) (F : State (readings r) →ₗ[ℝ] State (readings t))
    (hT : ∀ x, F (advance (depth_four r) x) = advance (depth_four t) (F x))
    (hB : ∀ a, F (input (readings r) a) = input (readings t) a) : r = t := by
  have he := congrArg F ((marked r r).mpr rfl)
  apply (marked t r).mp
  simp only [pow_succ',pow_zero,Module.End.mul_apply,Module.End.one_apply,
    map_add,map_smul,hT,hB,map_zero] at he ⊢
  exact he

theorem marked_class (r t : ℝ) :
    (∃ F : State (readings r) →ₗ[ℝ] State (readings t),
      (∀ x, F (advance (depth_four r) x) = advance (depth_four t) (F x)) ∧
      ∀ a, F (input (readings r) a) = input (readings t) a) ↔ r = t := by
  constructor
  · rintro ⟨F,hT,hB⟩
    exact marked_map r t F hT hB
  · rintro rfl
    exact ⟨LinearMap.id,fun _ => rfl,fun _ => rfl⟩
end Triangle

end
end HilbertMetric.PolynomialFrame
