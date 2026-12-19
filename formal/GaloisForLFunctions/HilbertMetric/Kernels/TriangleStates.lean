import GaloisForLFunctions.HilbertMetric.Kernels.TriangleSignal
import GaloisForLFunctions.HilbertMetric.Kernels.ControlIndex

/-!
# The six measured states of a triangle

Write d and c for the first and second differences. Store their first
two coefficients and the pair (c₂, c₃ − r d₂). This puts the input in
a fixed plane and confines all dependence on the shape parameter to one
coefficient of the state advance.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

abbrev Duo := ℝ × ℝ
abbrev Six := Duo × Duo × Duo

def readings (r : ℝ) := liftLaw (system r)

theorem depth_four (r : ℝ) : Depth 4 (readings r) :=
  lift_depth _ (diagonal_in _ _)

def site (i : Label) : VectorPolys Label →ₗ[ℝ] ℝ[X] where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff : VectorPolys Label →ₗ[ℝ] ℝ[X] :=
  site 1 - site 0

def secondDiff : VectorPolys Label →ₗ[ℝ] ℝ[X] :=
  site 2 - site 1 - diff

theorem diff_def (x : VectorPolys Label) : diff x = x 1-x 0 := rfl

theorem second_def (x : VectorPolys Label) : secondDiff x = x 2-x 1-diff x := rfl

theorem mixed (r : ℝ) (x : VectorPolys Label) :
    error r x = secondDiff x-C r*(X*diff x) := by
  rw [error,second_def,diff_def]
  ring

def store (r : ℝ) : VectorPolys Label →ₗ[ℝ] Six where
  toFun x := (((diff x).coeff 0,(secondDiff x).coeff 0),
    ((diff x).coeff 1,(secondDiff x).coeff 1),
    ((secondDiff x).coeff 2,(secondDiff x).coeff 3-r*(diff x).coeff 2))
  map_add' x y := by
    simp only [map_add,coeff_add,Prod.mk_add_mk,mul_add,add_sub_add_comm]
  map_smul' s x := by
    simp only [map_smul,coeff_smul,RingHom.id_apply,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul]
    refine ⟨True.intro,True.intro,True.intro,?_⟩
    ring

theorem two_coeff (p : ℝ[X]) :
    X^2 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  rw [X_pow_dvd_iff]
  refine ⟨fun h => ⟨h 0 (by decide),h 1 (by decide)⟩,?_⟩
  rintro ⟨h,k⟩ n hn
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> assumption

theorem four_coeff (p : ℝ[X]) :
    X^4 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 ∧ p.coeff 3 = 0 := by
  rw [X_pow_dvd_iff]
  refine ⟨fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩,?_⟩
  rintro ⟨h,g,k,m⟩ n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem stored_iff (r : ℝ) (x : VectorPolys Label) :
    store r x = 0 ↔ x ∈ readings r := by
  rw [readings,lifted,member_iff,← diff_def,two_coeff,four_coeff,mixed]
  change (((diff x).coeff 0,(secondDiff x).coeff 0),((diff x).coeff 1,(secondDiff x).coeff 1),
    ((secondDiff x).coeff 2,(secondDiff x).coeff 3-r*(diff x).coeff 2)) =
    ((0,0),(0,0),(0,0)) ↔ _
  simp only [Prod.mk.injEq,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,mul_zero,sub_zero]
  constructor
  · rintro ⟨⟨h₀,hc⟩,⟨h₁,hd⟩,he,hf⟩
    rw [h₀,h₁,mul_zero,sub_zero,sub_zero]
    exact ⟨⟨rfl,rfl⟩,hc,hd,he,hf⟩
  · rintro ⟨⟨h₀,h₁⟩,hc,hd,he,hf⟩
    rw [h₀,mul_zero,sub_zero] at hd
    rw [h₁,mul_zero,sub_zero] at he
    exact ⟨⟨h₀,hc⟩,⟨h₁,hd⟩,he,hf⟩

end Triangle

end
end HilbertMetric.PolynomialFrame
