import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactGenerator
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TriangleBranch
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# One generator at every order versus one polynomial generator

The mixed signal read from the triangle generates every finite jet of
its law. A single polynomial generator over the full polynomial ring
exists if and only if the tilt is constant. The same condition says
that the metric has the multiplicative law of scale.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame

variable {R : Type*} [CommRing R]

theorem tilt_value (r : ℝ) :
    Triangle.test r = triple (X^2 : ℝ[X]) 1 0 1 (tilt r) := by
  apply ext3 <;> simp [Triangle.test,tilt]
  ring

theorem all_precisions {a c s : R} {I : Ideal R} (h : Valid a c I s)
    (he : I = least a c) (n : ℕ) :
    Approximates (law h) (triple a c 0 1 s) (a*c*a^n) := by
  subst I
  exact lift_generator h n

theorem triangle_jets (r : ℝ) :
    Triangle.test r ∈ law (tilt_valid r) ∧
    ∀ n : ℕ, Approximates (law (tilt_valid r)) (Triangle.test r) (X^n) := by
  rw [tilt_value]
  refine ⟨(law_triple _ _ _ _).mpr (by rw [mul_one,sub_self];exact Submodule.zero_mem _),?_⟩
  intro n x hx
  have hn : (X^2 : ℝ[X])*1 ≠ 0 := by simp
  obtain ⟨y,hy,hg⟩ := all_precisions (tilt_valid r) (least_domain hn).symm n x hx
  refine ⟨y,hy,fun i => dvd_trans ?_ (hg i)⟩
  rw [← pow_mul]
  exact dvd_trans (pow_dvd_pow _ (show n ≤ 2*n by omega)) (dvd_mul_left _ _)

theorem triangle_generator (r : ℝ) : Monogenic (law (tilt_valid r)) ↔ r = 0 := by
  have hn : (X^2 : ℝ[X])*1 ≠ 0 := by simp
  rw [monogenic_domain hn]
  constructor
  · rintro ⟨_,s,⟨hs,_⟩,h⟩
    obtain ⟨b,_,rfl⟩ := Polynomial.isUnit_iff.mp hs
    have he := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp h) 1 (by decide)
    simpa [tilt,coeff_one] using he
  · rintro rfl
    refine ⟨rfl,1,⟨isUnit_one,?_⟩,?_⟩
    · rw [mul_one,one_add_one_eq_two]
      have hu : IsUnit (2:ℝ) := IsUnit.mk0 _ (by norm_num)
      simpa only [map_ofNat] using hu.map (C : ℝ →+* ℝ[X])
    · simp [tilt]

theorem generator_from_shape (r : ℝ) :
    Monogenic (law (tilt_valid r)) ↔ ScaleLaw (Triangle.shape r) := by
  rw [triangle_generator,Triangle.scale_exact]

end
end HTGeometry.ConstraintRelativity.ThreeBranches
