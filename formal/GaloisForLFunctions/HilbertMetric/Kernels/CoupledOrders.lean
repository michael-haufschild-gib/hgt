import GaloisForLFunctions.HilbertMetric.Kernels.DistanceRecovery

/-!
# A law with two coupled orders

A signal is a common polynomial plus one independent profile
Xᵈ(v+Xw) and arbitrary terms from order d+2 on. The profile may
be multiplied by a common polynomial. For d ≥ 2 the independent
changes multiply to zero modulo the precision.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

def family (d : ℕ) (v w : ι → ℝ) : Family ι where
  carrier := {x | ∃ f g : ℝ[X], ∃ y : VectorPolys ι, ∀ i,
    x i = f + X^d * g * (C (v i) + X * C (w i)) + X^(d+2) * y i}
  zero_mem' := ⟨0,0,0,by intro i;simp⟩
  add_mem' := by
    rintro x z ⟨f,g,y,h⟩ ⟨a,b,u,k⟩
    refine ⟨f+a,g+b,y+u,fun i => ?_⟩
    rw [Pi.add_apply,h,k,Pi.add_apply]
    ring
  smul_mem' := by
    rintro c x ⟨f,g,y,h⟩
    refine ⟨C c*f,C c*g,(C c) • y,fun i => ?_⟩
    rw [Pi.smul_apply,Polynomial.smul_eq_C_mul,h,Pi.smul_apply,smul_eq_mul]
    ring

variable {d : ℕ} {v w : ι → ℝ}

theorem depth (d : ℕ) (v w : ι → ℝ) : Depth (d+2) (family d v w) := by
  constructor
  · rintro p x ⟨f,g,y,h⟩
    refine ⟨p*f,p*g,p • y,fun i => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,h,Pi.smul_apply,smul_eq_mul]
    ring
  · exact fun x => ⟨0,0,x,by intro i;simp⟩

theorem base (f : ℝ[X]) : (fun _ : ι => f) ∈ family d v w :=
  ⟨f,0,0,by intro i;simp⟩

theorem wave : (fun i => X^d * (C (v i) + X * C (w i))) ∈ family d v w :=
  ⟨0,1,0,by intro i;simp⟩

theorem decomposition (hd : 2 ≤ d) {x : VectorPolys ι} (hx : x ∈ family d v w) :
    ∃ f : ℝ[X], ∃ y : VectorPolys ι, ∀ i, x i = f + X^2*y i := by
  obtain ⟨f,g,u,h⟩ := hx
  refine ⟨f,fun i => X^(d-2)*g*(C (v i)+X*C (w i)) + X^d*u i,fun i => ?_⟩
  rw [h,pow_add]
  have he : (X:ℝ[X])^d = X^2 * X^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
  conv_lhs => lhs;rhs;lhs;lhs;rw [he]
  ring

theorem closed {x z : VectorPolys ι} (hx : x ∈ family 2 v w) (hz : z ∈ family 2 v w) :
    x*z ∈ family 2 v w := by
  obtain ⟨a,y,h⟩ := decomposition le_rfl hx
  obtain ⟨b,u,k⟩ := decomposition le_rfl hz
  have hd := depth 2 v w
  have he : x*z = a • z + b • x - (fun _ => a*b) + (X:ℝ[X])^(2+2) • (y*u) := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h,k]
    ring
  rw [he]
  exact (family 2 v w).add_mem
    ((family 2 v w).sub_mem ((family 2 v w).add_mem (hd.1 a _ hz) (hd.1 b _ hx)) (base _))
    (hd.2 _)

variable [Fintype ι] [DecidableEq ι]

theorem algebra (v w : ι → ℝ) : AlgebraMetric (metric 4 (family 2 v w)) :=
  (algebra_metric (depth 2 v w)).mpr ⟨base 1,fun _ hx _ hz => closed hx hz⟩

def law (v w : ι → ℝ) : Subalgebra ℝ (Orders ι 4) :=
  recovered (depth 2 v w) (algebra v w)

theorem family_law (v w : ι → ℝ) : liftLaw (law v w) = family 2 v w :=
  Submodule.ext (depth 2 v w).mem

theorem diagonal_in (v w : ι → ℝ) (a) : (fun _ : ι => a) ∈ law v w := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨_,base p,rfl⟩

theorem law_metric (v w : ι → ℝ) : curve (law v w) = metric 4 (family 2 v w) := by
  rw [curve,family_law]

end Bend

end
end HilbertMetric.PolynomialFrame
