import GaloisForLFunctions.HTGeometry.Distinctions.TimeGenerator

/-!
# The initial derivative determines every homogeneous evolution

No diagonalization or commutation property of a competing motion
is required. Multiplying by the explicitly constructed inverse
gives a constant operator. Real time and unitarity leave precisely
the freedom to rescale and reverse the clock.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

variable {U V : ℝ → Kernel X k} {D B : Kernel X k} {c d : ℂ}

omit [DecidableEq X] in
theorem Tangent.product {t : ℝ} (h : Tangent U D t) (g : Tangent V B t) :
    Tangent (fun r => U r * V r) (D * V t + U t * B) t := by
  intro s u
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (h s j).fun_mul (g j u)

omit [Fintype X] [DecidableEq X] in
theorem Tangent.constant (h : ∀ t, Tangent U 0 t) (t : ℝ) : U t = U 0 := by
  apply Matrix.ext
  intro s u
  exact is_const_of_deriv_eq_zero (f := fun r => U r s u)
    (fun r => (h r s u).differentiableAt) (fun r => (h r s u).deriv) t 0

theorem flow_comm (c : ℂ) (t : ℝ) : lap X k * flow X k c t = flow X k c t * lap X k :=
  lap_radial.comm (invariant_iff.mp invariant_mix)

theorem Solves.unique (m : 2*k ≤ Fintype.card X) (h : Solves (c • lap X k) U) :
    U = flow X k c := by
  let W := flow X k (-c)
  have e (t : ℝ) : Tangent (fun r => W r * U r) 0 t := by
    have w : Solves ((-c) • lap X k) W := solves_flow m _
    have a := (w.2 t).product (h.2 t)
    have p : lap X k * W t = W t * lap X k := flow_comm _ _
    rwa [Matrix.smul_mul,p,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,neg_smul,neg_add_cancel] at a
  funext t
  have z : W t * U t = W 0 * U 0 := Tangent.constant e t
  rw [h.1,Matrix.mul_one,show W 0 = 1 from flow_zero _ _ _] at z
  calc
    U t = (flow X k c t * W t) * U t := by rw [show flow X k c t * W t = 1 from
        flow_inverse m c t,Matrix.one_mul]
    _ = flow X k c t := by rw [Matrix.mul_assoc,z,Matrix.mul_one]

theorem generator_solution (m : 2*k ≤ Fintype.card X) (c : ℂ) :
    ∃! U, Solves (c • lap X k) U :=
  ⟨_,solves_flow m c,fun _ g => g.unique m⟩

theorem homogeneous_iff (m : 2*k ≤ Fintype.card X) :
    (Homogeneous U ∧ Tangent U D 0 ∧ Invariant D ∧ ElementaryOnly D ∧ Conservative D) ↔
      ∃ c : ℂ, D = c • lap X k ∧ U = flow X k c := by
  constructor
  · rintro ⟨h,a,g⟩
    obtain ⟨c,rfl⟩ := generator_iff.mp g
    exact ⟨c,rfl,(h.solves a).unique m⟩
  rintro ⟨c,rfl,rfl⟩
  exact ⟨flow_group m _,flow_tangent m _,generator_iff.mpr ⟨_,rfl⟩⟩

theorem rate_unique (m : 2*k ≤ Fintype.card X) (p : 0 < k)
    (h : flow X k c = flow X k d) : c = d := by
  have a := flow_tangent m c
  rw [h] at a
  have e : c • lap X k = d • lap X k :=
    Matrix.ext fun s t => (a s t).unique (flow_tangent m d s t)
  obtain ⟨s⟩ := inhabited (X := X) (k := k) (by omega)
  obtain ⟨t,l⟩ := realized s p (by omega)
  have z := congrArg (fun M : Kernel X k => M s t) e
  rw [Matrix.smul_apply,Matrix.smul_apply,lap_edge s t l,smul_eq_mul,smul_eq_mul,
    mul_neg,mul_neg,mul_one,mul_one,neg_inj] at z
  exact z

def IsUnitary (U : ℝ → Kernel X k) := ∀ t, (U t)ᴴ * U t = 1

theorem rate_imaginary (m : 2*k ≤ Fintype.card X) (p : 0 < k)
    (u : IsUnitary (flow X k c)) : c = (c.im : ℂ) * Complex.I := by
  have l : flow X k (star c + c) = flow X k 0 := by
    funext t
    rw [flow_add m,← flow_star,u t]
    rw [flow,zero_mul,Complex.exp_zero,phase_one]
  have a := congrArg Complex.re (rate_unique m p l)
  rw [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.zero_re,← two_mul] at a
  have e : c.re = 0 := (mul_eq_zero.mp a).resolve_left two_ne_zero
  have f := Complex.re_add_im c
  rw [e,Complex.ofReal_zero,zero_add] at f
  exact f.symm

theorem unitary_iff (m : 2*k ≤ Fintype.card X) (p : 0 < k) :
    (IsUnitary U ∧ Homogeneous U ∧ Tangent U D 0 ∧
      Invariant D ∧ ElementaryOnly D ∧ Conservative D) ↔
    ∃ r : ℝ, D = ((r : ℂ) * Complex.I) • lap X k ∧
      U = fun t => evolution X k (r*t) := by
  rw [homogeneous_iff m]
  constructor
  · rintro ⟨u,c,rfl,rfl⟩
    have e := rate_imaginary m p u
    refine ⟨c.im,congrArg (fun z : ℂ => z • lap X k) e,?_⟩
    exact (congrArg (flow X k) e).trans (funext fun _ => flow_time _ _)
  rintro ⟨r,rfl,rfl⟩
  exact ⟨fun t => (time_unitary m _).1,_,rfl,funext fun t => (flow_time r t).symm⟩

#print axioms Solves.unique
#print axioms generator_solution
#print axioms homogeneous_iff
#print axioms rate_unique
#print axioms rate_imaginary
#print axioms unitary_iff

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
