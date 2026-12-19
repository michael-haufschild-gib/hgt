import GaloisForLFunctions.HTGeometry.ConstraintRelativity.AffineResidue

/-!
# Lifting a scalar inverse on the last branch

An inverse of a scalar in the smallest correction quotient lifts to
an approximate inverse to arbitrary contact order, with the same
annihilator convention at every order.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem lift_scalar (h : UnitMod (least a c) r) (n : ℕ) :
    ∃ t, a*c*a^n ∣ a*c*(1-r*t) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨u,hu⟩ := (mem_least a c _).mp hs
  induction n with
  | zero =>
    exact ⟨0,by rw [pow_zero,mul_one];exact dvd_mul_right _ _⟩
  | succ n ih =>
    obtain ⟨t,y,hy⟩ := ih
    refine ⟨s+t-r*s*t,y*u,?_⟩
    calc
      _ = a*c*(1-r*t)*(1-r*s) := by ring
      _ = (a*c*(1-r*s))*a^n*y := by rw [hy];ring
      _ = _ := by rw [hu];ring

theorem unit_product (h : UnitMod I r) (g : UnitMod I s) : UnitMod I (r*s) :=
  unit_iff.mpr (by rw [map_mul];exact (unit_iff.mp h).mul (unit_iff.mp g))

theorem quadratic (a c r x u b : R) :
    triple a c x u (r*u+a*(r*(1+c*r))*b) ∈ generated (triple a c 0 1 r) := by
  rw [newton]
  refine ⟨u,?_,b,?_⟩
  · rw [middle,middle,first,first];ring
  rw [last,middle,last,first,middle]
  ring

theorem lift_generator (h : Valid a c (least a c) r) (n : ℕ) :
    Approximates (law h) (triple a c 0 1 r) (a*c*a^n) := by
  obtain ⟨s,hs⟩ := lift_scalar (unit_product h.2.2.1 h.2.2.2) n
  rintro _ ⟨x,u,v,rfl,hv⟩
  obtain ⟨w,hw⟩ := (mem_least a c _).mp hv
  refine ⟨_,quadratic a c r x u (s*w),?_⟩
  intro i
  fin_cases i
  · change _ ∣ x-x
    rw [sub_self];exact dvd_zero _
  · change _ ∣ (x+a*u)-(x+a*u)
    rw [sub_self];exact dvd_zero _
  change a*c*a^n ∣ triple a c x u v 2 - triple a c x u _ 2
  rw [last,last,add_sub_add_left_eq_sub]
  convert dvd_mul_of_dvd_left hs (a*w) using 1
  calc
    _ = a*c*(v-r*u)-a*c*(a*(r*(1+c*r))*(s*w)) := by ring
    _ = _ := by rw [hw];ring

end
end HTGeometry.ConstraintRelativity.ThreeBranches
