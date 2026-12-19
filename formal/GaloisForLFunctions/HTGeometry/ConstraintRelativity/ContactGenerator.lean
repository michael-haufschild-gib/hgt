import GaloisForLFunctions.HTGeometry.ConstraintRelativity.LiftOneValue

/-!
# The finite test for generation at every precision

For a fixed law one value can generate all readings through every
contact order precisely if some value generates through the product of
the incident contacts. The test allows any proposed generator at that
order. At all orders together the canonical slope suffices.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

def AtContact (a c : R) (A : Subalgebra R (Fin 3 → R)) :=
  ∃ z ∈ A, Approximates A z (a*c*a)

def AtAllOrders (a c : R) (A : Subalgebra R (Fin 3 → R)) :=
  ∃ z ∈ A, ∀ n : ℕ, Approximates A z (a*c*a^n)

theorem finite_test (h : Valid a c I r) :
    AtContact a c (law h) ↔ I = least a c := by
  constructor
  · rintro ⟨_,hz,hg⟩
    exact forces_smallest h hz hg
  · rintro rfl
    refine ⟨_,(law_triple h 0 1 r).mpr ?_,?_⟩
    · rw [mul_one,sub_self];exact Submodule.zero_mem _
    simpa only [pow_one] using lift_generator h 1

theorem at_all_orders (h : Valid a c I r) :
    AtAllOrders a c (law h) ↔ I = least a c := by
  constructor
  · rintro ⟨_,hz,hg⟩
    exact forces_smallest h hz (by simpa only [pow_one] using hg 1)
  · rintro rfl
    refine ⟨_,(law_triple h 0 1 r).mpr ?_,lift_generator h⟩
    rw [mul_one,sub_self];exact Submodule.zero_mem _

theorem contact_iff_all (h : Pairs a c A) :
    AtContact a c A ↔ AtAllOrders a c A := by
  obtain ⟨I,r,e,rfl⟩ := classification.mp h
  rw [finite_test e,at_all_orders e]

theorem before_contact (h : Pairs a c A) :
    ∃ z ∈ A, Approximates A z (a*c) := by
  obtain ⟨r,hr⟩ := h.slope
  refine ⟨_,hr,?_⟩
  intro x hx
  obtain ⟨u,v,e⟩ := h.form hx
  refine ⟨_,quadratic a c r (x 0) u 0,?_⟩
  intro i
  have hd := congrFun e i
  conv => rhs; lhs; rw [hd]
  fin_cases i
  · change _ ∣ x 0-x 0
    rw [sub_self];exact dvd_zero _
  · change _ ∣ (x 0+a*u)-(x 0+a*u)
    rw [sub_self];exact dvd_zero _
  change _ ∣ triple a c (x 0) u v 2 - triple a c (x 0) u _ 2
  rw [last,last,add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_right _ _

end
end HTGeometry.ConstraintRelativity.ThreeBranches
