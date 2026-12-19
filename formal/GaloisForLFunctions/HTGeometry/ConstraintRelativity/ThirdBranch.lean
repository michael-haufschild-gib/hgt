import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeProjections

/-!
# The intrinsic ideal of the third branch

Two lifts, each vanishing at a different site, multiply to a change
supported only at the remaining site. This forces the shorter contact
into the ideal of possible corrections there.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

def spike (a c v : R) : Fin 3 → R := ![0,0,a*c*v]

theorem spike_eq (a c v : R) : spike a c v = triple a c 0 0 v := by
  apply ext3 <;> simp [spike]

def corrections (a c : R) (A : Subalgebra R (Fin 3 → R)) : Ideal R where
  carrier := {v | spike a c v ∈ A}
  zero_mem' := by
    have e : spike a c 0 = 0 := by apply ext3 <;> simp [spike]
    change spike a c 0 ∈ A
    rw [e]
    exact A.zero_mem
  add_mem' := by
    intro x y hx hy
    have e : spike a c (x+y) = spike a c x + spike a c y := by
      apply ext3 <;> simp [spike,mul_add]
    change spike a c (x+y) ∈ A
    rw [e]
    exact A.add_mem hx hy
  smul_mem' := by
    intro x y hy
    have e : spike a c (x*y) = x • spike a c y := by
      apply ext3 <;> simp [spike]
      ring
    change spike a c (x*y) ∈ A
    rw [e]
    exact A.toSubmodule.smul_mem x hy

theorem correction (a c v : R) (A : Subalgebra R (Fin 3 → R)) :
    v ∈ corrections a c A ↔ spike a c v ∈ A := Iff.rfl

theorem correction_ann (a c : R) (A : Subalgebra R (Fin 3 → R)) (v : R)
    (h : a*c*v = 0) : v ∈ corrections a c A := by
  have e : spike a c v = 0 := by apply ext3 <;> simp [spike,h]
  rw [correction,e]
  exact A.zero_mem

theorem Pairs.short (h : Pairs a c A) : a ∈ corrections a c A := by
  obtain ⟨z,hz,hz₀,hz₂⟩ := (h.2.2 0 a).mpr (by rw [sub_zero])
  obtain ⟨w,hw,hw₁,hw₂⟩ := (h.2.1 0 (a*c)).mpr (by rw [sub_zero])
  have e : w*z = spike a c a := by
    apply ext3 <;> simp [spike,hz₀,hz₂,hw₁,hw₂]
  rw [correction,← e]
  exact A.mul_mem hw hz

theorem Pairs.slope (h : Pairs a c A) : ∃ r, triple a c 0 1 r ∈ A := by
  obtain ⟨z,hz,hz₀,hz₁⟩ := (h.1 0 a).mpr (by rw [sub_zero])
  obtain ⟨r,hr⟩ := (h.2.1 a (z 2)).mp ⟨z,hz,hz₁,rfl⟩
  have e : triple a c 0 1 r = z := by
    apply ext3
    · exact hz₀.symm
    · rw [middle,mul_one,zero_add,hz₁]
    rw [last,mul_one,zero_add,← hr,add_sub_cancel]
  exact ⟨_,e.symm ▸ hz⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
