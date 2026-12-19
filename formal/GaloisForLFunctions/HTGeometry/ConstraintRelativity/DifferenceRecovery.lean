import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThirdBranch

/-!
# Reading the congruence and its two units

Subtract a scalar and a multiple of a single lift. The residue on the
third branch then gives the complete membership test. Both remaining
pair projections are required for the two invertibility conditions.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem congruence (e : triple a c 0 1 r ∈ A) (x u v : R) :
    triple a c x u v ∈ A ↔ v-r*u ∈ corrections a c A := by
  have h : algebraMap R (Fin 3 → R) x + u • triple a c 0 1 r ∈ A :=
    A.add_mem (A.algebraMap_mem _) (A.toSubmodule.smul_mem _ e)
  have he : triple a c x u v - (algebraMap R (Fin 3 → R) x + u • triple a c 0 1 r) =
      spike a c (v-r*u) := by
    rw [← diagonal a c]
    apply ext3 <;> simp [spike] <;> ring
  rw [correction,← he]
  exact (A.toSubmodule.sub_mem_iff_left h).symm

theorem Pairs.first_unit (h : Pairs a c A) (e : triple a c 0 1 r ∈ A) :
    UnitMod (corrections a c A) r := by
  obtain ⟨z,hz,hz₁,hz₂⟩ := (h.2.1 0 (a*c)).mpr (by rw [sub_zero])
  obtain ⟨u,hu⟩ := (h.1 (z 0) 0).mp ⟨z,hz,rfl,hz₁⟩
  have he : triple a c (z 0) u 1 = z := by
    refine ext3 rfl ?_ ?_
    · rw [middle,← hu,add_sub_cancel,hz₁]
    rw [last,← hu,add_sub_cancel,zero_add,mul_one,hz₂]
  exact ⟨u,(congruence e _ _ _).mp (by rw [he];exact hz)⟩

theorem Pairs.outer_unit (h : Pairs a c A) (e : triple a c 0 1 r ∈ A) :
    UnitMod (corrections a c A) (1+c*r) := by
  obtain ⟨z,hz,hz₀,hz₂⟩ := (h.2.2 0 a).mpr (by rw [sub_zero])
  obtain ⟨v,hv⟩ := (h.2.1 (z 1) a).mp ⟨z,hz,rfl,hz₂⟩
  have he : triple a c 0 (1-c*v) v = z := by
    apply ext3 hz₀.symm
    · rw [middle,zero_add,mul_sub,mul_one,← mul_assoc,← hv,sub_sub_cancel]
    rw [last,hz₂]
    ring
  have ht := (congruence e 0 (1-c*v) v).mp (by rw [he];exact hz)
  refine ⟨1-c*v,?_⟩
  rw [show 1-(1+c*r)*(1-c*v) = c*(v-r*(1-c*v)) by ring]
  exact (corrections a c A).mul_mem_left _ ht

theorem Pairs.valid (h : Pairs a c A) (e : triple a c 0 1 r ∈ A) :
    Valid a c (corrections a c A) r :=
  ⟨h.short,correction_ann _ _ _,h.first_unit e,h.outer_unit e⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
