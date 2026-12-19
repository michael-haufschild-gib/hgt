import GaloisForLFunctions.HTGeometry.ConstraintRelativity.GeneratorsAndLifts

/-!
# Testing the largest law

The laws admit a test using the input that changes both later coordinates
by exactly the first contact. This needs no chosen slope, invertibility
in the ground ring or cancellation.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem full_mem (a c : R) (z : Fin 3 → R) :
    z ∈ law (valid_top a c 0) ↔ a ∣ z 1-z 0 ∧ a*c ∣ z 2-z 1 := by
  constructor
  · rintro ⟨x,u,v,rfl,_⟩
    exact ⟨⟨u,by rw [middle,first,add_sub_cancel_left]⟩,
      ⟨v,by rw [last,middle,add_sub_cancel_left]⟩⟩
  · rintro ⟨h,k⟩
    obtain ⟨u,v,he⟩ := triple_form h k
    exact ⟨_,_,_,he,by trivial⟩

theorem test_maximal (h : Pairs a c A) :
    A = law (valid_top a c 0) ↔ triple a c 0 1 0 ∈ A := by
  obtain ⟨I,r,hr,rfl⟩ := classification.mp h
  rw [law_eq,law_triple,mul_one,zero_sub,Ideal.eq_top_iff_one]
  constructor
  · intro he
    rw [(Ideal.eq_top_iff_one I).mpr he.1]
    trivial
  intro he
  obtain ⟨s,hs⟩ := hr.2.2.1
  have hmem : r ∈ I := by simpa only [neg_neg] using I.neg_mem he
  exact ⟨(I.sub_mem_iff_left (I.mul_mem_right s hmem)).mp hs,by trivial⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
