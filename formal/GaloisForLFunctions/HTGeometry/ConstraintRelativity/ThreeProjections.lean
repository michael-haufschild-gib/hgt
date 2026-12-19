import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DifferenceLaw

/-!
# Recovering the exact images on all three pairs

A prescribed middle increment lifts freely. The other two lifts use
the two invertible residues and then correct one increment exactly.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem pair_first (h : Valid a c I r) (x y : R) :
    projected (law h) 0 1 x y ↔ a ∣ y-x := by
  constructor
  · rintro ⟨z,⟨t,u,v,rfl,_⟩,rfl,rfl⟩
    exact ⟨u,by rw [middle,first,add_sub_cancel_left]⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,(law_triple h x u (r*u)).mpr (by rw [sub_self];exact I.zero_mem),
      rfl,by rw [middle,← hu,add_sub_cancel]⟩

theorem pair_second (h : Valid a c I r) (x y : R) :
    projected (law h) 1 2 x y ↔ a*c ∣ y-x := by
  constructor
  · rintro ⟨z,⟨t,u,v,rfl,_⟩,rfl,rfl⟩
    exact ⟨v,by rw [last,middle,add_sub_cancel_left]⟩
  · rintro ⟨v,hv⟩
    obtain ⟨s,hs⟩ := h.2.2.1
    refine ⟨_,(law_triple h (x-a*(s*v)) (s*v) v).mpr ?_,?_,?_⟩
    · rw [show v-r*(s*v) = v*(1-r*s) by ring]
      exact I.mul_mem_left _ hs
    · rw [middle,sub_add_cancel]
    rw [last,sub_add_cancel,← hv,add_sub_cancel]

theorem pair_outer (h : Valid a c I r) (x y : R) :
    projected (law h) 0 2 x y ↔ a ∣ y-x := by
  constructor
  · rintro ⟨z,⟨t,u,v,rfl,_⟩,rfl,rfl⟩
    exact ⟨u+c*v,by rw [last,first];ring⟩
  · rintro ⟨w,hw⟩
    obtain ⟨s,hs⟩ := h.2.2.2
    refine ⟨_,(law_triple h x (w-c*(r*s*w)) (r*s*w)).mpr ?_,rfl,?_⟩
    · rw [show r*s*w - r*(w-c*(r*s*w)) = (-r*w)*(1-(1+c*r)*s) by ring]
      exact I.mul_mem_left _ hs
    rw [last,show x+a*(w-c*(r*s*w))+a*c*(r*s*w) = x+a*w by ring,← hw,add_sub_cancel]

theorem law_pairs (h : Valid a c I r) : Pairs a c (law h) :=
  ⟨pair_first h,pair_second h,pair_outer h⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
