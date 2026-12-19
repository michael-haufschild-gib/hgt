import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SmallestCorrection

/-!
# Exactly which three-branch laws admit one generator?

There are two independent tests. The last-coordinate ideal must be as
small as possible. The slope must lift to a scalar that realizes both
pair contacts before reduction. This separates a restriction on the
size of the algebra from an obstruction to lifting scalars.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem normalized_law (h : GeneratesPairs a c s) :
    generated (triple a c 0 1 s) = law (valid_least h) := by
  have hp := generates_iff.mpr h
  have hg := generator_mem (triple a c 0 1 s)
  have e := recovered hp hg
  have he : generated (triple a c 0 1 s) ≤ law (valid_least h) :=
    generator_le.mpr ((law_triple _ _ _ _).mpr
      (by rw [mul_one,sub_self];exact (least a c).zero_mem))
  refine le_antisymm he ?_
  conv => rhs; rw [e]
  exact (law_le _ _).mpr ⟨least_le (hp.valid hg),by rw [sub_self];exact Submodule.zero_mem _⟩

theorem monogenic_iff (h : Valid a c I r) :
    Monogenic (law h) ↔ I = least a c ∧ ∃ s, GeneratesPairs a c s ∧ r-s ∈ I := by
  constructor
  · rintro ⟨z,hz⟩
    have hp := law_pairs h
    rw [hz] at hp
    obtain ⟨t,ht⟩ := normalize_generator hp
    rw [ht] at hp
    have hh := generates_iff.mp hp
    have he := (law_eq h (valid_least hh)).mp (hz.trans (ht.trans (normalized_law hh)))
    exact ⟨he.1,t,hh,he.1.symm ▸ he.2⟩
  rintro ⟨rfl,t,ht,he⟩
  exact ⟨_,((law_eq h (valid_least ht)).mpr ⟨rfl,he⟩).trans (normalized_law ht).symm⟩

theorem pair_units [IsDomain R] (he : a*c ≠ 0) :
    GeneratesPairs a c s ↔ IsUnit s ∧ IsUnit (1+c*s) := by
  have ha : a ≠ 0 := fun e => he (by rw [e,zero_mul])
  rw [GeneratesPairs,isUnit_iff_exists_inv,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    rw [mul_assoc (a*c)] at hu
    rw [mul_assoc] at hv
    exact ⟨⟨u,mul_left_cancel₀ he (by rw [← hu,mul_one])⟩,
      ⟨v,mul_left_cancel₀ ha (by rw [← hv,mul_one])⟩⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  exact ⟨⟨u,by rw [mul_assoc (a*c),hu,mul_one]⟩,⟨v,by rw [mul_assoc,hv,mul_one]⟩⟩

theorem monogenic_domain [IsDomain R] (he : a*c ≠ 0) (h : Valid a c I r) :
    Monogenic (law h) ↔ I = Ideal.span {a} ∧
      ∃ s, (IsUnit s ∧ IsUnit (1+c*s)) ∧ r-s ∈ I := by
  simp only [monogenic_iff h,least_domain he,pair_units he]

end
end HTGeometry.ConstraintRelativity.ThreeBranches
