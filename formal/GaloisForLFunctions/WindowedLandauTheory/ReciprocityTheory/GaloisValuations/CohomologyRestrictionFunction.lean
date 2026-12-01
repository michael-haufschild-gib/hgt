import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem

/-! A cohomology class restricts to a well-defined function on a
subgroup that acts trivially on the coefficients. The function is
additive because the cocycle identity has trivial action there. -/

noncomputable section

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem resH1_mk_eq_zero_iff (ρ : Representation R G M) (H : Subgroup G) (z : Z1 ρ) :
    resH1 ρ H.subtype continuous_subtype_val (Submodule.Quotient.mk z) = 0 ↔
      ∃ m : M, ∀ g : H, z.val g.val = ρ g.val m - m := by
  rw [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_coboundaries1 _ _

variable (ρ : Representation R G M) (H : Subgroup G)
  (hH : ∀ u ∈ H, ρ u = 1)

def h1RestrictionFunction : H1 ρ →ₗ[R] (H → M) := by
  let f : Z1 ρ →ₗ[R] (H → M) :=
    { toFun := fun z => z.val ∘ Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.liftQ _ f ?_
  intro z hz
  obtain ⟨m, hm⟩ := (mem_coboundaries1 ρ _).mp hz
  apply LinearMap.mem_ker.mpr
  funext u
  change z.val u.val = 0
  have hu := hm u.val
  change z.val u.val = _ at hu
  simpa only [hH _ u.property, Module.End.one_apply, sub_self] using hu

@[simp] theorem h1RestrictionFunction_mk (z : Z1 ρ) (u : H) :
    h1RestrictionFunction ρ H hH (Submodule.Quotient.mk z) u = z.val u.val := rfl

theorem h1RestrictionFunction_injective
    (hr : Function.Injective (resH1 ρ H.subtype continuous_subtype_val)) :
    Function.Injective (h1RestrictionFunction ρ H hH) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply hr
  rw [map_zero, resH1_mk_eq_zero_iff]
  refine ⟨0, fun u => ?_⟩
  have h := congrFun hx u
  change z.val u.val = 0 at h
  simpa only [map_zero, sub_zero] using h

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.h1RestrictionFunction_injective
