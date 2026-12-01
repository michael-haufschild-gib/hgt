import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IndexTwoCocycleRestriction

/-! Evaluation identifies the restriction kernel with a submodule
of the invariants modulo the coset representative minus the identity.
The cocycle equation makes twice each evaluation a coboundary. -/

noncomputable section

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

variable (ρ : Representation R G M) (H : Subgroup G)

private abbrev coboundaryInCocycles := (B1 ρ).comap (Z1 ρ).subtype

private abbrev res := resH1 ρ H.subtype continuous_subtype_val

private def vanishingClass : VanishingCocycles ρ H →ₗ[R] LinearMap.ker (res ρ H) :=
  (((coboundaryInCocycles ρ).mkQ).comp (VanishingCocycles ρ H).subtype).codRestrict
    _ (fun z => by
      change Submodule.Quotient.mk (restrictCocycles1 ρ H.subtype continuous_subtype_val z.val) = 0
      rw [LinearMap.mem_ker.mp z.property]
      rfl)

private theorem vanishingClass_surjective (hρ : ContAction ρ) :
    Function.Surjective (vanishingClass ρ H) := by
  intro c
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (coboundaryInCocycles ρ) c.val
  have hc := LinearMap.mem_ker.mp c.property
  rw [← hz] at hc
  change Submodule.Quotient.mk (restrictCocycles1 ρ H.subtype continuous_subtype_val z) = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨m, hm⟩ := (mem_coboundaries1 (ρ.comp H.subtype) _).mp hc
  let c₀ : Z1 ρ := ⟨d0 ρ m, coboundary_mem_Z1 ρ hρ m⟩
  have hv : z - c₀ ∈ VanishingCocycles ρ H := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext u
    change z.val u.val - (ρ u.val m - m) = 0
    exact sub_eq_zero.mpr (hm u)
  refine ⟨⟨z - c₀, hv⟩, Subtype.ext ?_⟩
  change (coboundaryInCocycles ρ).mkQ (z - c₀) = c.val
  have h0 : (coboundaryInCocycles ρ).mkQ c₀ = 0 :=
    (Submodule.Quotient.mk_eq_zero (coboundaryInCocycles ρ)).2 ⟨m, rfl⟩
  rw [map_sub, h0, sub_zero]
  exact hz

private def evalInvariants (hH : H.Normal) (γ : G) :
    VanishingCocycles ρ H →ₗ[R] H0 (ρ.comp H.subtype) where
  toFun z := ⟨z.val.val γ, vanishingCocycles_eval_mem_invariants hH γ z⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictionKernel_embeds_in_invariant_quotient (hρ : ContAction ρ)
    (hH : H.index ∣ 2) :
    ∃ S : Submodule R (H0 (ρ.comp H.subtype)),
      ∃ j : LinearMap.ker (resH1 ρ H.subtype continuous_subtype_val) →ₗ[R]
          H0 (ρ.comp H.subtype) ⧸ S,
        Function.Injective j ∧ ∀ x : LinearMap.ker (res ρ H), (2 : R) • x = 0 := by
  obtain ⟨hn, γ, hγ2, hγ⟩ := exists_indexTwoRepresentative H hH
  let ev := evalInvariants ρ H hn γ
  let b := vanishingCoboundary ρ H hρ
  let S := LinearMap.range (ev.comp b)
  let v := S.mkQ.comp ev
  let q := vanishingClass ρ H
  have hq : Function.Surjective q := vanishingClass_surjective ρ H hρ
  have he (z : VanishingCocycles ρ H) : q z = 0 ↔ v z = 0 := by
    constructor
    · intro hz
      have hz' : (coboundaryInCocycles ρ).mkQ z.val = 0 := congrArg Subtype.val hz
      have hmem := (Submodule.Quotient.mk_eq_zero (coboundaryInCocycles ρ)).1 hz'
      obtain ⟨m, hm⟩ := (mem_coboundaries1 ρ _).mp hmem
      have hfix : m ∈ H0 (ρ.comp H.subtype) := fun u => sub_eq_zero.mp
        ((hm u.val).symm.trans (vanishingCocycles_apply_of_mem z u.property))
      change S.mkQ (ev z) = 0
      refine (Submodule.Quotient.mk_eq_zero S).2 ⟨⟨m, hfix⟩, Subtype.ext ?_⟩
      exact (hm γ).symm
    · intro hz
      change S.mkQ (ev z) = 0 at hz
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero S).1 hz
      have heval : (z - b m).val.val γ = 0 :=
        sub_eq_zero.mpr ((congrArg Subtype.val hm).symm)
      have hzb : z = b m :=
        sub_eq_zero.mp (vanishingCocycles_eq_zero_of_eval hγ _ heval)
      rw [hzb]
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero (coboundaryInCocycles ρ)).2 ⟨m.val, rfl⟩
  have sameFibre (x y : VanishingCocycles ρ H) : q x = q y ↔ v x = v y := by
    have h := he (x - y)
    rw [map_sub q x y, map_sub v x y, sub_eq_zero, sub_eq_zero] at h
    exact h
  let lift (x : LinearMap.ker (res ρ H)) := Classical.choose (hq x)
  have hlift (x : LinearMap.ker (res ρ H)) : q (lift x) = x :=
    Classical.choose_spec (hq x)
  let j : LinearMap.ker (res ρ H) →ₗ[R] H0 (ρ.comp H.subtype) ⧸ S :=
    { toFun := fun x => v (lift x)
      map_add' := fun x y => by
        change v (lift (x + y)) = v (lift x) + v (lift y)
        rw [← map_add]
        apply (sameFibre _ _).mp
        rw [hlift, map_add, hlift, hlift]
      map_smul' := fun a x => by
        change v (lift (a • x)) = a • v (lift x)
        rw [← map_smul]
        apply (sameFibre _ _).mp
        rw [hlift, map_smul, hlift] }
  have hj : Function.Injective j := by
    intro x y h
    change v (lift x) = v (lift y) at h
    have heq := (sameFibre _ _).mpr h
    rw [hlift, hlift] at heq
    exact heq
  refine ⟨S, j, hj, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hq x
  rw [← map_smul]
  apply (he _).mpr
  change S.mkQ (ev ((2 : R) • z)) = 0
  refine (Submodule.Quotient.mk_eq_zero S).2 ⟨-(ev z), Subtype.ext ?_⟩
  change ρ γ (-z.val.val γ) - (-z.val.val γ) = (2 : R) • z.val.val γ
  rw [map_neg, vanishingCocycles_eval_neg hγ2 z, neg_neg, sub_neg_eq_add, two_smul]

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.restrictionKernel_embeds_in_invariant_quotient
