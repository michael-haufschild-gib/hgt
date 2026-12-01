import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.CocycleExtensionSubgroupProduct
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicProcyclicIntersection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.GaloisCharacterConjugation

/-! An equivariant ℓ-primary character on the infinite cyclotomic
fixing group extends to a continuous cocycle. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.PropA UpperTheory.V.Tower

namespace UpperTheory.V.Kum

theorem exists_cyclotomicCharacter_cocycle
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {R M : Type}
    [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    (ρ : Representation R (G F Ω) M) (hρ : ContAction ρ)
    (htriv : ∀ g ∈ (cycZ F Ω l).ker, ∀ m : M, ρ g m = m)
    (hM : ∀ m : M, ∃ k : ℕ, l ^ k • m = 0)
    (χ : Additive (cycZ F Ω l).ker →+ M)
    (hχ : IsLocallyConstant fun x => χ (Additive.ofMul x))
    (hconj : ∀ (g : G F Ω) (u : (cycZ F Ω l).ker),
      ρ g (χ (Additive.ofMul (characterConjugation (cycZ F Ω l).ker g u))) =
        χ (Additive.ofMul u)) :
    ∃ z ∈ Z1 ρ, ∀ u : (cycZ F Ω l).ker, z u.val = χ (Additive.ofMul u) := by
  obtain ⟨γ, hgen, hlevel, -⟩ := exists_cycZ_generator F Ω l hF
  let H := (cycZ F Ω l).ker
  let C := (Subgroup.zpowers γ).topologicalClosure
  let f (u : H) := χ (Additive.ofMul u)
  have hH : IsClosed (H : Set (G F Ω)) := isClosed_singleton.preimage (continuous_cycZ F Ω l)
  have hC : IsClosed (C : Set (G F Ω)) := Subgroup.isClosed_topologicalClosure _
  have hclosed : IsClosed (C.map (cycZ F Ω l) : Set ℤ_[l]ˣ) :=
    (hC.isCompact.image (continuous_cycZ F Ω l)).isClosed
  have hle : (cycZ F Ω l).range ≤ C.map (cycZ F Ω l) := by
    rw [hgen]
    apply Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ?_) hclosed
    exact ⟨γ, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
  have hprod (g : G F Ω) : ∃ p : C × H, p.1.val * p.2.val = g := by
    obtain ⟨c, hc, he⟩ := hle (show cycZ F Ω l g ∈ (cycZ F Ω l).range from ⟨g, rfl⟩)
    have h : c⁻¹ * g ∈ H := by
      change cycZ F Ω l (c⁻¹ * g) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    exact ⟨(⟨c, hc⟩, ⟨_, h⟩), mul_inv_cancel_left _ _⟩
  refine exists_cocycle_of_subgroup_product ρ C H hC hH hprod f hρ htriv hχ.continuous
    (fun u v => χ.map_add (Additive.ofMul u) (Additive.ofMul v)) ?_
    (character_vanishes_on_cyclotomic_generator_intersection l hlevel χ hχ hM)
  intro g u v h
  have hc : characterConjugation H g v = u := by
    apply Subtype.ext
    rw [characterConjugation_val, mul_assoc, h, inv_mul_cancel_left]
  exact ((congrArg (fun y => ρ g (f y)) hc).symm.trans (hconj g v)).symm

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_cyclotomicCharacter_cocycle
