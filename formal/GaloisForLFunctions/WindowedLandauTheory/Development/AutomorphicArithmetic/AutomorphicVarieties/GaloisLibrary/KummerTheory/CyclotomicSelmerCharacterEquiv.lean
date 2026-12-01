import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLocalCorrection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicCocycleExtension

/-! For a nonzero twist, Selmer classes are exactly the invariant
locally constant characters of the infinite cyclotomic fixing group
with the prescribed local vanishing conditions. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (e : ℤ)

local notation "H" => MonoidHom.ker (cycZ F Ω l)
local notation "ρ" => absoluteQzTwist F Ω l e
local notation "S" => absoluteSelmer ρ (Above F l)
local notation "D" => cyclotomicCharacterModule (F := F) (Ω := Ω) l l
local notation "T" => cyclotomicCharacterTwist (F := F) (Ω := Ω) l l e

theorem cyclotomicSelmerCharacterMap_injective (hF : HasMuQ l F) (he : e ≠ 0) :
    Function.Injective (cyclotomicSelmerCharacterMap (F := F) (Ω := Ω) l e) := by
  intro x y h
  apply Subtype.ext
  apply h1RestrictionFunction_injective ρ H (absoluteQzTwist_eq_one_on_cyclotomicKernel l e)
    (resH1_cyclotomicKernel_injective l hF he)
  exact congrArg (fun χ : (T).invariants => χ.val.val) h

theorem cyclotomicSelmerCharacterMap_surjective (hF : HasMuQ l F) (he : e ≠ 0) :
    Function.Surjective (cyclotomicSelmerCharacterMap (F := F) (Ω := Ω) l e) := by
  intro χ
  let f : Additive H →+ QZ l :=
    { toFun := fun u => χ.val.val (Additive.toMul u)
      map_zero' := by
        have h := χ.val.property.2.1 1 1
        rw [mul_one] at h
        exact left_eq_add.mp h
      map_add' := fun u v => χ.val.property.2.1 (Additive.toMul u) (Additive.toMul v) }
  have htr (g : G F Ω) (hg : g ∈ H) (m : QZ l) : ρ g m = m := by
    rw [absoluteQzTwist_eq_one_on_cyclotomicKernel l e g hg, Module.End.one_apply]
  have hconj (g : G F Ω) (u : H) :
      ρ g (f (Additive.ofMul (characterConjugation H g u))) = f (Additive.ofMul u) := by
    have h := (Representation.mem_invariants _ _).mp χ.property g
    exact congrArg (fun x : D => x.val u) h
  obtain ⟨z₀, hz₀, hzχ⟩ := exists_cyclotomicCharacter_cocycle l hF ρ
    (contAction_absoluteQzTwist F Ω l e) htr (qzBasic l).2.1 f χ.val.property.1 hconj
  let z : Z1 ρ := ⟨z₀, hz₀⟩
  have hz : (Submodule.Quotient.mk z : H1 ρ) ∈ S := by
    rw [absoluteSelmer_eq_valuationSelmer l]
    apply (Submodule.mem_iInf _).mpr
    intro A
    apply LinearMap.mem_ker.mpr
    let vanishes (K : Subgroup (G F Ω)) : Prop :=
      resH1 ρ K.subtype continuous_subtype_val (Submodule.Quotient.mk z) = 0
    change vanishes (valuationSelmerSubgroup F l A)
    by_cases hA : A.valuation (l : Ω) < 1
    · have hD : valuationSelmerSubgroup F l A = Dec A := if_pos hA
      apply (congrArg vanishes hD).mpr
      apply local_resH1_eq_zero_of_vanishes_on_cyclotomicKernel l hF he A hA z
      intro g hg
      change z₀ g.val = 0
      rw [hzχ ⟨g.val, hg⟩]
      exact χ.val.property.2.2.2 A hA ⟨g.val, hg⟩ g.property
    · have hI : valuationSelmerSubgroup F l A = Ine A := if_neg hA
      apply (congrArg vanishes hI).mpr
      apply (resH1_mk_eq_zero_iff ρ (Ine A) z).mpr
      refine ⟨0, fun g => ?_⟩
      rw [map_zero, sub_zero]
      have hg : g.val ∈ H := by
        rw [← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ F Ω l]
        exact inertia_le_infiniteCyclotomicFixingSubgroup F Ω l A hA g.property
      change z₀ g.val = 0
      rw [hzχ ⟨g.val, hg⟩]
      exact χ.val.property.2.2.1 A ⟨g.val, hg⟩ g.property
  refine ⟨⟨Submodule.Quotient.mk z, hz⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext u
  rw [cyclotomicSelmerCharacterMap_apply_mk]
  exact hzχ u

def cyclotomicSelmerCharacterEquiv (hF : HasMuQ l F) (he : e ≠ 0) :
    S ≃ₗ[ℤ_[l]] (T).invariants :=
  LinearEquiv.ofBijective (cyclotomicSelmerCharacterMap l e)
    ⟨cyclotomicSelmerCharacterMap_injective l e hF he,
      cyclotomicSelmerCharacterMap_surjective l e hF he⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicSelmerCharacterEquiv
