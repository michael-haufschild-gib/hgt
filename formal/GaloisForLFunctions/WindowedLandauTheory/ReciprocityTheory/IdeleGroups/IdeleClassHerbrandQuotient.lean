import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedSUnitHerbrandQuotient
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleHerbrandQuotient
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientExactness

/-! The S-unit and S-idele Herbrand quotients have the same product of
local degrees. Multiplicativity gives the global degree for idele classes. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GaloisForLFunctions GroundTheory.ProfCoh
open GroundTheory.Global GroundTheory.GroupCoh GroundTheory.LocalField

private theorem cyclicOperators_commute {H A B : Type} [Group H] [Fintype H]
    [AddCommGroup A] [AddCommGroup B]
    (ρ : Representation ℤ H A) (τ : Representation ℤ H B)
    (f : A →+ B) (hf : ∀ g a, f (ρ g a) = τ g (f a)) (σ : H) :
    (∀ a, f (cycSubOne ρ σ a) = cycSubOne τ σ (f a)) ∧
      (∀ a, f (cycNorm ρ a) = cycNorm τ (f a)) := by
  constructor
  · intro a
    rw [cycSubOne_apply, cycSubOne_apply, map_sub, hf]
  · intro a
    rw [cycNorm_apply, cycNorm_apply, map_sum]
    exact Finset.sum_congr rfl fun g _ => hf g a

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
attribute [local instance] primeMulAction

theorem cycHerbrand_ideleClassRep (σ : G) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    HasHerbrandQuotient (cycSubOne (ideleClassRep K L).ρ σ) (cycNorm (ideleClassRep K L).ρ) ∧
    cycHerbrand (ideleClassRep K L).ρ σ = Module.finrank K L := by
  classical
  obtain ⟨S, -, hram, hK, hL⟩ := exists_finset_unramified_principalOutside K L G ∅
  let T := galoisPrimesAbove K L S
  let U := (sIdeles (T : Set (HeightOneSpectrum (𝓞 L)))).comap (diagonal L)
  letI := sIdelesGaloisAction T
  letI := sUnitsGaloisAction T
  let i := sUnitsToSIdeles (T : Set (HeightOneSpectrum (𝓞 L)))
  let p := sIdelesToClasses (T : Set (HeightOneSpectrum (𝓞 L)))
  let V := sIdeles (T : Set (HeightOneSpectrum (𝓞 L)))
  let iA : Additive U →+ Additive V := i.toAdditive
  let pA : Additive V →+ Additive (IdeleClassGroup L) := p.toAdditive
  let ρA : Representation ℤ G (Additive U) := restrictedSUnitRep (L := L) S
  let ρB : Representation ℤ G (Additive V) := (restrictedIdeleRep K L S).ρ
  let ρC := (ideleClassRep K L).ρ
  have hi : Function.Injective iA := sUnitsToSIdeles_injective _
  have hp : Function.Surjective pA := sIdelesToClasses_surjective _ hL
  have hex : Function.Exact iA pA := by
    intro b
    change b.toMul ∈ p.ker ↔ b.toMul ∈ i.range
    rw [show i.range = p.ker from range_sUnitsToSIdeles _]
  have hiG (g : G) (a : Additive U) : iA (ρA g a) = ρB g (iA a) :=
    congrArg Additive.ofMul (sUnitsToSIdeles_smul T g a.toMul)
  have hpG (g : G) (b : Additive V) : pA (ρB g b) = ρC g (pA b) :=
    congrArg Additive.ofMul (sIdelesToClasses_smul T g b.toMul)
  obtain ⟨hiSub, hiNorm⟩ := cyclicOperators_commute ρA ρB iA hiG σ
  obtain ⟨hpSub, hpNorm⟩ := cyclicOperators_commute ρB ρC pA hpG σ
  have hfg := cycSubOne_cycNorm ρB σ
  have hgf := cycNorm_cycSubOne ρB σ
  obtain ⟨hA, hAeq⟩ := cycHerbrand_restrictedSUnitRep S hram hK σ hσ
  obtain ⟨hB, hBeq⟩ := cycHerbrand_restrictedIdeleRep S hram σ hσ
  have hC : HasHerbrandQuotient (cycSubOne ρC σ) (cycNorm ρC) :=
    HasHerbrandQuotient.of_shortExact_left_mid hi hp hex hiSub hiNorm hpSub hpNorm hfg hgf hA hB
  have hmul : cycHerbrand ρB σ = cycHerbrand ρA σ * cycHerbrand ρC σ :=
    herbrandQuotient_eq_mul_of_shortExact hi hp hex hiSub hiNorm hpSub hpNorm hfg hgf hA hC
  change cycHerbrand ρA σ = _ at hAeq
  change cycHerbrand ρB σ = _ at hBeq
  rw [hAeq, hBeq] at hmul
  have hP : (localDegreesProduct (L := L) S : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (localDegreesProduct_ne_zero S)
  have hD : (Module.finrank K L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact ⟨hC, mul_left_cancel₀ (div_ne_zero hP hD)
    (hmul.symm.trans (div_mul_cancel₀ _ hD).symm)⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.cycHerbrand_ideleClassRep
