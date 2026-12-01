import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryIdelicCharacterFactor
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.GlobalArtinInertiaImage
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.FinitePrimeDualCardinality

/-! Every continuous unramified abelian character of a totally
complex number field factors through its ordinary class group.
The same Artin map serves all characters, so the class-group
power index bounds the number of characters of prime exponent. -/

noncomputable section

open NumberField IsDedekindDomain IntermediateField
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open scoped commutatorElement

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

private theorem exists_finiteAbelianStage_of_open_abelian_ker {D : Type} [CommGroup D]
    (χ : Gal(Ω/K) →* D) (hχ : IsOpen (χ.ker : Set Gal(Ω/K))) :
    ∃ V : finiteAbelianExtensions K Ω,
      letI := V.2.2
      ∃ β : Gal((V : IntermediateField K Ω)/K) →* D,
        β.comp (AlgEquiv.restrictNormalHom (V : IntermediateField K Ω)) = χ := by
  let L := IntermediateField.fixedField χ.ker
  let H : ClosedSubgroup Gal(Ω/K) := ⟨χ.ker, χ.ker.isClosed_of_isOpen hχ⟩
  have hfix : L.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  letI : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (by rw [hfix]; exact hχ)
  letI : IsGalois K L := IsGalois.of_fixedField_normal_subgroup χ.ker
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := Ω)
  have hrk : r.ker = χ.ker := L.restrictNormalHom_ker.trans hfix
  letI : IsAbelianGalois K L :=
    { is_comm := ⟨fun g h => by
        obtain ⟨u, rfl⟩ := hr g
        obtain ⟨v, rfl⟩ := hr h
        rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
        change ⁅u, v⁆ ∈ r.ker
        rw [hrk]
        exact commutator_le_ker_of_comm χ (Subgroup.commutator_mem_commutator trivial trivial)⟩ }
  refine ⟨⟨L, inferInstance, inferInstance⟩, r.liftOfSurjective hr ⟨χ, hrk.le⟩, ?_⟩
  change ((r.liftOfSurjective hr) ⟨χ, hrk.le⟩).comp r = χ
  exact r.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hr) ⟨χ, hrk.le⟩

variable [IsTotallyComplex K]

theorem unramifiedAbsoluteCharacter_factors_classGroup {D : Type} [CommGroup D]
    (a : CompactIdeleClassQuotient K →* Gal(maximalAbelianExtension K Ω/K))
    (ha : IsOpenQuotientMap a) (hm : MatchesFiniteIdelicArtin K Ω a)
    (c : Gal(maximalAbelianExtension K Ω/K) →* ClassGroup (𝓞 K))
    (hc : c.comp (a.comp (ideleClassToCompact K)) = ideleClassToOrdinary K)
    (χ : Gal(Ω/K) →* D) (ho : IsOpen (χ.ker : Set Gal(Ω/K)))
    (hχ : ∀ A : ValuationSubring Ω, Ine (F := K) A ≤ χ.ker) :
    ∃ θ : ClassGroup (𝓞 K) →* D, θ.comp (c.comp (toMaxAb K Ω)) = χ := by
  obtain ⟨V, β, hβ⟩ := exists_finiteAbelianStage_of_open_abelian_ker K Ω χ ho
  let L := (V : IntermediateField K Ω)
  letI := V.2.1
  letI := V.2.2
  let f := finiteStageArtin K Ω a V
  have hf : IsFiniteIdelicArtin f := finiteStageArtin_isFiniteIdelicArtin K Ω a hm V
  have hu (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) (hu : u ∈ unitsLevel v 0) :
      β (f (finiteEmbedding v u)) = 1 := by
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
    obtain ⟨σ, hσ⟩ := exists_Ine_of_localUnit_artin K Ω a hm hA u hu
    change β (restrictAbPi K Ω (a (toCompactIdeleClassQuotient K (finiteEmbedding v u))) V) = 1
    rw [← hσ, restrictAbPi_toMaxAb K Ω]
    change (β.comp (AlgEquiv.restrictNormalHom L)) σ.val = 1
    rw [hβ]
    exact hχ A σ.2
  obtain ⟨θ, hθ⟩ := exists_classGroupFactor_of_trivial_local_units f hf β hu
    (finiteStageArtin_diagonal K Ω a V)
  refine ⟨θ, MonoidHom.ext fun σ => ?_⟩
  obtain ⟨y, hy⟩ := (ha.surjective.comp (QuotientGroup.mk'_surjective _)) (toMaxAb K Ω σ)
  change a (toCompactIdeleClassQuotient K y) = toMaxAb K Ω σ at hy
  have hc' := congrArg (fun g : IdeleClassGroup K →* ClassGroup (𝓞 K) => g (IdeleClassGroup.mk K y)) hc
  change c (a (toCompactIdeleClassQuotient K y)) = toOrdinaryClassGroup K y at hc'
  have hf' : f y = AlgEquiv.restrictNormalHom L σ := by
    change restrictAbPi K Ω (a (toCompactIdeleClassQuotient K y)) V = _
    rw [hy, restrictAbPi_toMaxAb]
  have hθ' := congrArg (fun g : IdeleGroup K →* D => g y) hθ
  change θ (toOrdinaryClassGroup K y) = β (f y) at hθ'
  change θ (c (toMaxAb K Ω σ)) = χ σ
  rw [← hy, hc', hθ', hf']
  exact congrArg (fun g : Gal(Ω/K) →* D => g σ) hβ

theorem card_unramified_absolute_characters_le_classGroup (l : ℕ) [Fact l.Prime] :
    let X := {χ : Gal(Ω/K) →* Multiplicative (ZMod l) //
      IsOpen (χ.ker : Set Gal(Ω/K)) ∧ ∀ A : ValuationSubring Ω, Ine (F := K) A ≤ χ.ker}
    Finite X ∧ Nat.card X ≤ (powMonoidHom l : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range.index := by
  intro X
  obtain ⟨a, ha, hm⟩ := exists_open_quotient_global_idelic_artin K Ω
  obtain ⟨c, _, hc⟩ := exists_ordinaryClassArtinFactor K Ω a ha hm
  choose θ hθ using fun χ : X =>
    unramifiedAbsoluteCharacter_factors_classGroup K Ω a ha hm c hc χ.val χ.2.1 χ.2.2
  have hi : Function.Injective θ := fun χ ψ h => Subtype.ext
    ((hθ χ).symm.trans ((congrArg (fun g => g.comp (c.comp (toMaxAb K Ω))) h).trans (hθ ψ)))
  letI : Finite (ClassGroup (𝓞 K) →* Multiplicative (ZMod l)) :=
    Finite.of_injective (fun g : ClassGroup (𝓞 K) →* Multiplicative (ZMod l) => (g : ClassGroup (𝓞 K) → Multiplicative (ZMod l))) DFunLike.coe_injective
  exact ⟨Finite.of_injective θ hi,
    (Nat.card_le_card_of_injective θ hi).trans
      (UpperTheory.V.FW.card_prime_dual_eq_powerIndex (ClassGroup (𝓞 K)) l).le⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.card_unramified_absolute_characters_le_classGroup
