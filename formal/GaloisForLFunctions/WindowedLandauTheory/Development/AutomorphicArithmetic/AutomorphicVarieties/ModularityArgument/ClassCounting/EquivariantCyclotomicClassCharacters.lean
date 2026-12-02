import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.BoundedCyclotomicCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicQuotientTorsion
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerClassCharacterDivisors
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerCyclotomicLayerGenerators
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.OrdinaryArtinFrobenius
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.UnramifiedAbsoluteCharacterFactor

/-! Class field reciprocity sends an equivariant unramified character at a finite
cyclotomic level to an equivariant class group character. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology GlobalTheory.Reciprocity Multiplicative
open UpperTheory.V.Kum UpperTheory.V.Tower

namespace UpperTheory.V.ZK

variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (l E : ℕ) [Fact l.Prime]

private theorem cyclotomicCharacter_unramified_relative (n : ℕ)
    (ψ : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n)
    (A : ValuationSubring Ω) :
    Ine (F := Fn L Ω l n) A ≤
      (ψ.val.comp (Fn L Ω l n).fixingSubgroupEquiv.symm.toMonoidHom).ker := by
  intro s hs
  let x := (Fn L Ω l n).fixingSubgroupEquiv.symm s
  change ψ.val x = 1
  apply IsCyclotomicEquivariantCharacter.unramified l E ψ.2.1 A x
  refine ⟨mem_Dec.mpr ?_, hs.2⟩
  exact mem_Dec.mp hs.1

private theorem cyclotomicCharacter_conjugation (n : ℕ)
    (ψ : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n)
    [IsGalois L (Fn L Ω l n)] (g : Gal(Ω/L)) (s : Gal(Ω/Fn L Ω l n)) :
    let e := (Fn L Ω l n).fixingSubgroupEquiv
    toAdd (ψ.val (e.symm (relativeAutConj L (Fn L Ω l n) Ω g⁻¹ s))) =
      (((cycZ L Ω l g) ^ E : ℤ_[l]ˣ) : ℤ_[l]) • toAdd (ψ.val (e.symm s)) := by
  dsimp only
  let e := (Fn L Ω l n).fixingSubgroupEquiv
  let x := e.symm s
  have hK := cyclotomicFixingSubgroup_normal (F := L) (Ω := Ω) l n
  let t : cyclotomicFixingSubgroup L Ω l n :=
    ⟨g⁻¹ * x.val * (g⁻¹)⁻¹, hK.conj_mem x.val x.2 g⁻¹⟩
  have ht : e.symm (relativeAutConj L (Fn L Ω l n) Ω g⁻¹ s) = t := by
    exact Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have h := congrArg toAdd (ψ.2.1.equivariant g⁻¹ x)
  change toAdd (ψ.val t) =
    (((cycZ L Ω l g⁻¹) ^ (-(E : ℤ)) : ℤ_[l]ˣ) : ℤ_[l]) • toAdd (ψ.val x) at h
  rw [map_inv, inv_zpow', neg_neg, zpow_natCast] at h
  change toAdd (ψ.val (e.symm (relativeAutConj L (Fn L Ω l n) Ω g⁻¹ s))) = _
  rw [ht, h]

theorem exists_injective_cyclotomicClassCharacters (c n : ℕ) (hTop : TopRoot l c L)
    (hcn : c ≤ n) (hn : 2 ≤ n) :
    ∃ (ζ : (𝓞 (Fn L Ω l n))ˣ) (γ : Fn L Ω l n ≃ₐ[L] Fn L Ω l n),
      Lay l c n ζ γ ∧
      ∃ f : BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n → EqHom γ ((1 + l ^ c) ^ E) (l ^ n),
        Function.Injective f := by
  classical
  let F := Fn L Ω l n
  let K := cyclotomicFixingSubgroup L Ω l n
  let X := BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E n
  letI : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) F⟩
  letI : IsTotallyComplex F := (fnCyc L Ω l n).2.2 hn
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : IsCyclotomicExtension {l ^ n} L F := (fnCyc L Ω l n).1
  letI : IsAbelianGalois L F := IsCyclotomicExtension.isAbelianGalois {l ^ n} L F
  obtain ⟨ζ, γ, hLay, g, hγ, hg⟩ := exists_selmer_cyclotomic_layer L Ω l c n hTop hcn
  have hr : AlgEquiv.restrictNormalHom F g = γ := by
    exact AlgEquiv.ext fun x =>
      Subtype.ext ((AlgEquiv.restrictNormal_commutes g F x).trans (hγ x).symm)
  have hr' : AlgEquiv.restrictNormalHom F g⁻¹ = γ⁻¹ := by rw [map_inv, hr]
  have hscalar :
      PadicInt.toZModPow n (((cycZ L Ω l g) ^ E : ℤ_[l]ˣ) : ℤ_[l]) =
        (((1 + l ^ c) ^ E : ℕ) : ZMod (l ^ n)) := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    change (cycMod (F := L) (Ω := Ω) l n g : ZMod (l ^ n)) ^ E = _
    rw [hg, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  obtain ⟨a, ha, hm⟩ := exists_open_quotient_global_idelic_artin F Ω
  obtain ⟨d, hdopen, hd⟩ := exists_ordinaryClassArtinFactor F Ω a ha hm
  let π := d.comp (toMaxAb F Ω)
  have hπ := (ordinaryClassArtinFactor_properties F Ω a ha hm d hdopen hd).1
  let e := F.fixingSubgroupEquiv
  obtain ⟨ι, hι, hιrange, hιsmul⟩ := zmodToQZ l n
  let j : Multiplicative (ZMod (l ^ n)) →* Multiplicative (QZ l) :=
    { toFun := fun z => ofAdd (ι (toAdd z))
      map_one' := congrArg ofAdd ι.map_zero
      map_mul' := fun x y => congrArg ofAdd (ι.map_add (toAdd x) (toAdd y)) }
  have hj : Function.Injective j := ofAdd.injective.comp (hι.comp toAdd.injective)
  have hpick (ψ : X) :
      ∃ θ : {θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod (l ^ n)) //
        ∀ x, toAdd (θ (clMap (γ⁻¹ : F ≃ₐ[L] F).toRingEquiv x)) =
          (((1 + l ^ c) ^ E : ℕ) : ZMod (l ^ n)) * toAdd (θ x)},
        ∀ x : K, j (θ.val (π (e x))) = ψ.val x := by
    let χ : Gal(Ω/F) →* Multiplicative (QZ l) := ψ.val.comp e.symm.toMonoidHom
    have hopen : IsOpen (χ.ker : Set Gal(Ω/F)) :=
      ψ.2.1.open_ker.preimage (continuous_cyclotomicFixingSubgroup_equiv_symm L Ω l n)
    have hI (A : ValuationSubring Ω) : Ine (F := F) A ≤ χ.ker :=
      cyclotomicCharacter_unramified_relative l E n ψ A
    obtain ⟨η, hη⟩ := unramifiedAbsoluteCharacter_factors_classGroup F Ω a ha hm d hd χ hopen hI
    have hfac (s : Gal(Ω/F)) : η (π s) = ψ.val (e.symm s) :=
      DFunLike.congr_fun hη s
    have hcoord (y : ClassGroup (𝓞 F)) : ∃ z, j z = η y := by
      obtain ⟨s, rfl⟩ := hπ y
      obtain ⟨z, hz⟩ := (hιrange _).2 (ψ.2.2 (e.symm s))
      exact ⟨ofAdd z, (congrArg ofAdd hz).trans (hfac s).symm⟩
    choose z hz using hcoord
    let θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod (l ^ n)) :=
      { toFun := z
        map_one' := hj (by rw [hz 1, map_one η, map_one j])
        map_mul' := fun x y => hj (by rw [hz (x * y), map_mul η, map_mul j, hz x, hz y]) }
    have hθ (y : ClassGroup (𝓞 F)) : ι (toAdd (θ y)) = toAdd (η y) :=
      congrArg toAdd (hz y)
    have hc : ∀ y, toAdd (θ (clMap (γ⁻¹ : F ≃ₐ[L] F).toRingEquiv y)) =
        (((1 + l ^ c) ^ E : ℕ) : ZMod (l ^ n)) * toAdd (θ y) := by
      intro y
      obtain ⟨s, rfl⟩ := hπ y
      have hconj : π (relativeAutConj L F Ω g⁻¹ s) =
          clMap (γ⁻¹ : F ≃ₐ[L] F).toRingEquiv (π s) := by
        rw [← hr']
        exact ordinaryClassArtin_conjugate L Ω F a ha hm d hdopen hd g⁻¹ s
      apply hι
      rw [hθ, ← hscalar, hιsmul, hθ, ← hconj, hfac, hfac]
      exact cyclotomicCharacter_conjugation l E n ψ g s
    exact ⟨⟨θ, hc⟩, fun x => (hz _).trans ((hfac (e x)).trans (congrArg ψ.val (e.symm_apply_apply x)))⟩
  choose θ hθ using hpick
  obtain ⟨f, hf⟩ := exists_injective_class_character_to_eqHom γ ((1 + l ^ c) ^ E) (l ^ n)
  refine ⟨ζ, γ, hLay, fun ψ => f (θ ψ), ?_⟩
  intro ψ χ he
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  rw [← hθ ψ x, ← hθ χ x, hf he]

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.exists_injective_cyclotomicClassCharacters
