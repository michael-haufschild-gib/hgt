import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicAbsoluteSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters

/-! The rational absolute subgroup of a cyclotomic layer is the fixing
subgroup of its base intersected with the finite cyclotomic kernel. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.V.Kum

namespace UpperTheory.V.Two

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra ℚ Ω]
    [Algebra F Ω] [IsAlgClosure ℚ Ω]

private theorem galChar_restrictScalars_eq_cycMod [IsScalarTower ℚ F Ω]
    (l n : ℕ) [Fact l.Prime] (g : G F Ω) :
    galChar Ω (l ^ n) (g.restrictScalars ℚ) = cycMod (F := F) (Ω := Ω) l n g := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  have hpow : g ζ = ζ ^ (cycMod (F := F) (Ω := Ω) l n g : ZMod (l ^ n)).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G F Ω) Ω g) ζ hζ.pow_eq_one
  apply Units.ext
  exact (galChar_eq_of_primitiveRoot Ω (l ^ n) (g.restrictScalars ℚ) ζ hζ _ hpow).trans
    (ZMod.natCast_zmod_val _)

theorem galOf_cyclotomicLayer (l n : ℕ) [Fact l.Prime] :
    galOf ℚ (Fn F Ω l n) Ω = galOf ℚ F Ω ⊓ (galChar Ω (l ^ n)).ker := by
  letI : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : IsAlgClosure F Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  ext σ
  change (∀ x : Fn F Ω l n, σ x.val = x.val) ↔
    (∀ y : F, σ (algebraMap F Ω y) = algebraMap F Ω y) ∧ galChar Ω (l ^ n) σ = 1
  have htransport (h : ∀ y : F, σ (algebraMap F Ω y) = algebraMap F Ω y) :
      (∀ x : Fn F Ω l n, σ x.val = x.val) ↔ galChar Ω (l ^ n) σ = 1 := by
    let τ : G F Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) h
    have hτ : τ.restrictScalars ℚ = σ := AlgEquiv.ext fun _ => rfl
    have hs : τ ∈ cyclotomicFixingSubgroup F Ω l n ↔ ∀ x : Fn F Ω l n, σ x.val = x.val := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      constructor
      · exact fun h x => h x.val x.2
      · exact fun h x hx => h ⟨x, hx⟩
    have hc := galChar_restrictScalars_eq_cycMod l n τ
    rw [hτ] at hc
    rw [← hs, cyclotomicFixingSubgroup_eq_ker_cycMod, MonoidHom.mem_ker, hc]
  constructor
  · intro h
    have hF (y : F) : σ (algebraMap F Ω y) = algebraMap F Ω y :=
      h ⟨algebraMap F Ω y, IntermediateField.algebraMap_mem _ _⟩
    exact ⟨hF, (htransport hF).mp h⟩
  · rintro ⟨hF, h⟩
    exact (htransport hF).mpr h

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.galOf_cyclotomicLayer
