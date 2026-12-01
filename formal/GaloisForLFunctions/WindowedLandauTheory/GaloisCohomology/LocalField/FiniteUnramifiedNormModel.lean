import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.HenselianRootsOfUnity
import GaloisForLFunctions.HTGeometry.ABHN.NonarchimedeanLocalFieldIntegralNorm

/-! The finite unramified root lift supplies a primitive root and norms of all integral units. -/

noncomputable section

open GaloisForLFunctions.HTGeometry.ABHN
open scoped ValuativeRel

namespace GlobalTheory.CompanionTheory.LocalField

/-- A degree-\(n\) unramified model contains a primitive \(q^n-1\) root of unity and
every integral unit of the base is a norm. -/
theorem exists_unramified_norm_model (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) [NeZero n] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      Module.finrank K L = n ∧
      (∃ ξ : L, IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ n - 1)) ∧
      ∀ a : 𝒪[K]ˣ, ∃ b : L, Algebra.norm K b = ((a : 𝒪[K]) : K) := by
  obtain ⟨f, g, hf, hgmonic, hg, hfg, hdeg, _⟩ :=
    nonarchimedeanLocalField_exists_finiteUnramifiedDVRLift_of_natDegree K n
  let R := 𝒪[K]
  let B := AdjoinRoot f
  letI : IsDomain B := nonarchimedeanLocalFieldAdjoinRoot_isDomain K f hf g hfg hg
  let L := FractionRing B
  let j : R →+* L := (algebraMap B L).comp (AdjoinRoot.of f)
  have hinj : Function.Injective j :=
    (IsFractionRing.injective B L).comp (AdjoinRoot.of.injective_of_degree_ne_zero
      (nonarchimedeanLocalFieldAdjoinRoot_degree_ne_zero K f hf g hfg hg))
  letI : FaithfulSMul R B :=
    (faithfulSMul_iff_algebraMap_injective R B).mpr
      (AdjoinRoot.of.injective_of_degree_ne_zero
        (nonarchimedeanLocalFieldAdjoinRoot_degree_ne_zero K f hf g hfg hg))
  letI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hinj
  letI : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  letI : Algebra K L := RingHom.toAlgebra (IsFractionRing.lift hinj)
  have hfin : FiniteDimensional K L :=
    nonarchimedeanLocalFieldAdjoinRootFractionField_finiteDimensionalOverBase K f hf g hfg hg
  have hrank : Module.finrank K L = n :=
    (nonarchimedeanLocalFieldAdjoinRootFractionField_finrankOverBase K f hf g hfg hg).trans hdeg
  refine ⟨L, inferInstance, inferInstance, hfin, hrank, ?_, ?_⟩
  · letI : IsLocalRing B := nonarchimedeanLocalFieldAdjoinRootIsLocalRing K f hf g hfg hg
    letI : HenselianRing B (IsLocalRing.maximalIdeal B) :=
      nonarchimedeanLocalFieldAdjoinRoot_henselianRing K f hf g hfg hg
    letI : Finite (IsLocalRing.ResidueField B) :=
      nonarchimedeanLocalFieldAdjoinRootResidueField_finite K f hf g hgmonic hfg hg
    obtain ⟨ξ, hξ⟩ := exists_primitiveRoot_of_finite_residue B
    rw [nonarchimedeanLocalFieldAdjoinRootResidueField_natCard K f hf g hgmonic hfg hg, hdeg] at hξ
    exact ⟨algebraMap B L ξ, hξ.map_of_injective (IsFractionRing.injective B L)⟩
  · intro a
    obtain ⟨b, hb⟩ := nonarchimedeanLocalFieldAdjoinRoot_fractionField_norm_surjective_on_integralUnits
      K f hf g hgmonic hfg hg a
    let e := FractionRing.algEquiv R K
    have hcomp : (algebraMap K L).comp (e : FractionRing R →+* K) =
        algebraMap (FractionRing R) L := by
      apply IsFractionRing.ringHom_ext (A := R)
      intro r
      change algebraMap K L (e (algebraMap R (FractionRing R) r)) =
        algebraMap (FractionRing R) L (algebraMap R (FractionRing R) r)
      rw [e.commutes]
      change IsFractionRing.lift hinj (algebraMap R K r) =
        IsFractionRing.lift hinj (algebraMap R (FractionRing R) r)
      rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    refine ⟨algebraMap B L (b : B), ?_⟩
    rw [← Algebra.norm_eq_of_ringEquiv e.toRingEquiv hcomp, hb]
    change e (algebraMap R (FractionRing R) (a : R)) = algebraMap R K (a : R)
    exact e.commutes _

end GlobalTheory.CompanionTheory.LocalField

end

#print axioms GlobalTheory.CompanionTheory.LocalField.exists_unramified_norm_model
