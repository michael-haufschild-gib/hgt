import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightedSections
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.FieldTheory.AlgebraicClosure

/-! Two geometric points over the same scheme point have a common
refinement by amalgamating their fields over the residue field. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct

namespace UpperTheory.Gal.TranscendenceTraces

theorem geometricPoint_factor_residue {X : Scheme.{0}} {K : Type} [Field K]
    (z : gp K ⟶ X) {x : X} (hx : pt z = x) :
    ∃ φ : X.residueField x ⟶ CommRingCat.of K, z = Spec.map φ ≫ X.fromSpecResidueField x := by
  subst x
  exact ⟨_, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X z).symm⟩

theorem geometricPoints_common_refinement {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
    (z : gp Ω ⟶ X) (z' : gp Ω' ⟶ X) (h : pt z = pt z') :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L), ∃ (b : gp L ⟶ gp Ω) (b' : gp L ⟶ gp Ω'),
      b ≫ z = b' ≫ z' := by
  obtain ⟨x, hx⟩ : ∃ x, pt z = x := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := geometricPoint_factor_residue z hx
  obtain ⟨φ', hφ'⟩ := geometricPoint_factor_residue z' (h.symm.trans hx)
  have i1 : Function.Injective φ.hom := φ.hom.injective
  have i2 : Function.Injective φ'.hom := φ'.hom.injective
  letI := φ.hom.toAlgebra
  letI := φ'.hom.toAlgebra
  haveI : Nontrivial (TensorProduct (X.residueField x) Ω Ω') :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ i1 i2
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct (X.residueField x) Ω Ω')
  letI := Ideal.Quotient.field M
  let ψ : TensorProduct (X.residueField x) Ω Ω' →+* AlgebraicClosure (TensorProduct (X.residueField x) Ω Ω' ⧸ M) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk M)
  have e1 : ∀ c, (φ.hom c ⊗ₜ[X.residueField x] (1 : Ω') : TensorProduct (X.residueField x) Ω Ω') =
      (1 : Ω) ⊗ₜ (φ'.hom c) := by
    intro c
    change algebraMap _ Ω c ⊗ₜ _ = _ ⊗ₜ algebraMap _ Ω' c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  refine ⟨AlgebraicClosure (TensorProduct (X.residueField x) Ω Ω' ⧸ M), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (ψ.comp Algebra.TensorProduct.includeLeftRingHom)),
    Spec.map (CommRingCat.ofHom (ψ.comp (Algebra.TensorProduct.includeRight :
      Ω' →ₐ[X.residueField x] TensorProduct (X.residueField x) Ω Ω').toRingHom)), ?_⟩
  rw [hφ, hφ', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext c
  simp [e1]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.geometricPoints_common_refinement
