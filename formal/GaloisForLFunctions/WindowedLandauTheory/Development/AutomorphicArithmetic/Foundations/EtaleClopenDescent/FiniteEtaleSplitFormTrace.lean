import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.FiniteEtaleSplitTrace

/-! The split trace identity on coefficients extends to differential
forms by the étale scalar extension equivalence. -/

noncomputable section

open TensorProduct
open scoped BigOperators

namespace GlobalTheory.SchemeCohomology

theorem finiteEtaleFormTrace_split {k A B C D J : Type*}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Fintype J]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower A B D]
    [IsScalarTower A C D] [Algebra.IsPushout A C B D]
    [Module.Finite A B] [Algebra.Etale A B] [Module.Finite C D] [Algebra.Etale C D]
    (e : D ≃ₐ[C] (J → C)) (σ : J → (B →ₐ[A] C))
    (hσ : ∀ b j, e (algebraMap B D b) j = σ j b)
    (n : ℕ) (ω : ExteriorDifferentials k B n) :
    ExteriorDifferentials.map (IsScalarTower.toAlgHom k A C) n (finiteEtaleFormTrace k A B n ω) =
      ∑ j, ExteriorDifferentials.map ((σ j).restrictScalars k) n ω := by
  let a := IsScalarTower.toAlgHom k A B
  let c := IsScalarTower.toAlgHom k A C
  let b := algebraFormPullback_isBaseChange k A B n
  have he (j : J) : ((σ j).restrictScalars k).comp a = c :=
    AlgHom.ext ((σ j).commutes)
  have hp (j : J) (z : ExteriorDifferentials k A n) :
      ExteriorDifferentials.map ((σ j).restrictScalars k) n (algebraFormPullback k A B n z) =
        ExteriorDifferentials.map c n z := by
    rw [algebraFormPullback_eq_map k A B a rfl, ← ExteriorDifferentials.map_comp, he]
  obtain ⟨t, rfl⟩ := b.equiv.surjective ω
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, Finset.sum_add_distrib]
  | tmul x z =>
    rw [b.equiv_tmul, finiteEtaleFormTrace_smul_pullback, LinearMap.map_smulₛₗ]
    have ht := finiteEtaleAlgebraTrace_split (A := A) (B := B) (C := C) (D := D) e x
    simp only [hσ] at ht
    change (algebraMap A C (finiteEtaleAlgebraTrace A B x)) • ExteriorDifferentials.map c n z = _
    rw [ht, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smulₛₗ, hp]
    rfl

end GlobalTheory.SchemeCohomology

#print axioms GlobalTheory.SchemeCohomology.finiteEtaleFormTrace_split
