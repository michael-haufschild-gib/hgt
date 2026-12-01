import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! Isometric embeddings of a dense algebraic subfield extend to an automorphism of the algebraic closure. -/

noncomputable section

open Polynomial

namespace GlobalTheory.LocDec

theorem exists_algEquiv_of_norm_eq (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] (E Ω : Type) [Field E] [Algebra E K] [Field Ω] [Algebra E Ω]
    (hE : DenseRange (algebraMap E K)) :
    letI : NormedField (AlgebraicClosure K) := spectralNorm.normedField K (AlgebraicClosure K)
    ∀ (j j' : Ω →ₐ[E] AlgebraicClosure K), DenseRange j → (∀ x, ‖j' x‖ = ‖j x‖) →
      ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ x, τ (j x) = j' x := by
  letI : NormedField (AlgebraicClosure K) := spectralNorm.normedField K (AlgebraicClosure K)
  letI : NormedAlgebra K (AlgebraicClosure K) := spectralNorm.normedAlgebra K (AlgebraicClosure K)
  intro j j' hd h
  let Kb := AlgebraicClosure K
  let C := UniformSpace.Completion Kb
  let : NormedField Ω := NormedField.induced Ω Kb j.toRingHom j.injective
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm j fun _ => rfl
  let f : Ω →+* C := (UniformSpace.Completion.coeRingHom : Kb →+* C).comp j'.toRingHom
  have hf : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    change ‖((j' x : Kb) : C)‖ = ‖j x‖
    rw [UniformSpace.Completion.norm_coe, h]
  let t : Kb →+* C :=
    IsDenseInducing.extendRingHom hj.isUniformInducing hd hf.uniformContinuous
  have ht : ∀ x, t (j x) = f x := fun x =>
    uniformly_extend_of_ind hj.isUniformInducing hd hf.uniformContinuous x
  have htc : Continuous t :=
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd hf.uniformContinuous).continuous
  have : IsScalarTower K Kb C := inferInstance
  have hcoe : ∀ y : Kb, algebraMap Kb C y = (y : C) := fun y => rfl
  have hq : ∀ x : K, t (algebraMap K Kb x) = algebraMap K C x := by
    have hcC : Continuous (algebraMap K C) := by
      have e : (algebraMap K C : K → C) = fun x => ((algebraMap K Kb x : Kb) : C) :=
        funext fun x => IsScalarTower.algebraMap_apply K Kb C x
      rw [e]
      exact (UniformSpace.Completion.continuous_coe Kb).comp (continuous_algebraMap K Kb)
    have := hE.equalizer (htc.comp (continuous_algebraMap K Kb)) hcC (by
      funext e
      simp only [Function.comp_apply]
      have e1 : algebraMap K Kb (algebraMap E K e) = j (algebraMap E Ω e) := by
        rw [AlgHom.commutes]; exact (IsScalarTower.algebraMap_apply E K Kb e).symm
      rw [e1, ht]
      change ((j' (algebraMap E Ω e) : Kb) : C) = ((algebraMap K Kb (algebraMap E K e) : Kb) : C)
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply E K Kb e])
    exact congrFun this
  let ta : Kb →ₐ[K] C := ⟨t, hq⟩
  refine ⟨ta.restrictNormal' Kb, fun x => ?_⟩
  apply (algebraMap Kb C).injective
  exact (ta.restrictNormal_commutes Kb (j x)).trans (ht x)

end GlobalTheory.LocDec

end

#print axioms GlobalTheory.LocDec.exists_algEquiv_of_norm_eq
