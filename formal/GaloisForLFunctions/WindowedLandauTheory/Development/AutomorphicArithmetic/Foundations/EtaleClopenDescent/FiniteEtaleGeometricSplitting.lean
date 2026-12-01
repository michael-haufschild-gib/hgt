import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IsogenyEtaleTranslation.EtaleGeometricIsomorphism
import Mathlib.RingTheory.Etale.Pi

/-! Geometric points detect a proposed finite product decomposition of an étale algebra. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped BigOperators

namespace GlobalTheory.SchemeCohomology

private theorem bijective_of_geometricRingMaps {D E : Type} [CommRing D] [CommRing E]
    (φ : D →+* E) (hf : Etale (Spec.map (CommRingCat.ofHom φ)))
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : D →+* Ω),
      ∃! y : E →+* Ω, y.comp φ = x) : Function.Bijective φ := by
  let f := CommRingCat.ofHom φ
  letI : Etale (Spec.map f) := hf
  letI : IsIso (Spec.map f) := by
    apply GlobalTheory.isIso_of_existsUnique_geometricPointLift
    intro Ω _ _ z
    obtain ⟨y, hy, hu⟩ := h Ω (Spec.preimage z).hom
    refine ⟨Spec.map (CommRingCat.ofHom y), ?_, ?_⟩
    · change Spec.map (CommRingCat.ofHom y) ≫ Spec.map f = z
      rw [← Spec.map_comp]
      conv_rhs => rw [← Spec.map_preimage z]
      exact congrArg Spec.map (CommRingCat.hom_ext hy)
    · intro w hw
      rw [← Spec.map_preimage w]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply hu
      have he : f ≫ Spec.preimage w = Spec.preimage z := by
        apply Spec.map_injective
        simpa only [Spec.map_comp, Spec.map_preimage] using hw
      exact congrArg CommRingCat.Hom.hom he
  letI : IsIso f := by
    refine ⟨⟨Spec.preimage (inv (Spec.map f)), ?_, ?_⟩⟩
    · apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, IsIso.inv_hom_id]
    · apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, IsIso.hom_inv_id]
  exact ConcreteCategory.bijective_of_isIso f

private theorem exists_eval_of_ringHom {C Ω J : Type} [CommRing C] [Field Ω] [Fintype J]
    (f : (J → C) →+* Ω) :
    ∃ j, f = (f.comp (algebraMap C (J → C))).comp (Pi.evalRingHom (fun _ => C) j) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, f (Pi.single j (1 : C)) ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (by
      have he := congrArg f (Finset.univ_sum_single (1 : J → C))
      simpa only [Pi.one_apply, map_sum, map_one, h, Finset.sum_const_zero] using he.symm)
  refine ⟨j, RingHom.ext fun v => ?_⟩
  change f v = f (algebraMap C (J → C) (v j))
  apply mul_right_cancel₀ hj
  rw [← map_mul, ← map_mul]
  congr 1
  funext i
  by_cases e : i = j
  · subst i
    simp
  · simp [Pi.single_eq_of_ne e]

/-- A family of maps into the base enumerating all geometric lifts identifies
the base-changed étale algebra with a product of copies of the base. -/
theorem exists_etaleTensorProduct_split {A B C J : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Algebra.Etale A B] [Fintype J] (σ : J → B →ₐ[A] C)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : C →+* Ω) (y : B →+* Ω),
      y.comp (algebraMap A B) = x.comp (algebraMap A C) →
      ∃! j, x.comp (σ j).toRingHom = y) :
    ∃ e : C ⊗[A] B ≃ₐ[C] (J → C), ∀ b j, e (1 ⊗ₜ[A] b) j = σ j b := by
  let D := C ⊗[A] B
  let E := J → C
  let φ : D →ₐ[C] E := AlgHom.pi (fun j : J =>
    Algebra.TensorProduct.lift (AlgHom.id C C) (σ j) fun _ _ => Commute.all _ _)
  have hφ (c : C) (b : B) (j : J) : φ (c ⊗ₜ[A] b) j = c * σ j b := by
    rfl
  letI : Algebra D E := φ.toRingHom.toAlgebra
  haveI : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  haveI : Algebra.Etale D E := Algebra.Etale.of_restrictScalars C D E
  have hf : Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ‹Algebra.Etale D E›)
  have hb := bijective_of_geometricRingMaps φ.toRingHom hf (by
    intro Ω _ _ z
    let x : C →+* Ω := z.comp Algebra.TensorProduct.includeLeftRingHom
    let y : B →+* Ω := z.comp (Algebra.TensorProduct.includeRight : B →ₐ[A] D).toRingHom
    have hc : y.comp (algebraMap A B) = x.comp (algebraMap A C) := by
      change (z.comp (Algebra.TensorProduct.includeRight : B →ₐ[A] D).toRingHom).comp
        (algebraMap A B) = (z.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap A C)
      rw [RingHom.comp_assoc, RingHom.comp_assoc]
      congr 1
      exact (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := A) (A := C) (B := B)).symm
    obtain ⟨j, hj, hu⟩ := h Ω x y hc
    refine ⟨x.comp (Pi.evalRingHom (fun _ => C) j), ?_, ?_⟩
    · apply Algebra.TensorProduct.ringHom_ext
      · exact RingHom.ext fun c => by
          change x (φ (c ⊗ₜ[A] (1 : B)) j) = x c
          rw [hφ, map_one, mul_one]
      · exact RingHom.ext fun b => by
          change x (φ (1 ⊗ₜ[A] b) j) = y b
          rw [hφ, one_mul]
          exact congrArg (fun a : B →+* Ω => a b) hj
    · intro w hw
      obtain ⟨i, hi⟩ := exists_eval_of_ringHom w
      have hwφ (d : D) : w (φ d) = z d :=
        congrArg (fun a : D →+* Ω => a d) hw
      have hx : w.comp (algebraMap C E) = x := by
        apply RingHom.ext
        intro c
        exact (congrArg w (φ.commutes c).symm).trans (hwφ (algebraMap C D c))
      rw [hx] at hi
      have hiy : x.comp (σ i).toRingHom = y := by
        apply RingHom.ext
        intro b
        have he := congrArg (fun a : E →+* Ω => a (φ (1 ⊗ₜ[A] b))) hi
        change w (φ (1 ⊗ₜ[A] b)) = x (φ (1 ⊗ₜ[A] b) i) at he
        rw [hwφ, hφ, one_mul] at he
        exact he.symm
      rw [hi, hu i hiy])
  refine ⟨AlgEquiv.ofBijective φ hb, fun b j => ?_⟩
  change φ (1 ⊗ₜ[A] b) j = σ j b
  rw [hφ, one_mul]

end GlobalTheory.SchemeCohomology

#print axioms GlobalTheory.SchemeCohomology.exists_etaleTensorProduct_split
