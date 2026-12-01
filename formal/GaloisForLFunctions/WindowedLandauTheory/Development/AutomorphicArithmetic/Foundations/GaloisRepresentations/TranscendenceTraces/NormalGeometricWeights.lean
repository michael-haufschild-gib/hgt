import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GenericMultiplicityWeightGluing

/-! Finite morphisms to a scheme covered by normal affine charts
admit a unique generic multiplicity weight. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

private theorem exists_finite_affine_pullback {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p]
    (A : Type) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ S) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (v : Spec (CommRingCat.of B) ⟶ Z),
      Module.Finite A B ∧ IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A B))) p u := by
  haveI : IsAffine (pullback p u) := isAffine_of_isAffineHom (pullback.snd p u)
  let V := pullback p u
  let e : Spec Γ(V, ⊤) ≅ V := V.isoSpec.symm
  let φ : CommRingCat.of A ⟶ Γ(V, ⊤) := Spec.preimage (e.hom ≫ pullback.snd p u)
  have hφ : Spec.map φ = e.hom ≫ pullback.snd p u := Spec.map_preimage _
  letI alg : Algebra A Γ(V, ⊤) := φ.hom.toAlgebra
  have hφ' : Spec.map (CommRingCat.ofHom (algebraMap A Γ(V, ⊤))) = e.hom ≫ pullback.snd p u := hφ
  refine ⟨Γ(V, ⊤), inferInstance, alg, e.hom ≫ pullback.fst p u, ?_, ?_⟩
  · have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A Γ(V, ⊤)))) := by
      rw [hφ']; infer_instance
    have h2 := (IsFinite.SpecMap_iff _).mp hfin
    exact RingHom.finite_algebraMap.1 h2
  · rw [hφ']
    exact IsPullback.of_iso (IsPullback.of_hasPullback p u) e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)


theorem exists_genericMultiplicityWeight_of_normal_affine_cover {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p]
    (hS : ∀ s : S, ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧
      IsDomain Γ(S, U) ∧ IsIntegrallyClosed Γ(S, U)) :
    ∃! w, IsGenericMultiplicityWeight p w := by
  obtain ⟨w, hw⟩ := exists_genericMultiplicityWeight_of_open_cover p (fun s => by
    obtain ⟨U, hU, hs, hd, hi⟩ := hS s
    letI := hd
    letI := hi
    obtain ⟨B, _, _, v, hfin, hpb⟩ := exists_finite_affine_pullback p Γ(S, U) hU.fromSpec
    letI := hfin
    obtain ⟨wU, hwU⟩ := exists_genericMultiplicityWeight_of_affine_normal Γ(S, U) B
    refine ⟨⟨_, _, hU.fromSpec, v, _, hpb⟩, wU, inferInstance, ?_, hwU⟩
    rwa [hU.range_fromSpec])
  refine ⟨w, hw, fun w' hw' => hw'.1.eq_of_agree_dense hw.1 (dense_componentGeneric S) ?_⟩
  intro Ω _ _ z hz
  exact (hw'.2 Ω z hz).trans (hw.2 Ω z hz).symm

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.exists_genericMultiplicityWeight_of_normal_affine_cover
