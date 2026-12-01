import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateGeometricSections
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSectionsCover
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! Sections on a disjoint union are products of sections.
A section that lifts étale locally lifts on a single surjective étale map. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

theorem sec_sigma_bijective {R : Type} [CommRing R] (F : Shv R)
    {ι : Type} (V : ι → Scheme.{0}) :
    Function.Bijective (fun (a : Sec F (∐ V)) (i : ι) => Sec.res (Sigma.ι V i) a) := by
  have hcov : ∀ x : (∐ V : Scheme.{0}), ∃ i y, Sigma.ι V i y = x :=
    (sigmaOpenCover V).exists_eq
  have he (i : ι) : Etale (Sigma.ι V i) := by
    letI : IsOpenImmersion (Sigma.ι V i) := (sigmaOpenCover V).map_prop i
    infer_instance
  have h := sec_sep_glue_of_points R F (∐ V) ι V (Sigma.ι V) he hcov
  refine ⟨fun a b hab => sub_eq_zero.mp (h.1 (a - b) fun i => ?_), fun x => ?_⟩
  · rw [Sec.res_sub, sub_eq_zero]
    exact congrFun hab i
  · obtain ⟨a, ha⟩ := h.2 x fun i j => by
      by_cases hij : i = j
      · subst j
        have he := (cancel_mono (Sigma.ι V i)).mp (pullback.condition (f := Sigma.ι V i) (g := Sigma.ι V i))
        rw [he]
      · letI := isEmpty_pullback_sigmaι_of_ne V hij
        exact Sec.eq_of_isEmpty _ _
    exact ⟨a, funext ha⟩

theorem exists_etale_surjective_lift {R : Type} [CommRing R] {F G : Shv R}
    (f : F ⟶ G) {V : Scheme.{0}} (b : Sec G V)
    (h : Loc V fun U g => ∃ a : Sec F U, Sec.map f a = Sec.res g b) :
    ∃ (W : Scheme.{0}) (π : W ⟶ V) (a : Sec F W),
      Etale π ∧ Surjective π ∧ Sec.map f a = Sec.res π b := by
  have hd (U U' : Scheme.{0}) (g : U ⟶ V) (k : U' ⟶ U)
      (h : ∃ a : Sec F U, Sec.map f a = Sec.res g b) :
      ∃ a : Sec F U', Sec.map f a = Sec.res (k ≫ g) b := by
    obtain ⟨a, ha⟩ := h
    exact ⟨Sec.res k a, by rw [Sec.map_res, ha, Sec.res_comp]⟩
  choose W k _ he hv a ha using (loc_iff_etale_affine_points V _ hd).mp h
  obtain ⟨a₀, ha₀⟩ := (sec_sigma_bijective F W).2 a
  refine ⟨∐ W, Sigma.desc k, a₀, ?_, ?_, ?_⟩
  · letI : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) he
  · refine ⟨fun v => ?_⟩
    obtain ⟨y, hy⟩ := hv v
    exact ⟨Sigma.ι W v y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, hy]⟩
  · apply (sec_sigma_bijective G W).1
    funext j
    have hj : Sec.res (Sigma.ι W j) a₀ = a j := congrFun ha₀ j
    change Sec.res (Sigma.ι W j) (Sec.map f a₀) = Sec.res (Sigma.ι W j) (Sec.res (Sigma.desc k) b)
    rw [← Sec.map_res, hj, ha, ← Sec.res_comp, Sigma.ι_desc]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exists_etale_surjective_lift
