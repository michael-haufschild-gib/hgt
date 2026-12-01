import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.PointedEtaleResidueField
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.FiniteAlgebraEtaleSection
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions

/-! A section over the strict henselization descends through finite
presentation to an étale neighborhood of the base prime. -/

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace GlobalTheory.EtC

private def tensorUnderIso (A B E : Type) [CommRing A] [CommRing B] [CommRing E]
    [Algebra A B] [Algebra A E] :
    (Under.pushout (CommRingCat.ofHom (algebraMap A B))).obj
        (Under.mk (CommRingCat.ofHom (algebraMap A E))) ≅
      Under.mk (CommRingCat.ofHom (algebraMap B (B ⊗[A] E))) :=
  Under.isoMk (CommRingCat.isPushout_tensorProduct A B E).flip.isoPushout.symm
    (CommRingCat.isPushout_tensorProduct A B E).flip.inr_isoPushout_inv

private def algHomOfUnder {B C T : Type} [CommRing B] [CommRing C] [CommRing T]
    [Algebra B C] [Algebra B T]
    (g : Under.mk (CommRingCat.ofHom (algebraMap B C)) ⟶
      Under.mk (CommRingCat.ofHom (algebraMap B T))) : C →ₐ[B] T :=
  { g.right.hom with
    commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Under.w g)) b }

private def underOfAlgHom {B C T : Type} [CommRing B] [CommRing C] [CommRing T]
    [Algebra B C] [Algebra B T] (g : C →ₐ[B] T) :
    Under.mk (CommRingCat.ofHom (algebraMap B C)) ⟶
      Under.mk (CommRingCat.ofHom (algebraMap B T)) :=
  Under.homMk (CommRingCat.ofHom g.toRingHom) (by ext b; exact g.commutes b)

theorem exists_etaleNeighborhood_section_of_finite (A B C : Type)
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
    [Algebra B C] [Algebra.Etale B C] [Module.FaithfullyFlat B C] (p : PrimeSpectrum A) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap A E)) ∧
      Nonempty (C →ₐ[B] B ⊗[A] E) := by
  obtain ⟨J, cJ, hJ, D, c, ⟨hc⟩, hD, hO, hsep, hmax⟩ :=
    PointedEtaleAlgebra.exists_strictHenselEtaleDiagramAtPrime p.asIdeal
  letI := cJ
  letI := hJ
  let O := c.pt.right
  letI : Algebra A O := c.pt.hom.hom.toAlgebra
  letI : HenselianLocalRing O := hO
  letI : IsSepClosed (IsLocalRing.ResidueField O) := hsep
  letI : Algebra B (O ⊗[A] B) :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] O ⊗[A] B).toRingHom.toAlgebra
  obtain ⟨s⟩ := section_of_finite_over_strictHensel O (O ⊗[A] B) ((O ⊗[A] B) ⊗[B] C)
  let t : C →ₐ[B] O ⊗[A] B :=
    (s.restrictScalars B).comp Algebra.TensorProduct.includeRight
  let e : O ⊗[A] B →ₐ[B] B ⊗[A] O :=
    { (Algebra.TensorProduct.comm A O B).toAlgHom.toRingHom with
      commutes' := fun b => by
        change Algebra.TensorProduct.comm A O B (1 ⊗ₜ[A] b) = b ⊗ₜ[A] (1 : O)
        simp }
  let F := Under.pushout (CommRingCat.ofHom (algebraMap A B))
  have hFc := isColimitOfPreserves F hc
  have hfC : (algebraMap B C).FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
  letI : IsFinitelyPresentable.{0} (Under.mk (CommRingCat.ofHom (algebraMap B C))) :=
    CommRingCat.isFinitelyPresentable_hom _ hfC
  obtain ⟨j, q, -⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hFc
    (underOfAlgHom (e.comp t) ≫ (tensorUnderIso A B O).inv)
  let E := (D.obj j).right
  letI : Algebra A E := (D.obj j).hom.hom.toAlgebra
  have hE : Algebra.Etale A E := RingHom.etale_algebraMap.mp (hD j)
  let h : E →+* O := (c.ι.app j).right.hom
  let m := (IsLocalRing.maximalIdeal O).comap h
  letI : m.IsPrime := Ideal.comap_isPrime _ _
  refine ⟨E, inferInstance, inferInstance, hE, ⟨⟨m, inferInstance⟩, ?_⟩, ?_⟩
  · apply PrimeSpectrum.ext
    change m.comap (algebraMap A E) = p.asIdeal
    rw [Ideal.comap_comap]
    have hcomp : h.comp (algebraMap A E) = c.pt.hom.hom :=
      congrArg CommRingCat.Hom.hom (Under.w (c.ι.app j))
    rw [hcomp]
    exact hmax
  · exact ⟨algHomOfUnder (q ≫ (tensorUnderIso A B E).hom)⟩

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exists_etaleNeighborhood_section_of_finite
