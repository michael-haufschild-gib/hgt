import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.FiniteAlgebraHenselianFactors
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! An étale faithfully flat cover of a finite algebra over a strictly
henselian base admits a section. Each local factor has separably
closed residue field and admits its own section. -/

noncomputable section

open scoped TensorProduct

namespace GlobalTheory.EtC

private theorem sepClosed_of_isAlgebraic (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsSepClosed K] : IsSepClosed L := by
  refine IsSepClosed.of_exists_root _ fun p hm hirr hsep => ?_
  have hdeg : p.degree ≠ 0 := fun h => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure L) p hdeg
  haveI : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  haveI : IsPurelyInseparable L (AlgebraicClosure L) :=
    IsPurelyInseparable.tower_top K L (AlgebraicClosure L)
  have hs : IsSeparable L r := Polynomial.Separable.of_dvd hsep (minpoly.dvd L r hr)
  obtain ⟨x, rfl⟩ := IsPurelyInseparable.inseparable' r hs
  refine ⟨x, (algebraMap L (AlgebraicClosure L)).injective ?_⟩
  rw [map_zero, ← hr, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

private theorem sepClosed_residue_of_finite (O T : Type) [CommRing O] [CommRing T] [Algebra O T]
    [Module.Finite O T] [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)]
    [HenselianLocalRing T] : IsSepClosed (IsLocalRing.ResidueField T) := by
  haveI : IsLocalHom (algebraMap O T) := ⟨fun a ha => by
    by_contra h
    have h1 : a ∈ IsLocalRing.maximalIdeal O := h
    rw [← comap_eq_maximalIdeal_of_finite (IsLocalRing.maximalIdeal T)] at h1
    exact (Ideal.mem_comap.1 h1) ha⟩
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField T) :=
    (IsLocalRing.ResidueField.map (algebraMap O T)).toAlgebra
  haveI : Algebra.IsAlgebraic (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField T) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨p, hp, h0⟩ := Algebra.IsIntegral.isIntegral (R := O) t
    refine IsIntegral.isAlgebraic ⟨p.map (IsLocalRing.residue O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h2 : (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField T)).comp
        (IsLocalRing.residue O) = (IsLocalRing.residue T).comp (algebraMap O T) := rfl
    rw [h2, ← Polynomial.hom_eval₂, h0, map_zero]
  exact sepClosed_of_isAlgebraic (IsLocalRing.ResidueField O) _

private theorem section_of_etale_faithfullyFlat (T C : Type) [CommRing T] [CommRing C]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)] [Algebra T C]
    [Algebra.Etale T C] [Module.FaithfullyFlat T C] : Nonempty (C →ₐ[T] T) := by
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := C)
    (⟨IsLocalRing.maximalIdeal T, inferInstance⟩ : PrimeSpectrum T)
  have hq' : q.asIdeal.comap (algebraMap T C) = IsLocalRing.maximalIdeal T :=
    congrArg PrimeSpectrum.asIdeal hq
  obtain ⟨s, _⟩ := sections_of_henselian_sepClosed C q.asIdeal hq'
  exact ⟨s⟩

private theorem exists_ringHom (B C T : Type) [CommRing B] [CommRing C] [CommRing T]
    [Algebra B C] [Algebra.Etale B C] [Module.FaithfullyFlat B C] [Algebra B T]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)] :
    ∃ f : C →+* T, ∀ b, f (algebraMap B C b) = algebraMap B T b := by
  obtain ⟨s⟩ := section_of_etale_faithfullyFlat T (T ⊗[B] C)
  refine ⟨s.toRingHom.comp (Algebra.TensorProduct.includeRight : C →ₐ[B] T ⊗[B] C).toRingHom, fun b => ?_⟩
  have h1 : (Algebra.TensorProduct.includeRight : C →ₐ[B] T ⊗[B] C) (algebraMap B C b) =
      algebraMap T (T ⊗[B] C) (algebraMap B T b) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B T (T ⊗[B] C)]
  change s ((Algebra.TensorProduct.includeRight : C →ₐ[B] T ⊗[B] C) (algebraMap B C b)) = _
  rw [h1]
  exact s.commutes _

theorem section_of_finite_over_strictHensel (O B C : Type) [CommRing O] [CommRing B]
    [CommRing C] [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)]
    [Algebra O B] [Module.Finite O B] [Algebra B C] [Algebra.Etale B C]
    [Module.FaithfullyFlat B C] : Nonempty (C →ₐ[B] B) := by
  obtain ⟨ι, _, T, _, _, e, hT⟩ := exists_algEquiv_pi_henselianLocalRing O B
  have key : ∀ i, ∃ f : C →+* T i, ∀ b, f (algebraMap B C b) = e b i := by
    intro i
    haveI := (hT i).2
    letI := (hT i).1
    letI := sepClosed_residue_of_finite O (T i)
    letI : Algebra B (T i) := ((Pi.evalRingHom T i).comp (e : B →+* Π i, T i)).toAlgebra
    exact exists_ringHom B C (T i)
  choose f hf using key
  refine ⟨{ toRingHom := (e.symm : (Π i, T i) →+* B).comp (Pi.ringHom f), commutes' := fun b => ?_ }⟩
  have h : Pi.ringHom f (algebraMap B C b) = e b := funext fun i => hf i b
  change e.symm (Pi.ringHom f (algebraMap B C b)) = b
  rw [h]
  exact e.symm_apply_apply b

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.section_of_finite_over_strictHensel
