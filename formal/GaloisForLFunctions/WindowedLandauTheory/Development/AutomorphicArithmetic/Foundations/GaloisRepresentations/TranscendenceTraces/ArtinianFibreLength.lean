import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.QuasiFinite.Basic

/-! A finite algebra over an algebraically closed field has dimension
equal to the sum of the lengths of its Artinian local factors. -/

noncomputable section

private theorem length_eq_finrank_of_isLocalRing (Ω R : Type) [Field Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra Ω R] [Module.Finite Ω R] [IsLocalRing R] :
    Module.length R R = Module.finrank Ω R := by
  have h := IsLocalRing.length_restrictScalars Ω R R
  have hres : Module.length (IsLocalRing.ResidueField Ω) (IsLocalRing.ResidueField R) = 1 := by
    rw [← Module.length_eq_of_surjective (S := Ω) (M := IsLocalRing.ResidueField R)
      IsLocalRing.residue_surjective]
    letI : Module.Finite Ω (IsLocalRing.ResidueField R) :=
      Module.Finite.of_surjective (IsScalarTower.toAlgHom Ω R (IsLocalRing.ResidueField R)).toLinearMap
        IsLocalRing.residue_surjective
    rw [Module.length_eq_finrank,
      Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral]
    rfl
  rw [hres, mul_one, Module.length_eq_finrank] at h
  exact h.symm

namespace GlobalTheory.FinEt

theorem finrank_eq_sum_local_lengths (Ω B : Type) [Field Ω] [IsAlgClosed Ω]
    [CommRing B] [Algebra Ω B] [Module.Finite Ω B] :
    Module.finrank Ω B = ∑ᶠ P : PrimeSpectrum B,
      (Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)).toNat := by
  classical
  letI : IsArtinianRing B := IsArtinianRing.of_finite Ω B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let e : B ≃ₗ[Ω] PrimeSpectrum.PiLocalization B :=
    LinearEquiv.ofBijective
      ((PrimeSpectrum.toPiLocalization B).restrictScalars Ω).toLinearMap
      (PrimeSpectrum.discreteTopology_iff_toPiLocalization_bijective.mp inferInstance)
  letI : Module.Finite Ω (PrimeSpectrum.PiLocalization B) := Module.Finite.equiv e
  haveI (P : PrimeSpectrum B) : Module.Finite Ω (Localization.AtPrime P.asIdeal) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := Ω) (φ := fun P : PrimeSpectrum B => Localization.AtPrime P.asIdeal) P)
      (fun x => ⟨Pi.single P x, by simp⟩)
  rw [finsum_eq_sum_of_fintype, e.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [length_eq_finrank_of_isLocalRing Ω (Localization.AtPrime P.asIdeal)]
  rfl

end GlobalTheory.FinEt

#print axioms GlobalTheory.FinEt.finrank_eq_sum_local_lengths
