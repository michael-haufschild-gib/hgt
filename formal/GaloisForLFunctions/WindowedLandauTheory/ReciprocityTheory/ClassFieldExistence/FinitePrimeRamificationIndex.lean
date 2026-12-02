import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePrimeHilbertFields

/-! Unramified finite primes have completion ramification index one. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GaloisForLFunctions

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

local notation "Γ" => Gal(L/K)
local instance : CommGroup Γ :=
  { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }
local instance : Fintype Γ := Fintype.ofFinite _

theorem ramificationIdx_eq_one_of_isUnramifiedPrime
    (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)
    (hv : IsUnramifiedPrime K L Γ v) : w.val.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  letI := v.isMaximal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI : Finite v.asIdeal.ResidueField :=
    Finite.of_surjective _ v.asIdeal.bijective_algebraMap_quotient_residueField.surjective
  have he : Nat.card (w.val.asIdeal.inertia Γ) = Ideal.ramificationIdxIn v.asIdeal (𝓞 L) :=
    Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.val.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val.asIdeal Γ,
    hv w.val.asIdeal w.val.isMaximal inferInstance, Subgroup.card_bot] at he
  exact he.symm

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.ramificationIdx_eq_one_of_isUnramifiedPrime
