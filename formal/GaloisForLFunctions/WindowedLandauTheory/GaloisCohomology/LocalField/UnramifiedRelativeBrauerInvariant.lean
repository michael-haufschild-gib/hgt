import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CyclicLocalUnitCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedValuationSection
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedFrobeniusCohomology

/-! Valuation followed by evaluation on Frobenius gives the finite unramified Brauer invariant. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField GroundTheory.GroupCoh

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (he : ramificationIndex K L = 1)

include he in
theorem h2Valuation_injective : Function.Injective (h2Valuation K L).hom := by
  letI := isGalois_of_unramified K L he
  letI := isCyclic_of_unramified K L he
  have hu := natCard_groupCohomology_two_galUnitsZ_of_isCyclic K L
  have hi := natCard_groupCohomology_two_int_of_unramified K L he
  letI := (Nat.finite_of_card_ne_zero (hu.trans_ne Module.finrank_pos.ne') :
    Finite (groupCohomology (galUnitsZ K L) 2))
  letI := (Nat.finite_of_card_ne_zero (hi.trans_ne Module.finrank_pos.ne') :
    Finite (groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2))
  letI := Fintype.ofFinite (groupCohomology (galUnitsZ K L) 2)
  letI := Fintype.ofFinite (groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2)
  exact ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨h2Valuation_surjective K L he, by simpa only [Nat.card_eq_fintype_card] using hu.trans hi.symm⟩).1

noncomputable def unramifiedInv : groupCohomology (galUnitsZ K L) 2 →+ QZ :=
  (unramifiedIntInv K L he).comp (h2Valuation K L).hom.toAddMonoidHom

theorem unramifiedInv_apply (x : groupCohomology (galUnitsZ K L) 2) :
    unramifiedInv K L he x = QZ.toAddCircle.symm
      (h2IntAddEquiv Gal(L/K) ((h2Valuation K L).hom x) (Additive.ofMul (frobenius K L he))) :=
  rfl

theorem unramifiedInv_injective : Function.Injective (unramifiedInv K L he) :=
  (unramifiedIntInv_injective K L he).comp (h2Valuation_injective K L he)

theorem mem_range_unramifiedInv_iff (x : QZ) :
    x ∈ (unramifiedInv K L he).range ↔ Module.finrank K L • x = 0 := by
  rw [← mem_range_unramifiedIntInv_iff K L he]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(h2Valuation K L).hom y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := h2Valuation_surjective K L he y
    exact ⟨z, congrArg (unramifiedIntInv K L he) hz⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unramifiedInv_injective
#print axioms GroundTheory.ProfCoh.mem_range_unramifiedInv_iff
