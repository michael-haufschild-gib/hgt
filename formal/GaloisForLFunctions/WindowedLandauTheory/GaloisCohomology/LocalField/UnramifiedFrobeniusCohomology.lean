import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUnramifiedFrobenius
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicRationalCharacters
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteRationalTorsion

/-! Evaluation on residue Frobenius identifies unramified integral cohomology with rational torsion. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField GroundTheory.GroupCoh

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (he : ramificationIndex K L = 1)

private theorem mem_zpowers_frobenius (g : Gal(L/K)) :
    g ∈ Subgroup.zpowers (frobenius K L he) := by
  rw [zpowers_frobenius]
  exact Subgroup.mem_top g

noncomputable def unramifiedIntInv : groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2 →+ QZ :=
  { toFun := fun x =>
      QZ.toAddCircle.symm (h2IntAddEquiv Gal(L/K) x (Additive.ofMul (frobenius K L he)))
    map_zero' := by rw [map_zero, AddMonoidHom.zero_apply, map_zero]
    map_add' := fun _ _ => by rw [map_add, AddMonoidHom.add_apply, map_add] }

theorem unramifiedIntInv_apply (x : groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2) :
    unramifiedIntInv K L he x =
      QZ.toAddCircle.symm (h2IntAddEquiv Gal(L/K) x (Additive.ofMul (frobenius K L he))) :=
  rfl

theorem unramifiedIntInv_injective : Function.Injective (unramifiedIntInv K L he) := by
  intro x y h
  apply (h2IntAddEquiv Gal(L/K)).injective
  apply AddMonoidHom.ext
  intro g
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_frobenius K L he g.toMul)
  have hg : g = m • Additive.ofMul (frobenius K L he) := by
    rw [← ofMul_zpow, hm, ofMul_toMul]
  rw [hg, map_zsmul, map_zsmul]
  exact congrArg (m • ·) (QZ.toAddCircle.symm.injective h)

theorem mem_range_unramifiedIntInv_iff (x : QZ) :
    x ∈ (unramifiedIntInv K L he).range ↔ Module.finrank K L • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [unramifiedIntInv_apply, ← map_nsmul, ← map_nsmul, ← ofMul_pow,
      ← orderOf_frobenius K L he, pow_orderOf_eq_one, ofMul_one, map_zero, map_zero]
  · intro hx
    obtain ⟨m, rfl⟩ := QZ.exists_eq_nsmul_mk_one_div Module.finrank_pos hx
    let χ := cyclicChar (frobenius K L he) (mem_zpowers_frobenius K L he)
    refine ⟨(h2IntAddEquiv Gal(L/K)).symm (m • χ), ?_⟩
    rw [unramifiedIntInv_apply, AddEquiv.apply_symm_apply, AddMonoidHom.smul_apply, map_nsmul]
    change m • QZ.toAddCircle.symm (cyclicChar _ _ _) = _
    rw [cyclicChar_apply_gen, card_algEquiv_of_unramified K L he]
    rfl

theorem range_unramifiedIntInv :
    (unramifiedIntInv K L he).range = AddSubgroup.zmultiples (QZ.mk (1 / Module.finrank K L)) := by
  ext x
  rw [mem_range_unramifiedIntInv_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := QZ.exists_eq_nsmul_mk_one_div Module.finrank_pos hx
    exact ⟨m, natCast_zsmul _ _⟩
  · rintro ⟨m, rfl⟩
    rw [smul_comm, QZ.nsmul_mk_one_div, smul_zero]

include he in
theorem natCard_groupCohomology_two_int_of_unramified :
    Nat.card (groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2) = Module.finrank K L := by
  rw [Nat.card_congr (Equiv.ofInjective _ (unramifiedIntInv_injective K L he)),
    show Set.range (unramifiedIntInv K L he) = ((unramifiedIntInv K L he).range : Set QZ) from rfl,
    range_unramifiedIntInv K L he]
  exact (Nat.card_zmultiples _).trans (QZ.addOrderOf_mk_one_div Module.finrank_pos)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.natCard_groupCohomology_two_int_of_unramified
