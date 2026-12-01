import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IntegerCohomologyCharacters

/-! A finite cyclic group has a character taking its generator to the inverse group order modulo integers. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits Rep groupCohomology

section Cyclic

variable {G : Type} [Group G] [Fintype G] (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)

omit [Fintype G] in
include hσ in

theorem forall_mem_zmultiples_ofMul :
    ∀ x : Additive G, x ∈ AddSubgroup.zmultiples (Additive.ofMul σ) := by
  intro x
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hσ x.toMul)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [← ofMul_zpow, hk, ofMul_toMul]⟩

include hσ in

theorem orderOf_ofAdd_div_card_dvd :
    orderOf (Multiplicative.ofAdd (((1 : ℚ) / Nat.card G : ℚ) : AddCircle (1 : ℚ))) ∣
      orderOf σ := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div Nat.card_pos,
    orderOf_eq_card_of_forall_mem_zpowers hσ]

noncomputable def cyclicChar : Additive G →+ AddCircle (1 : ℚ) :=
  MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hσ (orderOf_ofAdd_div_card_dvd σ hσ))

theorem cyclicChar_apply_gen :
    cyclicChar σ hσ (Additive.ofMul σ) = (((1 : ℚ) / Nat.card G : ℚ) : AddCircle (1 : ℚ)) := by
  change Multiplicative.toAdd
    (monoidHomOfForallMemZpowers hσ (orderOf_ofAdd_div_card_dvd σ hσ) σ) = _
  rw [monoidHomOfForallMemZpowers_apply_gen]
  rfl

end Cyclic

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.cyclicChar_apply_gen
