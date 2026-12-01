import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.FinitePrimeDualCardinality
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A cyclic quotient with central kernel is abelian. Prime-exponent
characters on the central subgroup are bounded in number by those on
the resulting finite abelian group. -/

noncomputable section

namespace UpperTheory.V.FW

private theorem card_prime_dual_subgroup_le (l : ℕ) [Fact l.Prime]
    {A : Type} [CommGroup A] [Finite A] (B : Subgroup A) :
    Nat.card (B →* Multiplicative (ZMod l)) ≤ Nat.card (A →* Multiplicative (ZMod l)) := by
  rw [card_prime_dual_eq_powerIndex B l, card_prime_dual_eq_powerIndex A l,
    powerIndex_eq_card_torsion (C := B) l, powerIndex_eq_card_torsion (C := A) l]
  refine Nat.card_le_card_of_injective (fun x => ⟨(x.val : A), ?_⟩) ?_
  · have hx : x.val ^ l = 1 := x.2
    change (x.val : A) ^ l = 1
    rw [← Subgroup.coe_pow, hx, Subgroup.coe_one]
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : torK A l => z.val) h

theorem card_characters_of_cyclic_quotient (l : ℕ) [Fact l.Prime]
    {G : Type} [Group G] (U N : Subgroup G) [U.Normal] [N.Normal] [Finite (G ⧸ N)]
    (hcyc : IsCyclic (G ⧸ U)) (hcomm : ∀ g u : G, u ∈ U → g * u * g⁻¹ * u⁻¹ ∈ N) :
    Nat.card {χ : U →* Multiplicative (ZMod l) // N.subgroupOf U ≤ χ.ker} ≤
      Nat.card {χ : G →* Multiplicative (ZMod l) // N ≤ χ.ker} := by
  letI := hcyc
  let q := QuotientGroup.mk' N
  have hU (g : G ⧸ N) (u : G) (hu : u ∈ U) : Commute g (q u) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
    have h : q (g * u * g⁻¹ * u⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm g u hu)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G ⧸ U)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have hdecomp (x : G) : ∃ i : ℤ, ∃ u ∈ U, x = g ^ i * u := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (ha (x : G ⧸ U))
    refine ⟨i, (g ^ i)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [← QuotientGroup.mk_zpow] at hi
    exact QuotientGroup.eq.mp hi
  have hcomm' (a b : G ⧸ N) : a * b = b * a := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
    obtain ⟨i, u, hu, rfl⟩ := hdecomp x
    obtain ⟨j, v, hv, rfl⟩ := hdecomp y
    rw [map_mul, map_mul, map_zpow, map_zpow]
    exact ((Commute.zpow_zpow_self (q g) i j).mul_right (hU _ v hv)).mul_left
      ((hU _ u hu).symm.mul_right (hU _ v hv)) |>.eq
  letI : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hcomm' }
  let f : U →* G ⧸ N := q.comp U.subtype
  have hker : f.rangeRestrict.ker = N.subgroupOf U := by
    ext u
    change f.rangeRestrict u = 1 ↔ u.val ∈ N
    rw [← Subtype.coe_inj]
    exact QuotientGroup.eq_one_iff u.val
  have hq : q.ker = N := by
    ext g
    exact QuotientGroup.eq_one_iff g
  let e₁ := f.rangeRestrict.liftOfRightInverse
    (Function.surjInv f.rangeRestrict_surjective)
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) (G₃ := Multiplicative (ZMod l))
  let e₂ := q.liftOfRightInverse
    (Function.surjInv (QuotientGroup.mk'_surjective N))
    (Function.rightInverse_surjInv (QuotientGroup.mk'_surjective N)) (G₃ := Multiplicative (ZMod l))
  let eU : {χ : U →* Multiplicative (ZMod l) // N.subgroupOf U ≤ χ.ker} ≃
      {χ : U →* Multiplicative (ZMod l) // f.rangeRestrict.ker ≤ χ.ker} :=
    Equiv.subtypeEquivRight (fun χ => by rw [hker])
  let eG : {χ : G →* Multiplicative (ZMod l) // N ≤ χ.ker} ≃
      {χ : G →* Multiplicative (ZMod l) // q.ker ≤ χ.ker} :=
    Equiv.subtypeEquivRight (fun χ => by rw [hq])
  rw [Nat.card_congr (eU.trans e₁), Nat.card_congr (eG.trans e₂)]
  exact card_prime_dual_subgroup_le l f.range

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.card_characters_of_cyclic_quotient
