import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalizedLocalValuation

/-! The principal unit filtration has finite quotients and residue-field graded pieces. -/

namespace GroundTheory.LocalField

open ValuativeRel IsLocalRing
open scoped WithZero

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Filtration

def unitFiltration (n : ℕ) : Subgroup 𝒪[K]ˣ where
  carrier := {u | (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ n}
  one_mem' := by simp
  mul_mem' {u w} hu hw := by
    have h : ((u * w : 𝒪[K]ˣ) : 𝒪[K]) - 1 =
        (u : 𝒪[K]) * ((w : 𝒪[K]) - 1) + ((u : 𝒪[K]) - 1) := by
      push_cast; ring
    simp only [Set.mem_setOf_eq] at hu hw ⊢
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) hu
  inv_mem' {u} hu := by
    have h : ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1 = -((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * ((u : 𝒪[K]) - 1) := by
      linear_combination (u.inv_mul)
    simp only [Set.mem_setOf_eq] at hu ⊢
    rw [h]
    exact Ideal.mul_mem_left _ _ hu

variable {K} in
theorem mem_unitFiltration {n : ℕ} {u : 𝒪[K]ˣ} :
    u ∈ unitFiltration K n ↔ (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ n := Iff.rfl

@[simp]
theorem unitFiltration_zero : unitFiltration K 0 = ⊤ := by
  ext u; simp [mem_unitFiltration]

theorem unitFiltration_antitone : Antitone (unitFiltration K) :=
  fun _ _ hmn _ hu ↦ Ideal.pow_le_pow_right hmn hu

theorem unitFiltration_succ_le (n : ℕ) : unitFiltration K (n + 1) ≤ unitFiltration K n :=
  unitFiltration_antitone K n.le_succ

end Filtration

section Residue

noncomputable def unitsToResidue : 𝒪[K]ˣ →* 𝓀[K]ˣ :=
  Units.map (residue 𝒪[K]).toMonoidHom

theorem unitsToResidue_surjective : Function.Surjective (unitsToResidue K) :=
  surjective_units_map_of_local_ringHom _ residue_surjective inferInstance

@[simp]
theorem coe_unitsToResidue (u : 𝒪[K]ˣ) :
    ((unitsToResidue K u : 𝓀[K]ˣ) : 𝓀[K]) = residue 𝒪[K] u := rfl

theorem ker_unitsToResidue : (unitsToResidue K).ker = unitFiltration K 1 := by
  ext u
  rw [MonoidHom.mem_ker, mem_unitFiltration, pow_one, ← residue_eq_zero_iff, map_sub, map_one,
    sub_eq_zero, Units.ext_iff]
  rfl

noncomputable def unitsModPrincipalEquiv : 𝒪[K]ˣ ⧸ unitFiltration K 1 ≃* 𝓀[K]ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_unitsToResidue K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (unitsToResidue_surjective K))

@[simp]
theorem unitsModPrincipalEquiv_mk (u : 𝒪[K]ˣ) :
    unitsModPrincipalEquiv K (QuotientGroup.mk u) = unitsToResidue K u := rfl

end Residue

section Graded

variable {K} {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
include hϖ

theorem exists_sub_one_eq_mul {n : ℕ} (u : unitFiltration K n) :
    ∃ a : 𝒪[K], ((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 = ϖ ^ n * a :=
  (mem_maximalIdeal_pow_iff hϖ).mp u.2

noncomputable def filtrationCoeff {n : ℕ} (u : unitFiltration K n) : 𝒪[K] :=
  (exists_sub_one_eq_mul hϖ u).choose

theorem sub_one_eq_filtrationCoeff {n : ℕ} (u : unitFiltration K n) :
    ((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 = ϖ ^ n * filtrationCoeff hϖ u :=
  (exists_sub_one_eq_mul hϖ u).choose_spec

theorem filtrationCoeff_eq {n : ℕ} {u : unitFiltration K n} {a : 𝒪[K]}
    (h : ((u : 𝒪[K]ˣ) : 𝒪[K]) - 1 = ϖ ^ n * a) : filtrationCoeff hϖ u = a :=
  mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) ((sub_one_eq_filtrationCoeff hϖ u).symm.trans h)

theorem isUnit_one_add_mul {n : ℕ} (hn : 1 ≤ n) (a : 𝒪[K]) : IsUnit (1 + ϖ ^ n * a) := by
  have hm : ϖ ^ n * a ∈ 𝓂[K] :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (uniformizer_mem_maximalIdeal hϖ) n (by omega))
  simpa using isUnit_one_sub_self_of_mem_nonunits (-(ϖ ^ n * a))
    ((IsLocalRing.mem_maximalIdeal _).mp (neg_mem hm))

noncomputable def filtrationGradedHom {n : ℕ} (hn : 1 ≤ n) :
    unitFiltration K n →* Multiplicative 𝓀[K] where
  toFun u := Multiplicative.ofAdd (residue 𝒪[K] (filtrationCoeff hϖ u))
  map_one' := by
    rw [filtrationCoeff_eq hϖ (a := 0) (by simp)]
    simp
  map_mul' u w := by
    have hu := sub_one_eq_filtrationCoeff hϖ u
    have hw := sub_one_eq_filtrationCoeff hϖ w
    have h := filtrationCoeff_eq hϖ (u := u * w)
      (a := filtrationCoeff hϖ u + filtrationCoeff hϖ w +
        ϖ ^ n * (filtrationCoeff hϖ u * filtrationCoeff hϖ w)) (by
      simp only [Subgroup.coe_mul, Units.val_mul]
      linear_combination ((w : 𝒪[K]ˣ) : 𝒪[K]) * hu + (1 + ϖ ^ n * filtrationCoeff hϖ u) * hw)
    rw [h, ← ofAdd_add]
    congr 1
    simp [residue_uniformizer hϖ, zero_pow (by omega : n ≠ 0)]

theorem filtrationGradedHom_apply {n : ℕ} (hn : 1 ≤ n) (u : unitFiltration K n) :
    filtrationGradedHom hϖ hn u = Multiplicative.ofAdd (residue 𝒪[K] (filtrationCoeff hϖ u)) :=
  rfl

theorem ker_filtrationGradedHom {n : ℕ} (hn : 1 ≤ n) :
    (filtrationGradedHom hϖ hn).ker =
      (unitFiltration K (n + 1)).subgroupOf (unitFiltration K n) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_unitFiltration, mem_maximalIdeal_pow_iff hϖ,
    sub_one_eq_filtrationCoeff hϖ u, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero n hϖ.ne_zero), ← mem_maximalIdeal_iff_dvd hϖ,
    ← residue_eq_zero_iff, filtrationGradedHom_apply]
  exact ofAdd_eq_one

theorem filtrationGradedHom_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (filtrationGradedHom hϖ hn) := by
  intro r
  obtain ⟨a, ha⟩ := residue_surjective (Multiplicative.toAdd r)
  have hu := isUnit_one_add_mul hϖ hn a
  refine ⟨⟨hu.unit, ?_⟩, ?_⟩
  · rw [mem_unitFiltration, IsUnit.unit_spec, add_sub_cancel_left, mem_maximalIdeal_pow_iff hϖ]
    exact dvd_mul_right _ _
  · rw [filtrationGradedHom_apply, filtrationCoeff_eq hϖ (a := a) (by simp), ha]
    rfl

noncomputable def unitFiltrationGradedEquiv {n : ℕ} (hn : 1 ≤ n) :
    unitFiltration K n ⧸ (unitFiltration K (n + 1)).subgroupOf (unitFiltration K n) ≃*
      Multiplicative 𝓀[K] :=
  (QuotientGroup.quotientMulEquivOfEq (ker_filtrationGradedHom hϖ hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (filtrationGradedHom_surjective hϖ hn))

omit hϖ in
theorem relIndex_unitFiltration_succ {n : ℕ} (hn : 1 ≤ n) (hϖ : Irreducible ϖ) :
    (unitFiltration K (n + 1)).relIndex (unitFiltration K n) = Nat.card 𝓀[K] :=
  (Nat.card_congr (unitFiltrationGradedEquiv hϖ hn).toEquiv).trans rfl

end Graded

section Index

theorem index_unitFiltration_one : (unitFiltration K 1).index = Nat.card 𝓀[K] - 1 :=
  (Nat.card_congr (unitsModPrincipalEquiv K).toEquiv).trans (Nat.card_units 𝓀[K])

theorem index_unitFiltration {n : ℕ} (hn : 1 ≤ n) :
    (unitFiltration K n).index = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ (n - 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  induction n, hn using Nat.le_induction with
  | base => simp [index_unitFiltration_one]
  | succ n hn ih =>
    rw [← Subgroup.relIndex_mul_index (unitFiltration_succ_le K n),
      relIndex_unitFiltration_succ hn hϖ, ih, Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem index_unitFiltration_ne_zero (n : ℕ) : (unitFiltration K n).index ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [index_unitFiltration K hn]
    have : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

instance (n : ℕ) : (unitFiltration K n).FiniteIndex := ⟨index_unitFiltration_ne_zero K n⟩

instance (n : ℕ) : Finite (𝒪[K]ˣ ⧸ unitFiltration K n) :=
  Subgroup.finite_quotient_of_finiteIndex

end Index

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.index_unitFiltration
