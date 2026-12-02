import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclicNormIndex
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalRamificationValuation
import Mathlib.Data.ZMod.Basic

/-! For a cyclic extension of ramification index one, the valuation
modulo the degree identifies the norm quotient. The two cyclic Tate
groups of the integral units are consequently trivial. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel GroundTheory.Global

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsGalois K L] [IsCyclic Gal(L/K)]

private theorem ord_normUnits_of_unramified (he : ramificationIndex K L = 1) (x : Lˣ) :
    ord (normUnits K L x : K) = (Module.finrank K L : ℤ) * ord (x : L) := by
  have h : ord (algebraMap K L (Algebra.norm K (x : L))) =
      (Module.finrank K L : ℤ) * ord (x : L) := by
    rw [← coe_tateNorm_units]
    change unitsOrd L (Additive.ofMul (tateNorm Gal(L/K) Lˣ x)) = _
    have hnorm : Additive.ofMul (tateNorm Gal(L/K) Lˣ x) =
        cycNorm (Representation.ofMulDistribMulAction Gal(L/K) Lˣ) (Additive.ofMul x) :=
      (congrArg Additive.ofMul (toMul_cycNorm (G := Gal(L/K)) (Additive.ofMul x))).symm
    rw [hnorm, GroundTheory.Global.cycNorm_apply, map_sum]
    have hσ (σ : Gal(L/K)) :
        unitsOrd L (Representation.ofMulDistribMulAction Gal(L/K) Lˣ σ (Additive.ofMul x)) =
          ord (x : L) := by
      change unitsOrd L (Additive.ofMul (σ • x)) = ord (x : L)
      rw [unitsOrd_smul, unitsOrd_ofMul]
    simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  rw [ord_algebraMap, he, Nat.cast_one, one_mul] at h
  exact h

theorem exists_integerUnit_norm_of_ord_eq_zero (he : ramificationIndex K L = 1)
    (a : Kˣ) (ha : ord (a : K) = 0) :
    ∃ u : 𝒪[L]ˣ, normUnits K L (unitsIncl L u) = a := by
  let n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  letI : NeZero n := ⟨hn.ne'⟩
  let f : Kˣ →* Multiplicative (ZMod n) :=
    { toFun := fun b => Multiplicative.ofAdd (unitsOrd K (Additive.ofMul b) : ZMod n)
      map_one' := by
        change Multiplicative.ofAdd ((unitsOrd K 0 : ℤ) : ZMod n) = 1
        rw [map_zero, Int.cast_zero] <;> rfl
      map_mul' := fun b c => by
        change Multiplicative.ofAdd (unitsOrd K (Additive.ofMul b + Additive.ofMul c) : ZMod n) =
          Multiplicative.ofAdd ((unitsOrd K (Additive.ofMul b) : ZMod n) +
            (unitsOrd K (Additive.ofMul c) : ZMod n))
        rw [map_add, Int.cast_add] }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.toAdd
    obtain ⟨b, hb⟩ := unitsOrd_surjective (L := K) k
    refine ⟨b.toMul, ?_⟩
    change Multiplicative.ofAdd (unitsOrd K b : ZMod n) = _
    rw [hb, hk] <;> rfl
  let N := (normUnits K L).range
  have hN : N ≤ f.ker := by
    rintro _ ⟨b, rfl⟩
    change Multiplicative.ofAdd (ord (normUnits K L b : K) : ZMod n) = 1
    rw [ord_normUnits_of_unramified he, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul] <;> rfl
  let q := QuotientGroup.lift N f hN
  have hq : Function.Surjective q := fun y => by
    obtain ⟨b, hb⟩ := hf y
    exact ⟨QuotientGroup.mk b, hb⟩
  have hc : Nat.card (Kˣ ⧸ N) = n := natCard_units_quotient_range_normUnits
  letI : Finite (Kˣ ⧸ N) := Nat.finite_of_card_ne_zero (fun hz => hn.ne' (hc.symm.trans hz))
  have hqinj := (hq.bijective_of_nat_card_le (by
    rw [hc]
    exact (Nat.card_zmod n).symm.le)).1
  have hqa : q (QuotientGroup.mk a) = q 1 := by
    rw [map_one]
    change Multiplicative.ofAdd (ord (a : K) : ZMod n) = 1
    rw [ha, Int.cast_zero] <;> rfl
  obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff (N := N) a).mp (hqinj hqa)
  have hval : (n : ℤ) * ord (b : L) = 0 := by
    rw [← ord_normUnits_of_unramified he, hb]
    exact ha
  have hb0 := (mul_eq_zero.mp hval).resolve_left (by exact_mod_cast hn.ne')
  obtain ⟨u, rfl⟩ := (ord_eq_zero_iff_mem_range_unitsIncl b).mp hb0
  exact ⟨u, hb⟩

theorem subsingleton_tateZero_integerUnits_of_ramificationIndex_eq_one
    (he : ramificationIndex K L = 1) : Subsingleton (TateZero Gal(L/K) 𝒪[L]ˣ) := by
  rw [subsingleton_tateZero_iff]
  intro x hx
  have hx' (σ : Gal(L/K)) : σ (unitsIncl L x : L) = (unitsIncl L x : L) := by
    change ((σ • unitsIncl L x : Lˣ) : L) = (unitsIncl L x : L)
    rw [← unitsIncl_smul, hx σ]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (unitsIncl L x : L)).mpr hx'
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (unitsIncl L x).ne_zero ((map_zero (algebraMap K L)).symm.trans ha).symm
  have hx0 : ord (unitsIncl L x : L) = 0 :=
    (ord_eq_zero_iff_mem_range_unitsIncl _).mpr ⟨x, rfl⟩
  have ha' : ord a = 0 := by
    rw [← ha, ord_algebraMap, he, Nat.cast_one, one_mul] at hx0
    exact hx0
  obtain ⟨u, hu⟩ := exists_integerUnit_norm_of_ord_eq_zero he (Units.mk0 a ha0) ha'
  refine ⟨u, unitsIncl_injective (K := L) (Units.ext ?_)⟩
  have hmap : unitsIncl L (tateNorm Gal(L/K) 𝒪[L]ˣ u) =
      tateNorm Gal(L/K) Lˣ (unitsIncl L u) := by
    simp only [tateNorm_apply, map_prod, unitsIncl_smul]
  rw [hmap, coe_tateNorm_units, ← coe_normUnits, hu, Units.val_mk0]
  exact ha

theorem subsingleton_tateNegOne_integerUnits_of_ramificationIndex_eq_one
    (he : ramificationIndex K L = 1) : Subsingleton (TateNegOne Gal(L/K) 𝒪[L]ˣ) := by
  letI := subsingleton_tateZero_integerUnits_of_ramificationIndex_eq_one he
  obtain ⟨_, _, h⟩ := natCard_tateZero_integerUnits_eq (K := K) (L := L)
  rw [Nat.card_unique] at h
  exact (Nat.card_eq_one_iff_unique.mp h.symm).1

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.subsingleton_tateZero_integerUnits_of_ramificationIndex_eq_one
#print axioms GroundTheory.LocalField.subsingleton_tateNegOne_integerUnits_of_ramificationIndex_eq_one
