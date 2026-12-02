import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterCarry
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterCupSurjectivity
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryNormQuotient

/-! Every cyclic Galois class in degree two has a carry representative
with a base-field unit as its parameter. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GaloisForLFunctions.HTGeometry.ABHN

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

theorem cyclicGaloisCarryH2Class_surjective (z : cyclicGaloisH2 K L) :
    ∃ a : Additive Kˣ, cyclicGaloisCarryH2Class K L a = z := by
  classical
  letI := Fintype.ofFinite Gal(L/K)
  have hcard : Fintype.card Gal(L/K) = Module.finrank K L :=
    Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank K L)
  by_cases h : 1 < Module.finrank K L
  · letI : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
    letI : Fact (1 < Module.finrank K L) := ⟨h⟩
    let g := cyclicGaloisGenerator K L
    have hgen (x : Gal(L/K)) : ∃ j : ℕ, g ^ j = x := by
      have hx := cyclicGaloisGenerator_spec K L x
      rw [← mem_powers_iff_mem_zpowers] at hx
      exact hx
    have hrepr : reprIco (cyclicGaloisRationalCharacter K L (Additive.ofMul g)) =
        1 / (Module.finrank K L : ℚ) := by
      change reprIco (QZ.toAddCircle (QZ.zmodToQZ (Module.finrank K L)
        (cyclicGaloisExponent K L g))) = _
      rw [cyclicGaloisExponent_generator, QZ.zmodToQZ_apply, ZMod.val_one, Nat.cast_one]
      apply reprIco_coe
      have hq : 1 < (Module.finrank K L : ℚ) := by exact_mod_cast h
      exact ⟨by positivity, (div_lt_one (zero_lt_one.trans hq)).2 hq⟩
    have hsum : ∑ x, charCocycle (cyclicGaloisRationalCharacter K L) (x, g) = 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [sum_charCocycle_cast, hrepr, hcard, mul_one_div_cancel (by positivity), Int.cast_one]
    obtain ⟨a, ha⟩ := finiteCharacterCup_surjective_of_generator_sum
      (A := Rep.ofAlgebraAutOnUnits K L) (cyclicGaloisRationalCharacter K L) g hgen hsum z
    let b : cyclicGaloisH2FixedUnits K L := ⟨a, sub_eq_zero.2 (a.2 g)⟩
    obtain ⟨u, hu⟩ := cyclicGaloisH2FixedUnitsBaseAddHom_surjective K L b
    refine ⟨u, ?_⟩
    rw [← ha, ← finiteCharacterCup_cyclicGaloisRationalCharacter K L]
    congr 1
    apply Subtype.ext
    exact congrArg (fun v : cyclicGaloisH2FixedUnits K L => v.val) hu
  · letI : Subsingleton Gal(L/K) := Fintype.card_le_one_iff_subsingleton.1 (hcard.trans_le (by omega))
    refine ⟨0, ?_⟩
    rw [cyclicGaloisCarryH2Class_zero, eq_comm]
    induction z using H2_induction_on with
    | h z =>
      rw [H2π_eq_zero_iff]
      refine ⟨fun _ => z (1, 1), ?_⟩
      funext ⟨x, y⟩
      rw [Subsingleton.elim x 1, Subsingleton.elim y 1]
      simp only [d₁₂_hom_apply, map_one, Module.End.one_apply, sub_self, zero_add]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cyclicGaloisCarryH2Class_surjective
