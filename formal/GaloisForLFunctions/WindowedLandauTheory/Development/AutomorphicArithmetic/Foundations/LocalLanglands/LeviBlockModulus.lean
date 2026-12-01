import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LeviBlockParabolicCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IntegralParabolicModulus

/-! Inside a block-diagonal Levi, the internal parabolic modulus
uses only roots with both indices in the same outer block. Refining
the two block labellings realizes it by block determinants. -/

noncomputable section

open Matrix ValuativeRel MeasureTheory
open scoped NNReal ValuativeRel Classical

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)

local notation "γ" => parabolicLabel d e

private def leviBlockParabolicToRefinement (b : Fin n → ℕ) :
    leviBlockParabolic (K := K) e b →* blockParabolic K (refineBlockLabels γ b) where
  toFun h := ⟨h.val, fun {i j} hij => by
    by_cases he : γ j = γ i
    · exact h.property.2 ((refineBlockLabels_lt_iff_of_eq he).1 hij)
    · exact (mem_blockDiagonalGL_range_iff e h.val).1 h.property.1 i j (Ne.symm he)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem exists_coarseLabels (b : Fin n → ℕ) {m' : ℕ} {d' : Fin m' → ℕ}
    (er : (Σ j : Fin m', Fin (d' j)) ≃ Fin n)
    (hr : parabolicLabel d' er = refineBlockLabels γ b) :
    ∃ c : Fin m' → ℕ, ∀ i : Fin n, c (er.symm i).1 = γ i := by
  let c (j : Fin m') := if h : Nonempty (Fin (d' j)) then γ (er ⟨j, Classical.choice h⟩) else 0
  refine ⟨c, fun i => ?_⟩
  let j := (er.symm i).1
  have hj : Nonempty (Fin (d' j)) := ⟨(er.symm i).2⟩
  have hlabel : parabolicLabel d' er (er ⟨j, Classical.choice hj⟩) = parabolicLabel d' er i := by
    simp only [parabolicLabel, Equiv.symm_apply_apply, j]
  rw [hr] at hlabel
  change c j = _
  rw [show c j = γ (er ⟨j, Classical.choice hj⟩) from dif_pos hj]
  exact (refineBlockLabels_eq_iff.mp hlabel).1

theorem exists_leviBlockModulus (b : Fin n → ℕ) :
    ∃ χ : leviBlockParabolic (K := K) e b →* (ℝ≥0)ˣ,
      (∀ h : leviBlockParabolic (K := K) e b, h.val ∈ localIntegralGL K → χ h = 1) ∧
      ∀ a : Fin n → ℤ, (χ (leviBlockParabolicDiagonal e b a) : ℝ≥0) =
        ∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ b p.1 < b p.2},
          diagonalHaarValue K (a s.val.1) / diagonalHaarValue K (a s.val.2) := by
  obtain ⟨m', d', er, hr⟩ := exists_blockCoordinates (refineBlockLabels γ b)
  obtain ⟨c, hc⟩ := exists_coarseLabels e b er hr
  let B (j k : Fin m') : Prop := c j = c k ∧ j < k
  let inc : leviBlockParabolic (K := K) e b →* blockParabolic K (parabolicLabel d' er) :=
    { toFun h := ⟨h.val, by rw [hr]; exact (leviBlockParabolicToRefinement e b h).property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  let μ := weightedBlockDeterminantModulus (K := K) d' (blockRelationExponent d' B)
  let χ := μ.comp ((coordinateLeviOver d' er).comp inc)
  refine ⟨χ, ?_, ?_⟩
  · intro h hh
    have hh' : (inc h).val ∈ localIntegralGL K := hh
    have hI (j : Fin m') : coordinateLeviOver d' er (inc h) j ∈ localIntegralGL K :=
      localIntegralGL_of_blockDiagonalGL er (blockDiagonalPart_integral er hh') j
    exact weightedBlockDeterminantModulus_of_integral (blockRelationExponent d' B) _ hI
  · intro a
    have ha : (inc (leviBlockParabolicDiagonal (K := K) e b a)).val = localDiagPow K a := rfl
    have hproj : coordinateLeviOver d' er (inc (leviBlockParabolicDiagonal (K := K) e b a)) =
        fun j => localDiagPow K (fun i => a (er ⟨j, i⟩)) := by
      have hEq : inc (leviBlockParabolicDiagonal (K := K) e b a) =
          ⟨localDiagPow K a, localDiagPow_mem_blockParabolic (parabolicLabel d' er) a⟩ :=
        Subtype.ext ha
      rw [hEq, coordinateLeviOver_localDiagPow]
    change (μ (coordinateLeviOver d' er (inc (leviBlockParabolicDiagonal e b a))) : ℝ≥0) = _
    rw [hproj, weightedBlockDeterminantModulus_diagonal]
    have hB (p : Fin n × Fin n) :
        B (er.symm p.1).1 (er.symm p.2).1 ↔ γ p.1 = γ p.2 ∧ b p.1 < b p.2 := by
      change (c (er.symm p.1).1 = c (er.symm p.2).1 ∧
        parabolicLabel d' er p.1 < parabolicLabel d' er p.2) ↔ _
      rw [hc, hc, hr]
      exact and_congr_right fun h => refineBlockLabels_lt_iff_of_eq h
    exact Fintype.prod_equiv (Equiv.subtypeEquiv (Equiv.refl _) hB) _ _ fun _ => rfl

def leviBlockModulus (b : Fin n → ℕ) : leviBlockParabolic (K := K) e b →* (ℝ≥0)ˣ :=
  (exists_leviBlockModulus (K := K) e b).choose

theorem leviBlockModulus_of_integral (b : Fin n → ℕ) (h : leviBlockParabolic (K := K) e b)
    (hh : h.val ∈ localIntegralGL K) : leviBlockModulus e b h = 1 :=
  (exists_leviBlockModulus (K := K) e b).choose_spec.1 h hh

theorem leviBlockModulus_diagonal (b : Fin n → ℕ) (a : Fin n → ℤ) :
    (leviBlockModulus (K := K) e b (leviBlockParabolicDiagonal e b a) : ℝ≥0) =
      ∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ b p.1 < b p.2},
        diagonalHaarValue K (a s.val.1) / diagonalHaarValue K (a s.val.2) :=
  (exists_leviBlockModulus (K := K) e b).choose_spec.2 a

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_leviBlockModulus
