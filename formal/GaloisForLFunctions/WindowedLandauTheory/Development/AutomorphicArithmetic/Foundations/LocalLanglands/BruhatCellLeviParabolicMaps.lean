import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LeviBlockParabolicCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellInducingRadical
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellQuotientVolume
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IntegralParabolicModulus

/-! The Levi intersection of a Bruhat cell maps to the inducing
Levi by permutation conjugation followed by block projection.
The map permutes diagonal exponents and preserves integral elements. -/

noncomputable section

open Matrix Representation ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n p m : ℕ} {dβ : Fin p → ℕ} {dγ : Fin m → ℕ}
    (eβ : (Σ i : Fin p, Fin (dβ i)) ≃ Fin n) (eγ : (Σ j : Fin m, Fin (dγ j)) ≃ Fin n)
    (w : Equiv.Perm (Fin n))

local notation "β" => parabolicLabel dβ eβ
local notation "γ" => parabolicLabel dγ eγ
local notation "δ" => β ∘ w
local notation "γ'" => fun i => γ (Equiv.symm w i)
local notation "P" => blockParabolic K β
local notation "Q" => blockParabolic K γ
local notation "A" => cellIntersection P Q (blockPermMatrix K w)
local notation "H" => leviBlockParabolic (K := K) eγ δ
local notation "H'" => leviBlockParabolic (K := K) eβ γ'

def bruhatLeviToCell : H →* A where
  toFun h := ⟨⟨h.val, by
    obtain ⟨u, hu⟩ := h.property.1
    rw [← hu]
    exact (blockDiagonalParabolicOver eγ u).property⟩,
    (conj_blockPermMatrix_mem_blockUpper_iff w).mpr h.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem bruhatLeviToCell_diagonal (a : Fin n → ℤ) :
    bruhatLeviToCell eβ eγ w (leviBlockParabolicDiagonal (K := K) eγ δ a) =
      bruhatCellDiagonal eγ β w a := rfl

def bruhatLeviToLeftParabolic : H →* P :=
  (cellIntersectionToLeft P Q (blockPermMatrix K w)).comp (bruhatLeviToCell eβ eγ w)

def bruhatLeviToInducingLevi : H →* H' :=
  ((blockDiagonalGL (R := K) eβ).comp
    ((coordinateLeviOver dβ eβ).comp (bruhatLeviToLeftParabolic eβ eγ w))).codRestrict _
    (fun h => by
      let g := bruhatLeviToLeftParabolic eβ eγ w h
      refine ⟨⟨coordinateLeviOver dβ eβ g, rfl⟩, ?_⟩
      have hg : g.val ∈ blockParabolic K γ' := by
        apply (conj_blockPermMatrix_mem_blockUpper_iff w).mpr
        change h.val ∈ blockParabolic K (γ' ∘ w)
        have he : γ' ∘ w = γ := by funext i; simp
        rw [he]
        exact (bruhatLeviToCell eβ eγ w h).val.property
      intro i j hij
      change (blockDiagonalPart eβ g).val.val i j = 0
      rw [blockDiagonalPart_apply]
      split_ifs
      · exact hg hij
      · rfl)

theorem blockPermMatrix_mem_localIntegralGL (u : Equiv.Perm (Fin n)) :
    blockPermMatrix K u ∈ localIntegralGL K := by
  have h (v : Equiv.Perm (Fin n)) : MatrixValBound K (blockPermMatrix K v).val 1 := by
    intro i j
    rw [blockPermMatrix_apply]
    split_ifs <;> simp
  exact ⟨h u, by rw [← map_inv]; exact h u⁻¹⟩

theorem bruhatLeviToLeftParabolic_integral {h : H} (hh : h.val ∈ localIntegralGL K) :
    (bruhatLeviToLeftParabolic eβ eγ w h).val ∈ localIntegralGL K := by
  let I := localIntegralGL (n := Fin n) K
  have hw : blockPermMatrix K w ∈ I := blockPermMatrix_mem_localIntegralGL w
  exact I.mul_mem (I.mul_mem hw hh) (I.inv_mem hw)

theorem bruhatLeviToInducingLevi_integral {h : H} (hh : h.val ∈ localIntegralGL K) :
    (bruhatLeviToInducingLevi eβ eγ w h).val ∈ localIntegralGL K :=
  blockDiagonalPart_integral eβ (bruhatLeviToLeftParabolic_integral eβ eγ w hh)

theorem blockPermMatrix_conj_localDiagPow (a : Fin n → ℤ) :
    blockPermMatrix K w * localDiagPow K a * (blockPermMatrix K w)⁻¹ =
      localDiagPow K (a ∘ ⇑(w⁻¹)) := by
  apply Units.ext
  ext i j
  rw [conj_blockPermMatrix_apply]
  simp only [localDiagPow_val, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · rw [if_neg (fun he => h ((w⁻¹ : Equiv.Perm (Fin n)).injective he)), if_neg h]

theorem bruhatLeviToLeftParabolic_diagonal (a : Fin n → ℤ) :
    (bruhatLeviToLeftParabolic eβ eγ w
      (leviBlockParabolicDiagonal (K := K) eγ δ a)).val = localDiagPow K (a ∘ ⇑(w⁻¹)) :=
  blockPermMatrix_conj_localDiagPow w a

theorem bruhatLeviToInducingLevi_diagonal (a : Fin n → ℤ) :
    bruhatLeviToInducingLevi eβ eγ w (leviBlockParabolicDiagonal (K := K) eγ δ a) =
      leviBlockParabolicDiagonal eβ γ' (a ∘ ⇑(w⁻¹)) := by
  let g := bruhatLeviToLeftParabolic eβ eγ w (leviBlockParabolicDiagonal (K := K) eγ δ a)
  have h : g.val = localDiagPow K (a ∘ ⇑(w⁻¹)) := bruhatLeviToLeftParabolic_diagonal eβ eγ w a
  apply Subtype.ext
  change (blockDiagonalPart eβ g).val = _
  refine (blockDiagonalPart_eq_of_mem_range eβ g ?_).trans h
  rw [h]
  exact (leviBlockParabolicDiagonal (K := K) eβ γ' (a ∘ ⇑(w⁻¹))).property.1

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatLeviToInducingLevi_diagonal
