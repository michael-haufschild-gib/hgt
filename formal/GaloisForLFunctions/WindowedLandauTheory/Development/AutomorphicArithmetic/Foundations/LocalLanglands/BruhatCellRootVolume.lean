import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellQuotientVolume
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalDiagonalHaarValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Only roots of the right unipotent radical that are absent from
the inducing intersection contribute to its quotient-volume character. -/

noncomputable section

open Matrix Representation MeasureTheory ValuativeRel
open scoped ValuativeRel NNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ}

private theorem isPatternGroup_radical (b : Fin n → ℕ) :
    IsPatternGroup (F := K) (T := fun i j => b i < b j) (blockUnipotentRadical K b) := by
  intro g
  rw [mem_blockUnipotentRadical]
  simp only [not_lt, Matrix.sub_apply, sub_eq_zero]

private theorem diagonalEntry_haarScale {T : Fin n → Fin n → Prop}
    (a : Fin n → ℤ) (p : PatIdx T) :
    distribHaarChar K (diagonalEntryUnits (K := K) a p) =
      diagonalHaarValue K (a p.val.1) / diagonalHaarValue K (a p.val.2) := by
  let v := Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K)
  apply (eq_div_iff (diagonalHaarValue_ne_zero _)).2
  change distribHaarChar K (v ^ (a p.val.1 - a p.val.2)) *
    distribHaarChar K (v ^ a p.val.2) = distribHaarChar K (v ^ a p.val.1)
  rw [← map_mul, ← _root_.zpow_add, sub_add_cancel]

private theorem relativeVolume_radical_diagonal (b : Fin n → ℕ) (a : Fin n → ℤ) :
    let H := blockUnipotentRadical K b ⊓ localIntegralGL K
    Subgroup.relativeVolume H (H.map (MulAut.conj (localDiagPow K a)).toMonoidHom) =
      ((∏ p : PatIdx (fun i j => b i < b j),
        diagonalHaarValue K (a p.val.1) / diagonalHaarValue K (a p.val.2)) : ℝ≥0) := by
  intro H
  rw [relativeVolume_pattern_diagonal (T := fun i j => b i < b j)
    (fun _ _ h => h) (isPatternGroup_radical b) (fun _ _ _ => lt_trans)]
  simp only [diagonalEntry_haarScale]

private theorem relativeVolume_cellFibre_diagonal (γ δ : Fin n → ℕ) (a : Fin n → ℤ) :
    let H := (blockParabolic K δ ⊓ blockUnipotentRadical K γ) ⊓ localIntegralGL K
    Subgroup.relativeVolume H (H.map (MulAut.conj (localDiagPow K a)).toMonoidHom) =
      ((∏ p : PatIdx (bruhatUnipotentPattern δ γ),
        diagonalHaarValue K (a p.val.1) / diagonalHaarValue K (a p.val.2)) : ℝ≥0) := by
  intro H
  rw [relativeVolume_pattern_diagonal (T := bruhatUnipotentPattern δ γ) (b := γ)
    (fun i j h => h.1) (isPatternGroup_bruhat_unipotent K δ γ)
    (fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩)]
  simp only [diagonalEntry_haarScale]

private theorem prod_radical_split {D : Type*} [CommMonoid D]
    (γ δ : Fin n → ℕ) (g : Fin n × Fin n → D) :
    (∏ p : PatIdx (bruhatUnipotentPattern δ γ), g p.val) *
      (∏ p : PatIdx (fun i j => γ i < γ j ∧ δ j < δ i), g p.val) =
      ∏ p : PatIdx (fun i j => γ i < γ j), g p.val := by
  classical
  let R := PatIdx (fun i j => γ i < γ j)
  let P (p : R) : Prop := δ p.val.1 ≤ δ p.val.2
  let e : {p : R // P p} ≃ PatIdx (bruhatUnipotentPattern δ γ) :=
    { toFun := fun p => ⟨p.val.val, p.val.2, p.2⟩
      invFun := fun p => ⟨⟨p.val, p.2.1⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : {p : R // ¬ P p} ≃ PatIdx (fun i j => γ i < γ j ∧ δ j < δ i) :=
    { toFun := fun p => ⟨p.val.val, p.val.2, lt_of_not_ge p.2⟩
      invFun := fun p => ⟨⟨p.val, p.2.1⟩, not_le.mpr p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.prod_equiv e (fun p => g p.val.val) (fun p => g p.val) (fun _ => rfl)
  have h' := Fintype.prod_equiv e' (fun p => g p.val.val) (fun p => g p.val) (fun _ => rfl)
  rw [← h, ← h']
  exact Fintype.prod_subtype_mul_prod_subtype P (fun p => g p.val)

variable {m : ℕ} {d : Fin m → ℕ} (e : (Σ i : Fin m, Fin (d i)) ≃ Fin n)
    (β : Fin n → ℕ) (w : Equiv.Perm (Fin n))

local notation "γ" => parabolicLabel d e
local notation "δ" => β ∘ w
local notation "U" => blockUnipotentRadical K γ
local notation "A" => cellIntersection (blockParabolic K β) (blockParabolic K γ) (blockPermMatrix K w)
local notation "f" => (coordinateLeviOver (k := K) d e)

/-- The Bruhat-cell quotient volume on a diagonal is the product
over the roots moved below the inducing parabolic. -/
theorem bruhatCellQuotientVolume_diagonal_prod (J : CompactOpenSubgroup (f).ker)
    (a : Fin n → ℤ) :
    kernelQuotientVolumeCharacter A f J (bruhatCellDiagonal e β w a) =
      (((∏ p : PatIdx (fun i j => γ i < γ j ∧ δ j < δ i),
        diagonalHaarValue K (a p.val.1) / diagonalHaarValue K (a p.val.2)) : ℝ≥0) : ℝ) := by
  rw [bruhatCellQuotientVolume_diagonal e β w]
  apply congrArg Complex.ofReal
  let B := blockParabolic K δ ⊓ U
  let I := localIntegralGL (n := Fin n) K
  let c := (MulAut.conj (localDiagPow K a)).toMonoidHom
  have hB : B.map c = B :=
    map_conj_localDiagPow_pattern (isPatternGroup_bruhat_unipotent K δ γ) a
  have hBI : (U ⊓ I) ⊓ B = B ⊓ I := by
    calc
      _ = ((U ⊓ B) ⊓ I) := inf_right_comm _ _ _
      _ = _ := by rw [inf_eq_right.mpr (inf_le_right : B ≤ U)]
  have hMap : (U ⊓ I).map c ⊓ B = (B ⊓ I).map c := by
    rw [← hBI, Subgroup.map_inf (U ⊓ I) B c (MulAut.conj (localDiagPow K a)).injective, hB]
  change quotientRelativeVolume B (U ⊓ I) ((U ⊓ I).map c) = _
  rw [quotientRelativeVolume, hBI, hMap, relativeVolume_radical_diagonal γ a,
    relativeVolume_cellFibre_diagonal γ δ a]
  let g (p : Fin n × Fin n) := diagonalHaarValue K (a p.1) / diagonalHaarValue K (a p.2)
  have hprod := prod_radical_split γ δ g
  have hnonzero : (∏ p : PatIdx (bruhatUnipotentPattern δ γ), g p.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => div_ne_zero (diagonalHaarValue_ne_zero _) (diagonalHaarValue_ne_zero _)
  rw [← hprod, NNReal.coe_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hnonzero)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatCellQuotientVolume_diagonal_prod
