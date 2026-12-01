import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellLeviParabolicMaps

/-! The projected Bruhat intersection in block coordinates is
continuously isomorphic to the corresponding parabolic inside
the block-diagonal Levi. -/

noncomputable section

open Matrix Representation ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n p m : ℕ} {dβ : Fin p → ℕ} {dγ : Fin m → ℕ}
    (eβ : (Σ i : Fin p, Fin (dβ i)) ≃ Fin n)
    (eγ : (Σ j : Fin m, Fin (dγ j)) ≃ Fin n) (w : Equiv.Perm (Fin n))

local notation "β" => parabolicLabel dβ eβ
local notation "γ" => parabolicLabel dγ eγ
local notation "δ" => β ∘ w
local notation "P" => blockParabolic K β
local notation "Q" => blockParabolic K γ
local notation "A" => cellIntersection P Q (blockPermMatrix K w)
local notation "f" => coordinateLeviOver (k := K) dγ eγ
local notation "s" => blockDiagonalParabolicHom (K := K) eγ
local notation "C" => Subgroup.comap s A
local notation "H" => leviBlockParabolic (K := K) eγ δ
local notation "j" => bruhatLeviToCell (K := K) eβ eγ w

private theorem diagonalSection_bruhatLevi (h : H) : s (f (j h).val) = (j h).val := by
  apply Subtype.ext
  exact blockDiagonalPart_eq_of_mem_range eγ (j h).val h.property.1

def bruhatLeviCoordinateEquiv : C ≃ₜ* H where
  toFun x := ⟨(s x.val).val, ⟨x.val, rfl⟩,
    (conj_blockPermMatrix_mem_blockUpper_iff w).mp x.property⟩
  invFun h := ⟨f (j h).val, by
    change s (f (j h).val) ∈ A
    rw [diagonalSection_bruhatLevi eβ eγ w h]
    exact (j h).property⟩
  left_inv x := by
    apply Subtype.ext
    exact coordinateLeviOver_leftInverse eγ x.val
  right_inv h := by
    apply Subtype.ext
    exact congrArg (fun q : Q => q.val) (diagonalSection_bruhatLevi eβ eγ w h)
  map_mul' x y := by
    apply Subtype.ext
    change (s (x.val * y.val)).val = (s x.val).val * (s y.val).val
    rw [map_mul, Subgroup.coe_mul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((continuous_blockDiagonalParabolicHom eγ).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_coordinateLeviOver eγ).comp (continuous_subtype_val.subtype_mk _)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatLeviCoordinateEquiv
