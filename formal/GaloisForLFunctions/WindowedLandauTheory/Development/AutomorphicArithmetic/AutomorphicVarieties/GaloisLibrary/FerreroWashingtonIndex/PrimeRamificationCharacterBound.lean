import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CongruenceInertiaCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalTameInertiaGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.TameInertiaAdditiveCharacters
import Mathlib.GroupTheory.Index

/-! Adding a prime away from the character exponent contributes at
most one prime-exponent parameter per orbit of places. -/

noncomputable section

open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameKummer
open scoped Pointwise

namespace UpperTheory.V.FW

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

def inertiaAwayFrom (N : ℕ) : Set (G ℚ Ω) :=
  {g | ∃ A : ValuationSubring Ω, ¬ A.valuation (N : Ω) < 1 ∧ g ∈ Ine (F := ℚ) A}

theorem conjugate_mem_inertiaAwayFrom (N : ℕ) (g s : G ℚ Ω)
    (hs : s ∈ inertiaAwayFrom (Ω := Ω) N) :
    g * s * g⁻¹ ∈ inertiaAwayFrom (Ω := Ω) N := by
  obtain ⟨A, hA, hs⟩ := hs
  refine ⟨g • A, ?_, conjugate_Ine_smul A g s hs⟩
  rwa [← map_natCast g N, valuation_smul_apply_lt_one_iff]

def PlaceOrbitBound (V : Subgroup (G ℚ Ω)) (p k : ℕ) : Prop :=
  ∃ T : Finset (ValuationSubring Ω), T.card ≤ k ∧
    (∀ A ∈ T, A.valuation (p : Ω) < 1) ∧
    ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → ∃ B ∈ T, ∃ v : V, v.val • B = A

theorem finite_card_characters_of_adjoinRamifiedPrime
    (V : Subgroup (G ℚ Ω)) (N p l k b : ℕ) [Fact p.Prime] [Fact l.Prime]
    (hpl : p.Coprime l) (hOrb : PlaceOrbitBound V p k)
    (hV : ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → Ine (F := ℚ) A ≤ V)
    (hb : Finite (CharOff V (inertiaAwayFrom N) l) ∧
      Nat.card (CharOff V (inertiaAwayFrom N) l) ≤ b) :
    Finite (CharOff V (inertiaAwayFrom (N * p)) l) ∧
      Nat.card (CharOff V (inertiaAwayFrom (N * p)) l) ≤ b * l ^ k := by
  classical
  obtain ⟨T, hTk, hTp, hcov⟩ := hOrb
  choose γ hγ using fun B : T => exists_rational_tame_inertia_generator B.val p (hTp B.val B.2)
  let inc (B : T) : Ine (F := ℚ) B.val →* V := Subgroup.inclusion (hV B.val (hTp B.val B.2))
  let X := CharOff V (inertiaAwayFrom (N * p)) l
  let Y := CharOff V (inertiaAwayFrom N) l
  let E : X →+ (T → ZMod l) := AddMonoidHom.mk'
    (fun φ B => φ.val (inc B (γ B))) (fun _ _ => rfl)
  have hker (φ : E.ker) : φ.val.val ∈ Y := by
    refine ⟨φ.val.2.1, φ.val.2.2.1, ?_⟩
    intro u hu
    obtain ⟨A, hAN, huA⟩ := hu
    by_cases hAp : A.valuation (p : Ω) < 1
    · obtain ⟨B, hB, v, hv⟩ := hcov A hAp
      let B' : T := ⟨B, hB⟩
      have hu' : (v⁻¹ * u * v).val ∈ Ine (F := ℚ) B := by
        have he := conjugate_Ine_smul A v.val⁻¹ u.val huA
        rwa [← hv, inv_smul_smul, inv_inv] at he
      let χ : Ine (F := ℚ) B → ZMod l := fun g => φ.val.val (inc B' g)
      have hχ : IsLocallyConstant χ :=
        φ.val.2.1.comp_continuous (continuous_subtype_val.subtype_mk _)
      have hχadd (g t : Ine (F := ℚ) B) : χ (g * t) = χ g + χ t := by
        change φ.val.val (inc B' (g * t)) = _
        rw [map_mul]
        exact φ.val.2.2.1 _ _
      have hχz : χ (γ B') = 0 := congrFun (show E φ.val = 0 from φ.2) B'
      have hvanish := additiveCharacter_eq_zero_of_tameGen B l
        (natCast_valuation_not_lt_one B (hTp B hB) hpl)
        (γ B') (hγ B') χ hχ hχadd hχz ⟨_, hu'⟩
      change φ.val.val (v⁻¹ * u * v) = 0 at hvanish
      have h₁ := φ.val.2.2.1 1 1
      rw [mul_one] at h₁
      have hz : φ.val.val 1 = 0 := add_left_cancel (h₁.symm.trans (add_zero _).symm)
      have hvinv := φ.val.2.2.1 v⁻¹ v
      rw [inv_mul_cancel, hz] at hvinv
      rwa [φ.val.2.2.1, φ.val.2.2.1, add_right_comm, ← hvinv, zero_add] at hvanish
    · apply φ.val.2.2.2 u
      exact ⟨A, by
        rw [Nat.cast_mul, map_mul]
        exact not_lt.mpr (one_le_mul (not_lt.mp hAN) (not_lt.mp hAp)), huA⟩
  let i (φ : E.ker) : Y := ⟨φ.val.val, hker φ⟩
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun ψ : Y => ψ.val) e))
  letI : Finite Y := hb.1
  have hfin : Finite E.ker := Finite.of_injective i hi
  have hR : Finite E.range := inferInstance
  have hX : Finite X := E.finite_iff_finite_ker_range.mpr ⟨hfin, hR⟩
  refine ⟨hX, ?_⟩
  calc
    Nat.card X = Nat.card E.ker * Nat.card E.range := by
      rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
    _ ≤ b * Nat.card (T → ZMod l) := Nat.mul_le_mul
      ((Nat.card_le_card_of_injective i hi).trans hb.2)
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    _ ≤ b * l ^ k := by
      have hTc : Nat.card T = T.card := by simp [Nat.card_eq_fintype_card]
      rw [Nat.card_fun, Nat.card_zmod, hTc]
      exact Nat.mul_le_mul_left b (Nat.pow_le_pow_right (Fact.out : l.Prime).pos hTk)

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.finite_card_characters_of_adjoinRamifiedPrime
