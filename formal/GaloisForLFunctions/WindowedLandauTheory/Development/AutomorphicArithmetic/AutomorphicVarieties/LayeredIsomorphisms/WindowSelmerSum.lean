import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLengthInvariant

/-! A uniform bound on each weight gives a bound on the total Selmer length below the cutoff. -/

open NumberField WindowedLandauTheory.GaloisCohomology UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def VVat (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (t : ℕ) (B : ℝ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (D : LData E Ω l),
    (∀ e : ℕ, 0 < e → e < t → shaLen D (e : ℤ) ≠ ⊤) ∧ ∑ e ∈ Finset.Ico 1 t, ((shaLen D (e : ℤ)).toNat : ℝ) ≤ B

def BoundedHeightTwoPlaceCondition (E : Type) [Field E] [NumberField E] (t : ℕ) (B : ℝ) : Prop := VVat 2 E t B

end UpperTheory.V

open UpperTheory.V

theorem UpperTheory.V.Win.vvat :
    ∀ (l t : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (T b B : ℝ), 0 ≤ b → (t : ℝ) ≤ T → T * b ≤ B →
      (∀ e : ℕ, 1 ≤ e → e < t → shaInv E l e ≠ ⊤ ∧ ((shaInv E l e).toNat : ℝ) ≤ b) → VVat l E t B := by
  intro l t _ E _ _ T b B hb htT hTB h Ω _ _ _ D
  refine ⟨fun e he het => by rw [shaLen_eq_shaInv]; exact (h e he het).1, ?_⟩
  calc ∑ e ∈ Finset.Ico 1 t, ((shaLen D e).toNat : ℝ) ≤ ∑ _e ∈ Finset.Ico 1 t, b := by
        apply Finset.sum_le_sum
        intro e he
        rw [Finset.mem_Ico] at he
        rw [shaLen_eq_shaInv]
        exact (h e he.1 he.2).2
    _ = ((t - 1 : ℕ) : ℝ) * b := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ T * b := mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Nat.sub_le t 1) htT) hb
    _ ≤ B := hTB

#print axioms UpperTheory.V.Win.vvat
