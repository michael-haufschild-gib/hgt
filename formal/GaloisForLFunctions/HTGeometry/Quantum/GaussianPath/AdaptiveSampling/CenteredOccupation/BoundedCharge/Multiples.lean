import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.VisitIndices.Counting

/-! # Frequency retained by visits at multiples of a tick -/

open Set MeasureTheory
open scoped Count
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
open EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section

/-- A visit at every indicated multiple embeds into the original prefix.
The incomplete final block costs no more than the factor L. -/
theorem multiple_frequency {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : ℕ→X) (g : ℕ→Y) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {L : ℕ} (hL : 0<L) (h : ∀ j, f j∈A → g (L*j)∈B) (N : ℕ) :
    (integerClockPrefixLaw f (N/L) : Measure X).real A ≤
      (L:ℝ)*(integerClockPrefixLaw g N : Measure Y).real B := by
  classical
  let p (j : ℕ) := f j∈A
  let q (j : ℕ) := g j∈B
  have hc : Nat.count p (N/L+1)≤Nat.count q (N+1) := by
    rw [Nat.count_eq_card_fintype,Nat.count_eq_card_fintype]
    let F (j : {k : ℕ // k<N/L+1 ∧ p k}) : {k : ℕ // k<N+1 ∧ q k} :=
      ⟨L*j.val,Nat.lt_succ_of_le ((Nat.mul_le_mul_left L (Nat.le_of_lt_succ j.2.1)).trans
        (Nat.mul_div_le N L)),h j.val j.2.2⟩
    exact Fintype.card_le_of_injective F fun i j he => Subtype.ext
      (Nat.eq_of_mul_eq_mul_left hL (congrArg Subtype.val he))
  have hd : N+1≤L*(N/L+1) := by
    have hr := Nat.mod_lt N hL
    have he := Nat.div_add_mod N L
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hd' : (N:ℝ)+1≤(L:ℝ)*((N/L:ℕ)+1:ℝ) := by exact_mod_cast hd
  rw [prefix_count _ _ hA,prefix_count _ _ hB]
  change (Nat.count p (N/L+1):ℝ)/((N/L:ℕ)+1:ℝ)≤(L:ℝ)*((Nat.count q (N+1):ℝ)/((N:ℝ)+1))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Nat.count q (N+1):ℝ)*((L:ℝ)*((N/L:ℕ)+1:ℝ)) :=
      mul_le_mul (Nat.cast_le.mpr hc) hd' (by positivity) (by positivity)
    _ = _ := by ring

#print axioms multiple_frequency
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
