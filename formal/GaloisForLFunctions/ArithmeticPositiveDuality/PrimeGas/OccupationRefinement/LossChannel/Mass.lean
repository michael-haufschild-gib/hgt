import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ModeCapacities.Partition

/-! # The weight of unresolved emission histories detects the side of the critical line -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open Finset ModeCapacities CoassociativeSplitting

def mass (K : Kernel) (n : ℕ+) := ∑ i : n.val.divisorsAntidiagonal,
  ‖K (divisorsAntidiagonalFactors n i).1 (divisorsAntidiagonalFactors n i).2‖ ^ 2

private def moment (u v : ℕ → ℝ) (n : ℕ+) (x : ℝ) :=
  ∑ d ∈ n.val.divisorsAntidiagonal, (branch u v d.1 d.2)^x

private theorem mass_moment (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    mass (kernel s u v) n = moment u v n (2*s.re) := by
  simp only [mass, kernel_norm s hu hv]
  change (∑ i : n.val.divisorsAntidiagonal, (branch u v i.val.1 i.val.2)^(2*s.re)) =
    ∑ d ∈ n.val.divisorsAntidiagonal, (branch u v d.1 d.2)^(2*s.re)
  rw [univ_eq_attach, sum_attach _ (fun d : ℕ × ℕ => (branch u v d.1 d.2)^(2*s.re))]

/-- A nonvacuum shell has two different endpoints, so each positive branch
has probability strictly below one even with species-dependent capacities. -/
private theorem moment_decreases {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) {n : ℕ+}
    (hn : 1<n.val) : StrictAnti (moment u v n) := by
  have left : (1,n.val) ∈ n.val.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩
  have right : (n.val,1) ∈ n.val.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,n.ne_zero⟩
  have pos (d : ℕ × ℕ) (hd : d∈n.val.divisorsAntidiagonal) : 0 < branch u v d.1 d.2 :=
    branch_pos hu hv (divisorsAntidiagonalFactors n ⟨d,hd⟩).1 (divisorsAntidiagonalFactors n ⟨d,hd⟩).2
  intro x y h
  apply sum_lt_sum_of_nonempty ⟨_,left⟩
  intro d hd
  have other : ∃ e ∈ n.val.divisorsAntidiagonal, e≠d := by
    by_cases eqn : (1,n.val)=d
    · exact ⟨_,right,fun H => hn.ne (congrArg Prod.fst (eqn.trans H.symm))⟩
    · exact ⟨_,left,eqn⟩
  obtain ⟨e,he,ne⟩ := other
  have lt : branch u v d.1 d.2 < 1 := by
    rw [← branch_sum hu hv n]
    exact single_lt_sum ne hd he (pos e he) (fun z hz _ => (pos z hz).le)
  exact Real.strictAnti_rpow_of_base_lt_one (pos d hd) lt h

theorem mass_on_line (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (line : s.re=1/2) (n : ℕ+) :
    mass (kernel s u v) n = 1 :=
  (finite_shell _ n).unique (((CoassociativeSplitting.isometric_iff _).mp ((conserving_iff s hu hv).mpr line)) n)

/-- Strict inequalities in a single shell distinguish both sides.
The conclusion is valid on every nonvacuum emitted label. -/
theorem mass_side (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) {n : ℕ+} (hn : 1<n.val) :
    (mass (kernel s u v) n < 1 ↔ 1/2 < s.re) ∧
    (mass (kernel s u v) n = 1 ↔ s.re = 1/2) ∧
    (1 < mass (kernel s u v) n ↔ s.re < 1/2) := by
  have one : moment u v n 1 = 1 := by simpa only [moment,Real.rpow_one] using branch_sum hu hv n
  have anti := moment_decreases hu hv hn
  have lt (x y : ℝ) : moment u v n x < moment u v n y ↔ y<x :=
    ⟨fun h => lt_of_not_ge (fun hxy => (not_lt_of_ge (anti.antitone hxy)) h), fun h => anti h⟩
  have eqn : moment u v n (2*s.re) = moment u v n 1 ↔ 2*s.re=1 := anti.injective.eq_iff
  have below := lt (2*s.re) 1
  have above := lt 1 (2*s.re)
  rw [one] at below above eqn
  rw [mass_moment s hu hv, below, eqn, above]
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> constructor <;> intro h <;> linarith only [h]

#print axioms mass_on_line
#print axioms mass_side

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
