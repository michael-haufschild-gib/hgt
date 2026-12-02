import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Effects

/-! # Squarefree total energies in the two-sample composition measurement -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open Finset ModeCapacities ParticleAssembly ContinuousLinearMap

/-- A positive Gibbs weight preserves the comparison on each ordered pair. -/
theorem entry_comparison (β : ℝ) (s : ℂ) (t : Duration) (d : ℕ+ × ℕ+) :
    let j := entry β s t .joined d
    let k := entry β s t .separate d
    (j=k ↔ s.re=1/2 ∨ d.1.val.Coprime d.2.val) ∧
      (j<k ↔ 1/2<s.re ∧ ¬d.1.val.Coprime d.2.val) ∧ (k<j ↔ s.re<1/2 ∧ ¬d.1.val.Coprime d.2.val) := by
  rcases d with ⟨m,n⟩
  dsimp only
  obtain ⟨joined,apart⟩ := weighted_pair β s t m n
  rw [joined,apart]
  have positive := NormalizedTrace.boltzmann_pos β (m*n)
  rw [mul_right_inj' positive.ne',mul_lt_mul_iff_right₀ positive,mul_lt_mul_iff_right₀ positive]
  exact assembly s (emit_pos t.property) (survive_pos t.val) m n

/-- Complete survival summed over the ordered pairs with total energy log n. -/
def energyShell (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) (n : ℕ+) :=
  ∑ i : n.val.divisorsAntidiagonal, entry β s t how (divisorsAntidiagonalFactors n i)

private theorem all_coprime (n : ℕ+) :
    (∀ i : n.val.divisorsAntidiagonal, i.val.1.Coprime i.val.2) ↔ Squarefree n.val := by
  constructor
  · intro allPairs
    apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p hp ⟨k,hk⟩
    have product : p*(p*k)=n.val := (mul_assoc p p k).symm.trans hk.symm
    let i : n.val.divisorsAntidiagonal := ⟨(p,p*k),Nat.mem_divisorsAntidiagonal.mpr ⟨product,n.ne_zero⟩⟩
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dvd_refl _,⟨k,rfl⟩⟩) (allPairs i)
  · intro free i
    have eqn := (Nat.mem_divisorsAntidiagonal.mp i.property).1
    exact (Nat.squarefree_mul_iff.mp (eqn.symm ▸ free)).1

/-- On every nonsquarefree energy level at least one shared prime gives a strict
signal, with the same orientation as all other pairs on that level. -/
theorem energy_shell_sides (β : ℝ) (s : ℂ) (t : Duration) (n : ℕ+) (repeated : ¬Squarefree n.val) :
    (s.re<1/2 → energyShell β s t .separate n < energyShell β s t .joined n) ∧
    (1/2<s.re → energyShell β s t .joined n < energyShell β s t .separate n) := by
  classical
  have missing : ¬∀ i : n.val.divisorsAntidiagonal, i.val.1.Coprime i.val.2 :=
    fun h => repeated ((all_coprime n).mp h)
  obtain ⟨i,shared⟩ := not_forall.mp missing
  let pair := divisorsAntidiagonalFactors n
  have cmp (j : n.val.divisorsAntidiagonal) := entry_comparison β s t (pair j)
  constructor
  · intro lo
    apply sum_lt_sum _ ⟨i,mem_univ i,(cmp i).2.2.mpr ⟨lo,shared⟩⟩
    intro j _
    by_cases cop : j.val.1.Coprime j.val.2
    · exact ((cmp j).1.mpr (Or.inr cop)).ge
    · exact ((cmp j).2.2.mpr ⟨lo,cop⟩).le
  · intro hi
    apply sum_lt_sum _ ⟨i,mem_univ i,(cmp i).2.1.mpr ⟨hi,shared⟩⟩
    intro j _
    by_cases cop : j.val.1.Coprime j.val.2
    · exact ((cmp j).1.mpr (Or.inr cop)).le
    · exact ((cmp j).2.1.mpr ⟨hi,cop⟩).le

theorem energy_shell_iff (β : ℝ) (s : ℂ) (t : Duration) (n : ℕ+) :
    energyShell β s t .joined n = energyShell β s t .separate n ↔ s.re=1/2 ∨ Squarefree n.val := by
  constructor
  · intro same
    by_cases free : Squarefree n.val
    · exact Or.inr free
    · apply Or.inl
      obtain lo|line|hi := lt_trichotomy s.re (1/2)
      · exact False.elim (((energy_shell_sides β s t n free).1 lo).ne same.symm)
      · exact line
      · exact False.elim (((energy_shell_sides β s t n free).2 hi).ne same)
  · intro condition
    apply sum_congr rfl
    intro i _
    apply (entry_comparison β s t (divisorsAntidiagonalFactors n i)).1.mpr
    exact Or.imp_right (fun free => (all_coprime n).mpr free i) condition

/-- Regrouping the full trace by total energy counts every ordered input exactly once. -/
theorem trace_energy_shells (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol)
    (h : (effect β s t how).IsTraceClass) :
    opTrace (effect β s t how)=((∑' n, energyShell β.val s t how n : ℝ):ℂ) := by
  let e := sigmaAntidiagonalEquivProd
  let F := entry β.val s t how
  have pairSum : Summable F := (pair_domain β.val s t how).mpr ((trace_domain β s t how).mp h)
  have grouped : Summable (fun i => F (e i)) := e.summable_iff.mpr pairSum
  rw [(record _ _ _ _ h).2]
  apply congrArg Complex.ofReal
  change (∑' d, F d)=_
  rw [←e.tsum_eq F,grouped.tsum_sigma]
  apply tsum_congr
  intro n
  exact tsum_fintype (fun i : n.val.divisorsAntidiagonal => F (divisorsAntidiagonalFactors n i))

#print axioms entry_comparison
#print axioms energy_shell_sides
#print axioms energy_shell_iff
#print axioms trace_energy_shells

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
