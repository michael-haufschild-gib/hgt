import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Freedom

/-! # Which extra splitting odds are fixed by finitely many packet measurements? -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open PacketReadout ModeCapacities SquareTest

/-- Measured energies consist of the apparatus log odds and the prime energies up to the cutoff. -/
def generators (x : ℝ) (N : ℕ+) : Set ℝ :=
  insert (Real.log x) {e | ∃ p : Nat.Primes, p.val≤N.val ∧ Real.log (p.val:ℝ)=e}

def measuredSpan (x : ℝ) (N : ℕ+) := Submodule.span ℚ (generators x N)

private theorem small_log (x : ℝ) (N : ℕ+) (j : ℕ) :
    0<j → j≤N.val → Real.log (j:ℝ)∈measuredSpan x N := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro pos bound
    by_cases unit : j=1
    · rw [unit,Nat.cast_one,Real.log_one]
      exact Submodule.zero_mem _
    by_cases prime : j.Prime
    · exact Submodule.subset_span (show Real.log (j:ℝ)∈generators x N from Or.inr ⟨⟨j,prime⟩,bound,rfl⟩)
    have high : 1<j := by omega
    obtain ⟨a,⟨b,prod⟩,ha,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt high).mp prime
    have hb : 0<b := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at prod; omega
    have blt : b<j := by
      rw [prod]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ha hb
    have ap : 0<a := lt_trans Nat.zero_lt_one ha
    rw [prod,Nat.cast_mul,Real.log_mul (Nat.cast_pos.mpr ap).ne' (Nat.cast_pos.mpr hb).ne']
    exact (measuredSpan x N).add_mem (ih a lt ap (lt.le.trans bound)) (ih b blt hb (blt.le.trans bound))

theorem weight_agreement (A B : Response) {x : ℝ} (hx : 0<x) :
    W A x=W B x ↔ logAction A (Real.log x)=logAction B (Real.log x) := by
  rw [weight_from_action A hx,weight_from_action B hx,Real.exp_injective.eq_iff]

def samePackets (A B : Response) (u v : ℕ → ℝ) (p : Nat.Primes) (N : ℕ+) :=
  ∀ k≤N.val, stay A u v (rayState p k)=stay B u v (rayState p k)

/-- Equality of actual survival measurements is exactly agreement on the measured energy span. -/
theorem packets_iff_span (A B : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) (N : ℕ+) :
    samePackets A B u v p N ↔ ∀ e∈measuredSpan (u p.val/v p.val) N, logAction A e=logAction B e := by
  let x := u p.val/v p.val
  have hx : 0<x := div_pos (hu p) (hv p)
  rw [samePackets,packet_tomography A B hu hv hu hv p p N]
  constructor
  · rintro ⟨odds,integers⟩ e he
    apply LinearMap.eqOn_span (s:=generators x N) (f:=logAction A) (g:=logAction B) _ he
    intro t ht
    rcases ht with same|⟨q,small,rfl⟩
    · exact same.symm ▸ (weight_agreement A B hx).mp odds
    · exact (weight_agreement A B (Nat.cast_pos.mpr q.property.pos)).mp (integers _ q.property.pos small)
  · intro agree
    refine ⟨(weight_agreement A B hx).mpr (agree _ (Submodule.subset_span (show Real.log x∈generators x N from Or.inl rfl))),?_⟩
    intro j pos bound
    exact (weight_agreement A B (Nat.cast_pos.mpr pos)).mpr (agree _ (small_log x N j pos bound))

/-- Relative to any reference instrument, the next odds reading is fixed on the span
and ranges over every positive real value off it. -/
theorem possible_after_packets (B : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) (N : ℕ+) {z : ℝ} (hz : 0<z) (y : ℝ) :
    (∃ A : Response, samePackets A B u v p N ∧ W A z=y) ↔
      0<y ∧ (Real.log z∈measuredSpan (u p.val/v p.val) N → y=W B z) := by
  let V := measuredSpan (u p.val/v p.val) N
  constructor
  · rintro ⟨A,same,rfl⟩
    exact ⟨W_pos A hz,fun inside => (weight_agreement A B hz).mpr ((packets_iff_span A B hu hv p N).mp same _ inside)⟩
  · rintro ⟨pos,forced⟩
    by_cases inside : Real.log z∈V
    · exact ⟨B,fun _ _ => rfl,(forced inside).symm⟩
    obtain ⟨T,fix,hit⟩ := prescribe (logAction B) V inside (Real.log y)
    refine ⟨fromAction T,(packets_iff_span _ B hu hv p N).mpr (fun e he => (action_from_linear T e).trans (fix e he)),?_⟩
    rw [weight_from_linear T hz,hit,Real.exp_log pos]

#print axioms packets_iff_span
#print axioms possible_after_packets

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
