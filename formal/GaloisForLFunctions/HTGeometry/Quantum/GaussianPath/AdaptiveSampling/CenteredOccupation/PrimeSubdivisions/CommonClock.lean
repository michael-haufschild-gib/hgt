import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions.PrimeSelection

/-! # One subdivision for every original first-return clock -/

open Filter Set Finset Real MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
open SharpOccupation
noncomputable section

private theorem first_tick {K : ℕ} (H : selfAdjoint (Register K)) (σ : ℝ) (s : ℕ)
    {ε : ℝ} (he : 0<ε) (p : ℕ) (hp : 0<p)
    (hΔ : 0<PrecisionReturns.firstVisit H σ s ε-σ) :
    let τ := (PrecisionReturns.firstVisit H σ s ε-σ)/p
    IsLeast {i : ℕ | σ+(i:ℝ)*τ∈visitSet H s ε} p := by
  intro τ
  let v := PrecisionReturns.firstVisit H σ s ε
  have hτ : 0<τ := div_pos hΔ (Nat.cast_pos.mpr hp)
  have hdate : σ+(p:ℝ)*τ=v := by
    change σ+(p:ℝ)*((v-σ)/p)=v
    field_simp [Nat.cast_ne_zero.mpr hp.ne']
    ring
  have hv := PrecisionReturns.firstVisit_isLeast H σ s he
  refine ⟨?_,?_⟩
  · change σ+(p:ℝ)*τ∈visitSet H s ε
    rw [hdate]
    exact hv.1.2
  · intro i hi
    have ht : σ≤σ+(i:ℝ)*τ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hτ.le)
    have hh : v≤σ+(i:ℝ)*τ := hv.2 ⟨ht,hi⟩
    rw [←hdate] at hh
    exact_mod_cast (le_of_mul_le_mul_right (le_of_add_le_add_left hh) hτ)

private theorem scalar_last {K : ℕ} (H : selfAdjoint (Register K)) (σ : ℝ) (s : ℕ) {ε : ℝ} (he : 0<ε) :
    PrecisionReturns.firstVisit H σ s ε≤PrecisionReturns.firstVisit H σ 0 ε := by
  have hv := (PrecisionReturns.firstVisit_isLeast H σ 0 he).1
  obtain ⟨z,hz,C,hC,hfit⟩ := hv.2
  exact (PrecisionReturns.firstVisit_isLeast H σ s he).2 ⟨hv.1,z,hz,C,hC.trans (Nat.zero_le s),hfit⟩

/-- A common prime works at every budget up to the crossing budget. Its
size is controlled by the logarithm of the longest physical wait. The
first tick affordable at its defining budget is exactly the chosen prime. -/
theorem gaussian_common_prime_clock :
    ∃ n₀ : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let D := (2:ℕ)^K
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ ε∈Ioc (0:ℝ) (1/10), let Δ (s : ℕ) := PrecisionReturns.firstVisit H σ s ε-σ
          let y := physicalArc ε
          let B := ⌈2/y⌉₊
          let W := circuitHamiltonianSpectralWidth H
          ∀ n : ℕ, n₀≤n → B≤n → (P+1:ℕ)*log (1+Δ 0*B*W)≤n →
            ∃ p : ℕ, p.Prime ∧ n<p ∧ p≤8*n ∧ ∀ s≤P, let τ := Δ s/p
              IsLeast {i : ℕ | σ+(i:ℝ)*τ∈visitSet H s ε} p ∧ ∀ u : ℝ, ∀ j : ℕ,
                (ENNReal.ofReal y)^(D-1)*(ENNReal.ofReal (1/2:ℝ))^B≤
                  atTop.liminf (fun M => timeLaw u τ M (visitSet H j ε)) := by
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp common_prime
  refine ⟨n₀,?_⟩
  filter_upwards [gaussian_prime_subdivision_wait] with ω hw
  filter_upwards [hw] with k hk
  intro K D H P
  obtain ⟨σ,hpos,he,hpre,hrec⟩ := hk
  refine ⟨σ,hpos,he,hpre,?_⟩
  intro ε hε Δ y B W n hn hBn hnsize
  have hh (s : ℕ) (hs : s≤P) := hrec s hs ε hε
  choose Q hQ hsize hgood _ using fun s (hs : s≤P) => (hh s hs).2
  let R (s : ℕ) := if h : s≤P then Q s h else 1
  have hr (s : ℕ) (hs : s≤P) : R s=Q s hs := dif_pos hs
  have hΔ (s : ℕ) : Δ s≤Δ 0 := sub_le_sub_right (scalar_last H σ s hε.1) σ
  have hT : 0≤Δ 0*(B:ℝ)*W := mul_nonneg (mul_nonneg (hh 0 (Nat.zero_le P)).1.le (Nat.cast_nonneg _))
    (circuitHamiltonianSpectralWidth_nonneg H)
  have hlogs (s : ℕ) (hs : s≤P) : log (R s)≤log (1+Δ 0*B*W) := by
    rw [hr s hs]
    apply log_le_log (Nat.cast_pos.mpr (hQ s hs))
    rcases hsize s hs with hone | hprice
    · simpa only [hone,Nat.cast_one] using le_add_of_nonneg_right hT
    · have h₂ : (1:ℝ)≤2*π := by linarith only [pi_gt_three]
      have h₁ : (Q s hs:ℝ)≤(Q s hs:ℝ)*(2*π) := le_mul_of_one_le_right (Nat.cast_nonneg _) h₂
      have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΔ s) (Nat.cast_nonneg B))
        (circuitHamiltonianSpectralWidth_nonneg H)
      exact (h₁.trans (hprice.trans h₃)).trans (le_add_of_nonneg_left zero_le_one)
  have hsum : (∑ s ∈ range (P+1), log (R s))≤n := by
    apply le_trans (sum_le_sum (fun s (hs : s∈range (P+1)) => hlogs s (Nat.le_of_lt_succ (mem_range.mp hs))))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hnsize
  obtain ⟨p,hp,hpn,hpn',hfree⟩ := hn₀ n hn P R (fun s hs => (hr s hs).symm ▸ hQ s hs) hsum
  refine ⟨p,hp,hpn,hpn',?_⟩
  intro s hs τ
  refine ⟨first_tick H σ s hε.1 p hp.pos (hh s hs).1,?_⟩
  exact hgood s hs p hp (hBn.trans hpn.le) ((hr s hs) ▸ hfree s hs)

#print axioms gaussian_common_prime_clock
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.PrimeSubdivisions
