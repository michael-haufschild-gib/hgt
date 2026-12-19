import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Physical
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.MaximumOccupation
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion

/-!
# Every dip of the gate count is followed by regrowth to 2K

The lag law: if e^{-ivH} is within e of an s-gate circuit and e^{-i(v+t)H} is within e' of an
s'-gate circuit, then e^{-itH} = e^{-i(v+t)H} e^{ivH} is within e + e' of an (s + s')-gate circuit,
since time reversal keeps the gate count. On the Gaussian chain every fit at a date of a fixed
compact positive interval needs more than (2 - η)K gates. Hence after every dip, at any date v
and any depth s, the gate count at v + t is above (2 - η)K - s for all t in [A, T], and the same
holds at v - t. Renewed growth after a dip reaches at least the startup floor within a fixed
time, uniformly over all dates, including returns at doubly exponential times.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
noncomputable section

private abbrev Reg (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- **Regrowth after every dip.** Almost surely, for 0 < A, 0 < η and errors with
(e + e')² < 2, for all large chains of K = n + 2 sites: whenever e^{-ivH} is within e of a circuit
of s gates, every fit within e' of e^{-i(v ± t)H} with t ∈ [A, T] needs more than (2 - η)K - s
gates. -/
theorem gaussian_dip_regrowth_gates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η e e' : ℝ, 0 < A → 0 < η → (e+e')^2 < 2 →
      ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, ∀ s : ℕ,
        HasProjectiveCircuitApproximation (n+2) e s
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) v) →
        ∀ t ∈ Icc A T, ∀ s' : ℕ,
          (HasProjectiveCircuitApproximation (n+2) e' s'
              (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) (v+t)) ∨
            HasProjectiveCircuitApproximation (n+2) e' s'
              (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) (v-t))) →
          (2-η)*(n+2:ℕ)-s < (s':ℝ) := by
  filter_upwards [OrderedTransfers.gaussian_gate_floor] with ω hω
  intro A T η e e' hA hη he
  filter_upwards [hω A T η (e+e') hA hη he] with n hn
  intro v s hv t ht s' hfit
  let H : selfAdjoint (Reg (n+2)) :=
    ⟨pathHamiltonian (pathPauliDisorderShell ω n), isSelfAdjoint_pathHamiltonian _⟩
  have hvH : HasProjectiveCircuitApproximation (n+2) e s (unitaryEvolution H.val v) := hv
  rcases hfit with hf | hf
  · have hf' : HasProjectiveCircuitApproximation (n+2) e' s' (unitaryEvolution H.val (v+t)) := hf
    have hneg := HasProjectiveCircuitApproximation.neg_time H hvH
    have hsum := affordable_add_time H hf' hneg
    rw [show v+t+-v = t by ring, add_comm e' e] at hsum
    have := hn t ht (s'+s) hsum
    push_cast at this ⊢
    linarith
  · have hf' : HasProjectiveCircuitApproximation (n+2) e' s' (unitaryEvolution H.val (v-t)) := hf
    have hneg := HasProjectiveCircuitApproximation.neg_time H hf'
    have hsum := affordable_add_time H hvH hneg
    rw [show v+-(v-t) = t by ring] at hsum
    have := hn t ht (s+s') hsum
    push_cast at this ⊢
    linarith

#print axioms gaussian_dip_regrowth_gates

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
