import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.ReturnClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.JointActions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.PrefixProbability

/-! # First larger-register wait from a single smaller-register return -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns SharpOccupation
noncomputable section

private theorem index_le_record (n p s : ℕ) (x : PrefixIndex n → ℝ) (m : ℕ) :
    (m:ℝ)≤returnClock n p s x m := by
  induction m with
  | zero =>
    have h : 0≤crossingOrigin n p (9/80) x := Real.sInf_nonneg (fun _ hu => hu.1)
    exact_mod_cast h.trans (firstVisit_isLeast _ _ _ (by norm_num : (0:ℝ)<1/10)).1.1
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (add_le_add ih (le_refl 1)).trans (returnClock_separated n p s x m)

/-- From the specified unit-separated smaller-register return at error
one tenth, the first larger-register return at that same error takes
doubly exponential time. One deterministic cutoff in the record number
works for every choice of smaller register and recording budget. -/
theorem gaussian_first_wait_at_smaller_record :
    ∃ (C : ℕ) (M : ℕ→ℕ), ∀ j q m : ℕ→ℕ,
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, j k<k → M k ≤ m k →
        let J := j k+3
        let K := k+3
        let D := 2^K
        let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let v := returnClock (j k+1) (nearHilbertContinuousCircuitBudget J) (q k) (prefixPoint (j k) ω) (m k)
        ∀ s≤nearHilbertContinuousCircuitBudget K, firstVisit H v s (1/10)-v ∈ Ioc ((2:ℝ)^D) ((2:ℝ)^(D^C)) := by
  obtain ⟨C,h⟩ := gaussian_exterior_first_wait
  obtain ⟨M,hM⟩ := h (fun _ _ => 0) (fun _ => measurable_const)
  refine ⟨C,M,?_⟩
  intro j q m
  let v (k : ℕ) (ω : PathPauliDisorder) := returnClock (j k+1)
    (nearHilbertContinuousCircuitBudget (j k+3)) (q k) (prefixPoint (j k) ω) (m k)
  have hm (k : ℕ) : Measurable (v k) := (measurable_returnClock ..).comp
    (gaussian_pauli_prefix_coordinates_law (j k+1)).measurable
  filter_upwards [hM v hm] with ω hω
  filter_upwards [hω] with k hk hj hlate
  have hp : prefixPoint (j k) (eraseTerminal k ω)=prefixPoint (j k) ω := by
    funext i
    change pathPauliDisorderShell (eraseTerminal k ω) (j k+1) _ = pathPauliDisorderShell ω (j k+1) _
    rw [shell_before hj]
  have he : v k (eraseTerminal k ω)=v k ω :=
    congrArg (fun x => returnClock (j k+1) (nearHilbertContinuousCircuitBudget (j k+3)) (q k) x (m k)) hp
  have hbound : (M k:ℝ)≤v k ω := (Nat.cast_le.mpr hlate : (M k:ℝ) ≤ m k).trans (index_le_record _ _ _ _ _)
  rw [he] at hk
  simpa only [zero_add] using hk hbound

#print axioms gaussian_first_wait_at_smaller_record
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
