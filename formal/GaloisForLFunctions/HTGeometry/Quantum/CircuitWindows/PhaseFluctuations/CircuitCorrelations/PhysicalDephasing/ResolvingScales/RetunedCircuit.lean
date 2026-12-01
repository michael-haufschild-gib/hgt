import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets

/-! # Exact simulation overhead for moving selected energies -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation
open private replace_eigenphase_linear from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
noncomputable section
private abbrev Config (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Config K) (Config K) ℂ

private theorem replace_on {K b : ℕ} (hK : 2≤K) (V : unitary (Reg K)) {ε : ℝ}
    (S : Finset (Config K)) (p q : Config K → ℂ) (hp : ∀ i, ‖p i‖=1) (hq : ∀ i, ‖q i‖=1)
    (hagree : ∀ i∉S, q i=p i) (hfit : HasProjectiveCircuitApproximation K ε b (inBasis V (diagonal p))) :
    HasProjectiveCircuitApproximation K ε (S.card*(35*2^K)+b) (inBasis V (diagonal q)) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    have he : q=p := funext fun i => hagree i (notMem_empty i)
    simpa only [he,card_empty,zero_mul,zero_add] using hfit
  | @insert i S hi ih =>
    let f := Function.update q i (p i)
    have hf j : ‖f j‖=1 := by
      by_cases hj : j=i
      · subst j; simpa only [f,Function.update_self] using hp i
      · simpa only [f,Function.update_of_ne hj] using hq j
    have ha j (hj : j∉S) : f j=p j := by
      by_cases he : j=i
      · subst j; exact Function.update_self ..
      · rw [show f j=q j from Function.update_of_ne he ..]
        exact hagree j (fun h => (mem_insert.mp h).elim he hj)
    have h := replace_eigenphase_linear hK V hf hq i (fun j hj => (Function.update_of_ne hj ..).symm)
      (ih f hf ha)
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul]
    rw [show S.card*(35*2^K)+35*2^K+b=35*2^K+(S.card*(35*2^K)+b) by omega]
    exact h

/-- A real spectral assignment in the specified basis is Hermitian. -/
def fromLevels {K : ℕ} (V : unitary (Reg K)) (F : Config K → ℝ) : selfAdjoint (Reg K) :=
  ⟨inBasis V (diagonal fun i => (F i:ℂ)), by
    change star (inBasis V (diagonal fun i => (F i:ℂ)))=_
    rw [inBasis_star]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · simp [h,Ne.symm h]⟩

/-- A simulated physical date remains available at the same error after
retuning r energy levels. Each altered eigenline costs at most 35·2ᴷ
gates, independently of the size of the energy shift or elapsed time. -/
theorem retuned_date {K b : ℕ} (hK : 2≤K) (H : selfAdjoint (Reg K))
    (S : Finset (Config K)) (F : Config K → ℝ) (hagree : ∀ i∉S, F i=H.2.isHermitian.eigenvalues i)
    (t ε : ℝ) (hf : HasProjectiveCircuitApproximation K ε b (unitaryEvolution H.val t)) :
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    HasProjectiveCircuitApproximation K ε (S.card*(35*2^K)+b) (unitaryEvolution (fromLevels V F).val t) := by
  intro V
  let p (a : ℝ) := Complex.exp (-(Complex.I*((t:ℂ)*(a:ℂ))))
  have hp (a : ℝ) : ‖p a‖=1 := by simp [p,Complex.norm_exp]
  rw [unitaryEvolution_spectral H.2.isHermitian] at hf
  change HasProjectiveCircuitApproximation K ε _ (unitaryEvolution (V.val*diagonal (fun i => (F i:ℂ))*star V.val) t)
  rw [unitaryEvolution_conj_diagonal _ V.2]
  exact replace_on hK V S (fun i => p (H.2.isHermitian.eigenvalues i)) (fun i => p (F i))
    (fun i => hp _) (fun i => hp _) (fun i hi => congrArg p (hagree i hi)) hf

#print axioms retuned_date
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
