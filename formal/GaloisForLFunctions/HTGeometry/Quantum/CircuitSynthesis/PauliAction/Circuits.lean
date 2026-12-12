import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Local
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Simulation

/-! # From arbitrary two-qubit circuits to action

Charge each lifted gate its operator distance from the identity.
The total charge controls normalized Pauli action even if the
number of gates has no bound. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open Real
variable {K : ℕ} {r A ε : ℝ} {X : Reg K}

def factors (C : TwoQubitCircuit K) : List (unitary (Reg K)) :=
  (List.ofFn fun i => C.architecture.gateLift i (C.gates i)).reverse

def effort (C : TwoQubitCircuit K) : ℝ :=
  ((factors C).map fun U => ‖U.val-1‖).sum

theorem effort_bound (C : TwoQubitCircuit K) : effort C ≤ 2*(C.gateCount:ℝ) := by
  have h (l : List (unitary (Reg K))) : (l.map fun U => ‖U.val-1‖).sum ≤ 2*(l.length:ℝ) := by
    induction l with
    | nil => simp
    | cons U l ih =>
      have hu := norm_sub_le U.val 1
      rw [CStarRing.norm_of_mem_unitary U.2,norm_one] at hu
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith only [hu,ih]
  simpa only [effort,factors,List.length_reverse,List.length_ofFn] using h (factors C)

private theorem word_drive (l : List (unitary (Reg K)))
    (hl : ∀ U ∈ l, ∃ c : ℝ, Drive r U.val c ∧ c ≤ 8*π*‖U.val-1‖*r^2) :
    ∃ c : ℝ, Drive r l.prod.val c ∧ c ≤ 8*π*(l.map fun U => ‖U.val-1‖).sum*r^2 := by
  induction l with
  | nil => exact ⟨0,Drive.one r K,by simp⟩
  | cons U l ih =>
    obtain ⟨a,ha,ha'⟩ := hl U List.mem_cons_self
    obtain ⟨b,hb,hb'⟩ := ih (fun V hv => hl V (List.mem_cons_of_mem _ hv))
    refine ⟨a+b,ha.mul hb,?_⟩
    rw [List.map_cons,List.sum_cons,mul_add,add_mul]
    exact add_le_add ha' hb'

theorem circuit_drive (hr : 1 ≤ r) (C : TwoQubitCircuit K) :
    ∃ c : ℝ, Drive r C.eval.val c ∧ c ≤ 8*π*effort C*r^2 := by
  apply word_drive (factors C)
  intro U hu
  rw [factors,List.mem_reverse,List.mem_ofFn] at hu
  obtain ⟨i,rfl⟩ := hu
  exact gate_drive hr _ _ (C.architecture.distinct i) (C.gates i)

theorem affordable_of_effort {C : TwoQubitCircuit K} {z : ℂ} (hz : ‖z‖=1)
    (hf : ‖X-z • C.eval.val‖ ≤ ε) (h : 8*π*effort C ≤ A) :
    Affordable X A ε := by
  intro η hη
  obtain ⟨a,ha,hb⟩ := circuit_drive (penalty_ge K) C
  exact ⟨_,a,z,ha,hb.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),hz,
    hf.trans (le_add_of_nonneg_right hη.le)⟩

theorem affordable_of_gates {s : ℕ} (h : HasProjectiveCircuitApproximation K ε s X) :
    Affordable X (16*π*s) ε := by
  obtain ⟨z,hz,C,hc,he⟩ := h
  apply affordable_of_effort hz he
  have hs : (C.gateCount:ℝ) ≤ s := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_left ((effort_bound C).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity : 0 ≤ 8*π)).trans_eq
  ring

#print axioms affordable_of_effort
#print axioms affordable_of_gates

end
end GaloisForLFunctions.HTGeometry.PauliAction
