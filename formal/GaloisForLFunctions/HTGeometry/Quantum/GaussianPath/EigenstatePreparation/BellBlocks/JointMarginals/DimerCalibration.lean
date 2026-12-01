import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.ScaledBoxes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.BellInverse
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.CalibratedProbes

/-! # Physical commutator scales for all three components of a guarded spin -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section
variable {n : ℕ}

def spin (v : Fin (n+2)) (a : Fin 3) : Reg (n+2) := finitePauliMatrix (onsiteWord v a)

private theorem supported_bond (e : Fin (n+1)) (a : Fin 3) :
    IsSiteSupported ({e.castSucc,e.succ} : Finset _) (finitePauliMatrix (couplingWord e (a,a))) := by
  apply finitePauliMatrix_isSiteSupported_of_eq_none
  intro v hv
  have h : v≠e.castSucc ∧ v≠e.succ := by simpa using hv
  simp [couplingWord,h.1,h.2]

theorem spin_supported (v : Fin (n+2)) (a : Fin 3) : IsSiteSupported {v} (spin v a) := by
  apply finitePauliMatrix_isSiteSupported_of_eq_none
  intro w hw
  simp only [mem_singleton] at hw
  simp [onsiteWord,hw]

/-- The same box supplies all three probes with the same frequency scale
and the same relative replacement error. -/
theorem guarded_probes (u : PathShell n) (e : Fin (n+1)) {s δ : ℝ} (hs : 0 < s)
    (he : ‖dimerModel u e-pathHamiltonian u‖≤δ) (a : Fin 3) :
    probeAt ((s:ℂ) • pathHamiltonian u) (spin e.castSucc a) s δ := by
  let S : Finset (Fin (n+2)) := {e.castSucc,e.succ}
  let R := pathHamiltonianOnSites Sᶜ u
  let T (b : Fin 3) := finitePauliMatrix (couplingWord e (b,b))
  let C := spin e.castSucc a
  have hR := pathHamiltonianOnSites_isSiteSupported Sᶜ u
  have hRT b : Commute R (T b) :=
    commute_of_isSiteSupported_disjoint disjoint_compl_left hR (supported_bond e b)
  have hRC : Commute R C := commute_of_isSiteSupported_disjoint disjoint_compl_left hR
    ((spin_supported e.castSucc a).mono (by simp [S]))
  obtain ⟨hab,hsame,hanti⟩ := dimer_pauli_relations e
  have hsign : (Commute C (T 0) ∧ C*T 2= -(T 2*C)) ∨ (C*T 0= -(T 0*C) ∧ Commute C (T 2)) ∨
      (C*T 0= -(T 0*C) ∧ C*T 2= -(T 2*C)) := by
    by_cases ha : a=0
    · exact Or.inl ⟨by simpa only [C,T,spin,ha] using hsame a,hanti a 2 (by omega)⟩
    by_cases hb : a=2
    · exact Or.inr (Or.inl ⟨hanti a 0 ha,by simpa only [C,T,spin,hb] using hsame a⟩)
    exact Or.inr (Or.inr ⟨hanti a 0 ha,hanti a 2 hb⟩)
  have hn b : ‖T b‖≤1 := (norm_finitePauliMatrix _).le
  obtain ⟨L,q,hq,hnL,hRL,hL⟩ := bell_inverse R (T 0) (T 2) C hab (hRT 0) (hRT 2) hRC
    (finitePauliMatrix_mul_self _) (finitePauliMatrix_mul_self _) (hn 0) (hn 2) (norm_finitePauliMatrix _).le hsign
  exact calibrate_probe _ R _ C L hs q hq hnL (norm_finitePauliMatrix _).le
    (by linarith only [norm_add_le (T 0) (T 2+T 2),norm_add_le (T 2) (T 2),hn 0,hn 2])
    hRC hRL hL he

#print axioms guarded_probes
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
