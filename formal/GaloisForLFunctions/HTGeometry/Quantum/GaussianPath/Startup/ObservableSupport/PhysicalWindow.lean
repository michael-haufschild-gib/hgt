import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.ObservableSupport.IncidentBound
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.ObservableSupport.SpectralExchange
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathMicroscopicCircuitOrder

/-! # Extensive measurement support at the first extensive circuit cost -/
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
noncomputable section

private theorem prefix_bound {n : ℕ} (u : PathShell n) {b B : ℝ} (hb : 0 ≤ b)
    (hm : ‖u‖^2 ≤ b*(n+2:ℕ)) (t : ℝ) (ht : ((n+2:ℕ):ℝ)*|t| ≤ B)
    (S : Finset (Fin (n+2))) (A : Register (n+2)) (hA : IsSiteSupported S A) :
    let U := unitaryEvolution (pathHamiltonian u) t
    ((n+2:ℕ):ℝ)*‖U*A-A*U‖^2 ≤ (84*b*B^2)*S.card*‖A‖^2 := by
  intro U
  let N : ℝ := (n+2:ℕ)
  have hN : 0≤N := by dsimp [N]; positivity
  have htime := pow_le_pow_left₀ (mul_nonneg hN (abs_nonneg t)) ht 2
  have hz : N*t^2*‖u‖^2 ≤ b*B^2 := calc
    _ ≤ N*t^2*(b*N) := mul_le_mul_of_nonneg_left hm (mul_nonneg hN (sq_nonneg _))
    _ = b*(N*|t|)^2 := by rw [mul_pow,sq_abs]; ring
    _ ≤ b*B^2 := mul_le_mul_of_nonneg_left htime hb
  have hh := mul_le_mul_of_nonneg_left (incident_motion u t S A hA) hN
  calc
    _ ≤ N*(84*t^2*‖u‖^2*S.card*‖A‖^2) := hh
    _ = (84*(N*t^2*‖u‖^2))*S.card*‖A‖^2 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 84)).trans_eq (by ring))
        (Nat.cast_nonneg _)) (sq_nonneg _)

/-- At half the spectral diameter period one Hermitian observable attains
contrast two. Every observable with fixed positive relative contrast
needs extensive site support across the inverse-bandwidth cost window. -/
theorem gaussian_observable_support_window :
    ∃ a B W c b : ℝ, ∃ J : ℕ, 0<a ∧ 0<W ∧ 0<c ∧ 0<b ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
        let u := pathPauliDisorderShell ω n
        let N : ℝ := n+2
        let U := unitaryEvolution (pathHamiltonian u)
        ∃ t : ℝ, a≤N*t ∧ N*t≤B ∧
          (∃ A : Register (n+2), A.IsHermitian ∧ A≠0 ∧ ‖U t*A-A*U t‖=2*‖A‖) ∧
          ∀ τ : ℝ, N*|t-τ| ≤ W →
            (∀ S : Finset (Fin (n+2)), ∀ A : Register (n+2), IsSiteSupported S A →
              N*‖U τ*A-A*U τ‖^2 ≤ b*S.card*‖A‖^2) ∧
            (∃ z : ℂ, ‖z‖=1 ∧ ∃ C : TwoQubitCircuit (n+2), C.gateCount ≤ J*(n+2) ∧
              ‖U τ-z • C.eval.val‖ ≤ 1/10) ∧
            (∀ (C : TwoQubitCircuit (n+2)) (z : ℂ), ‖U τ-z • C.eval.val‖ ≤ 1/10 →
              c*N ≤ C.gateCount) := by
  obtain ⟨a,B,W,c,J,ha,hB,hW,hc,hcost⟩ := gaussian_path_inverse_bandwidth_circuit_order
  obtain ⟨_,b,_,hb,hmass⟩ := gaussian_path_eventual_coefficient_mass
  refine ⟨a,B,W,c,84*b*(B+W)^2,J,ha,hW,hc,by positivity,?_⟩
  filter_upwards [hcost,hmass] with ω hω hm
  filter_upwards [hω,hm] with n hn hM
  intro u N U
  obtain ⟨i,j,_,hl,hu,hw⟩ := hn
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  let t := Real.pi/(E i-E j)
  change a ≤ N*t at hl
  change N*t ≤ B at hu
  have hN : 0<N := by dsimp [N]; positivity
  have ht : 0<t := pos_of_mul_pos_right (ha.trans_le hl) hN.le
  have hgap : E i≠E j := by
    intro he
    simp only [t,he,sub_self,div_zero,lt_self_iff_false] at ht
  refine ⟨t,hl,hu,half_gap_exchange (isSelfAdjoint_pathHamiltonian u).isHermitian i j hgap,?_⟩
  intro τ hτ
  refine ⟨?_,hw τ hτ⟩
  have hh : |τ| ≤ |t|+|t-τ| := by simpa only [sub_zero,abs_sub_comm t τ,add_comm] using abs_sub_le τ t 0
  have hh' := mul_le_mul_of_nonneg_left hh hN.le
  rw [mul_add,abs_of_pos ht] at hh'
  have ht' : ((n+2:ℕ):ℝ)*|τ| ≤ B+W := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,N] using hh'.trans (add_le_add hu hτ)
  simpa only [Nat.cast_add,Nat.cast_ofNat,N] using prefix_bound u hb.le hM.2 τ ht'

#print axioms gaussian_observable_support_window
end
end GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
