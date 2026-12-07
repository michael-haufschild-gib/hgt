import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.SpinRelations
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitDeletionBound
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich

/-! # Gate count and the return of single-site observables

A circuit commutes with every observable on a qubit it does not touch. If
U is within ε of a circuit of s gates, each Pauli on the other qubits
commutes with U up to 2ε, so its normalized overlap with its conjugate by
U is at least 1 - 2ε². Summed over all sites and axes, the overlap deficit
of U is at most 12 s + 6 ε² N. No net of circuits enters. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section

section Overlap
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Normalized overlap of an observable with its conjugate by U. -/
def returnOverlap (U P : Matrix d d ℂ) : ℝ := (trace (star U*P*U*P)).re/Fintype.card d

/-- For a Hermitian involution P the squared Hilbert–Schmidt size of the
commutator with a unitary is twice the dimension minus twice the overlap. -/
theorem frobSq_commutator {U P : Matrix d d ℂ} (hU : U ∈ unitary (Matrix d d ℂ))
    (hP : P.IsHermitian) (hsq : P*P=1) :
    frobSq (U*P-P*U)=2*Fintype.card d-2*(trace (star U*P*U*P)).re := by
  have hUU : star U*U=1 := (Unitary.mem_iff.mp hU).1
  have hPs : star P=P := hP
  have hprod : star (U*P-P*U)*(U*P-P*U)=1-P*(star U*P*U)-star U*P*U*P+1 := by
    rw [star_sub,star_mul,star_mul,hPs]
    calc
      (P*star U-star U*P)*(U*P-P*U) =
          P*(star U*U)*P-P*(star U*P*U)-star U*P*U*P+star U*(P*P)*U := by noncomm_ring
      _ = _ := by rw [hUU,hsq,mul_one,hsq,mul_one,hUU]
  have htr : trace (star (U*P-P*U)*(U*P-P*U)) =
      2*(Fintype.card d:ℂ)-2*trace (star U*P*U*P) := by
    rw [hprod,trace_add,trace_sub,trace_sub,trace_one,trace_mul_comm P]
    ring
  have h := congrArg Complex.re (ofReal_frobSq_eq_trace (U*P-P*U))
  rw [Complex.ofReal_re,htr] at h
  rw [h]
  simp

/-- The overlap lies in [-1,1]. -/
theorem abs_returnOverlap_le {U P : Matrix d d ℂ} (hU : U ∈ unitary (Matrix d d ℂ))
    (hP : P.IsHermitian) (hsq : P*P=1) : |returnOverlap U P| ≤ 1 := by
  have hPu : P ∈ unitary (Matrix d d ℂ) := by
    have hPs : star P=P := hP
    exact Unitary.mem_iff.mpr ⟨by rw [hPs,hsq],by rw [hPs,hsq]⟩
  have hW : star U*P*U*P ∈ unitary (Matrix d d ℂ) :=
    mul_mem (mul_mem (mul_mem (Unitary.star_mem hU) hPu) hU) hPu
  have hre : |(trace (star U*P*U*P)).re| ≤ Fintype.card d := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [trace]
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i, ‖diag (star U*P*U*P) i‖) ≤ ∑ _i : d, (1:ℝ) :=
        sum_le_sum fun i _ => entry_norm_bound_of_unitary hW i i
      _ = Fintype.card d := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold returnOverlap
  rw [abs_div,Nat.abs_cast]
  exact div_le_one_of_le₀ hre (Nat.cast_nonneg _)

/-- A small commutator in operator norm forces a small overlap deficit. -/
theorem one_sub_returnOverlap_le [Nonempty d] {U P : Matrix d d ℂ}
    (hU : U ∈ unitary (Matrix d d ℂ)) (hP : P.IsHermitian) (hsq : P*P=1) {δ : ℝ}
    (h : ‖U*P-P*U‖ ≤ δ) : 1-returnOverlap U P ≤ δ^2/2 := by
  have hc : (0:ℝ)<Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := frobSq_le_card_mul_opNorm_sq (U*P-P*U)
  rw [frobSq_commutator hU hP hsq] at h1
  have h2 : ‖U*P-P*U‖^2 ≤ δ^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  unfold returnOverlap
  rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [h1,h3]
end Overlap

variable {N : ℕ}

/-- Each Pauli on a qubit outside the support of a nearby circuit commutes
with U up to twice the error. -/
theorem commutator_le_of_approximation {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (h : HasProjectiveCircuitApproximation N ε s U) :
    ∃ S : Finset (Fin N), S.card ≤ 2*s ∧ ∀ v ∉ S, ∀ a, ‖U*spin v a-spin v a*U‖ ≤ 2*ε := by
  classical
  obtain ⟨z,_,C,hC,herr⟩ := h
  refine ⟨C.touchedSites,C.card_touchedSites_le.trans (by omega),?_⟩
  intro v hv a
  have hP : IsSiteSupported {v} (spin v a) :=
    finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun w hw => by
      simpa only [Finset.mem_singleton] using (show siteLabel v a w=none from
        if_neg (by simpa only [Finset.mem_singleton] using hw))
  have hd : Disjoint ({v} : Finset _) C.touchedSites := Finset.disjoint_singleton_left.mpr hv
  have hcomm := (commute_of_isSiteSupported_disjoint hd hP
    (C.isSiteSupported_touchedSites.complex_smul z)).eq
  have he : U*spin v a-spin v a*U =
      (U-z • (C.eval : SpinMatrix (Fin N)))*spin v a-spin v a*(U-z • (C.eval : SpinMatrix (Fin N))) := by
    rw [sub_mul,mul_sub,hcomm]
    abel
  have hn : ‖spin v a‖=1 := norm_finitePauliMatrix _
  rw [he]
  calc
    _ ≤ ‖(U-z • (C.eval : SpinMatrix (Fin N)))*spin v a‖+
        ‖spin v a*(U-z • (C.eval : SpinMatrix (Fin N)))‖ := norm_sub_le _ _
    _ ≤ ‖U-z • (C.eval : SpinMatrix (Fin N))‖*‖spin v a‖+
        ‖spin v a‖*‖U-z • (C.eval : SpinMatrix (Fin N))‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2*ε := by
      rw [hn]
      linarith only [herr]

/-- Total overlap deficit of the single-site Pauli matrices. -/
def overlapDeficit (U : SpinMatrix (Fin N)) : ℝ :=
  ∑ v : Fin N, ∑ a : Fin 3, (1-returnOverlap U (spin v a))

theorem spin_isHermitian (v : Fin N) (a : Fin 3) : (spin v a).IsHermitian :=
  finitePauliMatrix_isHermitian _

/-- Every term of the deficit lies in [0,2]. -/
theorem overlapDeficit_le {U : SpinMatrix (Fin N)} (hU : U ∈ unitary (SpinMatrix (Fin N))) :
    overlapDeficit U ≤ 6*N := by
  unfold overlapDeficit
  calc
    _ ≤ ∑ _v : Fin N, ∑ _a : Fin 3, (2:ℝ) := sum_le_sum fun v _ => sum_le_sum fun a _ => by
      have h := abs_le.mp (abs_returnOverlap_le hU (spin_isHermitian v a) (spin_sq v a))
      linarith only [h.1]
    _ = 6*N := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

/-- A unitary within ε of a circuit of s gates has overlap deficit at most
12 s + 6 ε² N: six for each touched qubit and 6 ε² for each of the others. -/
theorem overlapDeficit_le_of_approximation {ε : ℝ} {s : ℕ}
    {U : SpinMatrix (Fin N)} (hU : U ∈ unitary (SpinMatrix (Fin N)))
    (h : HasProjectiveCircuitApproximation N ε s U) : overlapDeficit U ≤ 12*s+6*ε^2*N := by
  classical
  obtain ⟨S,hS,hcomm⟩ := commutator_le_of_approximation h
  have hterm (v : Fin N) : ∑ a : Fin 3, (1-returnOverlap U (spin v a)) ≤
      (if v ∈ S then 6 else 0)+6*ε^2 := by
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      calc
        _ ≤ ∑ _a : Fin 3, (2:ℝ) := sum_le_sum fun a _ => by
          have h := abs_le.mp (abs_returnOverlap_le hU (spin_isHermitian v a) (spin_sq v a))
          linarith only [h.1]
        _ ≤ 6+6*ε^2 := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          push_cast
          linarith only [sq_nonneg ε]
    · rw [if_neg hv,zero_add]
      calc
        _ ≤ ∑ _a : Fin 3, 2*ε^2 := sum_le_sum fun a _ => by
          have h := one_sub_returnOverlap_le hU (spin_isHermitian v a) (spin_sq v a) (hcomm v hv a)
          linarith only [h]
        _ = 6*ε^2 := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          push_cast
          ring
  unfold overlapDeficit
  calc
    _ ≤ ∑ v : Fin N, ((if v ∈ S then (6:ℝ) else 0)+6*ε^2) := sum_le_sum fun v _ => hterm v
    _ = 6*S.card+6*ε^2*N := by
      rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ 12*s+6*ε^2*N := by
      have hc : (S.card:ℝ) ≤ 2*s := by exact_mod_cast hS
      linarith only [hc]

/-- Gate floor: an overlap deficit above 12 s + 6 ε² N excludes every
circuit of s gates at error ε. -/
theorem not_approximation_of_deficit {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) (h : 12*s+6*ε^2*N<overlapDeficit U) :
    ¬HasProjectiveCircuitApproximation N ε s U := fun hc =>
  (overlapDeficit_le_of_approximation hU hc).not_gt h

#print axioms commutator_le_of_approximation
#print axioms not_approximation_of_deficit
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns