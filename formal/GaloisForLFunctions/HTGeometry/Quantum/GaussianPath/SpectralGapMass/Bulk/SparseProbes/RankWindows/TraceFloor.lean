import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ExactTail
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis

/-! # Rank forced by a small relative trace at a physical circuit fit -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- A good eigenphase contributes at least 1−e²/2 to the real trace.
Even a discarded eigenphase contributes at least −1. -/
private theorem tail_trace (p : I→ℂ) (hp : ∀ i, ‖p i‖=1) (e : ℝ) :
    let S := univ.filter fun i => e < ‖1-p i‖
    Fintype.card I*(1-e^2/2)-(S.card:ℝ)*(2-e^2/2) ≤ (∑ i, p i).re := by
  classical
  intro S
  have hpt (i : I) : (1-e^2/2)-(if i∈S then 2-e^2/2 else 0) ≤ (p i).re := by
    by_cases hi : i∈S
    · rw [if_pos hi]
      have h := Complex.abs_re_le_norm (p i)
      rw [hp] at h
      linarith only [(abs_le.mp h).1]
    · rw [if_neg hi,sub_zero]
      have h : ‖1-p i‖≤e := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,←Complex.sq_norm,hp] at hh
      simp only [one_mul,Complex.conj_re,one_pow] at hh
      linarith only [hh]
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => hpt i)
  rw [Complex.re_sum]
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,univ_inter,mul_sub] using h

/-- The lower bound uses the rank of the chosen correction, even if it
mixes every spectral direction and depends on the observation date. -/
theorem rank_trace [Nonempty I] (U : unitary (Mat I)) (R : Mat I) {e : ℝ} (he : 0≤e) (he₂ : e≤2)
    (hfit : ‖(1-U.val)-R‖≤e) :
    Fintype.card I*(1-e^2/2)-(R.rank:ℝ)*(2-e^2/2) ≤ ‖U.val.trace‖ := by
  obtain ⟨V,p,hp,hV⟩ := SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis U
  have hu : V.val*diagonal p*star V.val=U.val := by
    rw [←hV]
    simp only [mul_assoc,←mul_assoc V.val (star V.val),V.2.2,one_mul,mul_one]
  have ht : (∑ i, p i)=U.val.trace := by rw [←Matrix.trace_diagonal,←hV,Matrix.trace_mul_cycle,V.2.2,one_mul]
  have hcard := (corrected_diagonal_iff V p R.rank he).mp ⟨R,le_rfl,by rwa [hu]⟩
  have hweight : 0≤2-e^2/2 := by linarith only [pow_le_pow_left₀ he he₂ 2]
  have h := (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hcard) hweight)
    ((Fintype.card I:ℝ)*(1-e^2/2))).trans (tail_trace p hp e)
  rw [ht] at h
  exact h.trans (Complex.re_le_norm _)

#print axioms rank_trace
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
