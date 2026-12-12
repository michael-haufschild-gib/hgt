import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ControlCost.Threshold
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Circuits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # First visits at bounded action

A bounded-action visit set is closed, including a possible endpoint
only reached by taking limits of control words. Every scalar return
belongs to it. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open SharpOccupation
variable {K : ℕ} {A ε δ : ℝ} {H : selfAdjoint (Reg K)}

def times (H : selfAdjoint (Reg K)) (A ε : ℝ) : Set ℝ :=
  {t | Affordable (unitaryEvolution H.val t) A ε}

theorem times_mono {B : ℝ} (hAB : A ≤ B) : times H A ε ⊆ times H B ε := by
  intro t ht η hη
  obtain ⟨Y,a,z,hy,ha,hz,he⟩ := ht η hη
  exact ⟨Y,a,z,hy,ha.trans (mul_le_mul_of_nonneg_right hAB (sq_nonneg _)),hz,he⟩

theorem scalar_times (ha : 0 ≤ A) : visitSet H 0 ε ⊆ times H A ε := by
  apply subset_trans _ (times_mono (H:=H) (ε:=ε) ha)
  intro u hu
  change HasProjectiveCircuitApproximation K ε 0 (unitaryEvolution H.val u) at hu
  change Affordable (unitaryEvolution H.val u) 0 ε
  simpa only [Nat.cast_zero,mul_zero] using affordable_of_gates hu

theorem gate_times (hk : 2 ≤ K) (hs : 50*scale K ≤ K) (ha : 0 ≤ A)
    (hb : A ≤ threshold K) (hd : ε+1/2^(2*K) ≤ δ) :
    times H A ε ⊆ visitSet H (quota K) δ :=
  fun _ ht => threshold_simulation hk hs ha hb hd ht

theorem closed_times (H : selfAdjoint (Reg K)) (A ε : ℝ) : IsClosed (times H A ε) := by
  suffices h : closure (times H A ε) ⊆ times H A ε by
    rw [←subset_antisymm h subset_closure]
    exact isClosed_closure
  intro t ht η hη
  have hp : 0 < ‖H.val‖+1 := by positivity
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp ht (η/2/(‖H.val‖+1)) (by positivity)
  rw [Real.dist_eq,lt_div_iff₀ hp] at hd
  have he : ‖unitaryEvolution H.val t-unitaryEvolution H.val u‖ ≤ η/2 :=
    (norm_unitaryEvolution_time_sub_le H.2 t u).trans (by linarith only [hd,abs_nonneg (t-u)])
  obtain ⟨Y,a,z,hy,ha,hz,hu'⟩ := hu (η/2) (half_pos hη)
  refine ⟨Y,a,z,hy,ha,hz,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (unitaryEvolution H.val u) _).trans
  exact (add_le_add he hu').trans_eq (by ring)

def first (H : selfAdjoint (Reg K)) (A ε a : ℝ) : ℝ := sInf (Ici a ∩ times H A ε)

theorem least (H : selfAdjoint (Reg K)) (ha : 0 ≤ A) (hε : 0 < ε) (a : ℝ) :
    IsLeast {t | a ≤ t ∧ t ∈ times H A ε} (first H A ε a) := by
  have hv := (PrecisionReturns.firstVisit_isLeast H a 0 hε).1
  have hne : (Ici a ∩ times H A ε).Nonempty := ⟨_,hv.1,scalar_times ha hv.2⟩
  have hb : BddBelow (Ici a ∩ times H A ε) := ⟨a,fun _ hx => hx.1⟩
  exact ⟨(isClosed_Ici.inter (closed_times H A ε)).csInf_mem hne hb,fun _ ht => csInf_le hb ht⟩

def sampled (H : selfAdjoint (Reg K)) (A ε a : ℝ) (i : ℕ) : ℝ :=
  Nat.rec a (fun _ v => first H A ε (v+1)) i

#print axioms gate_times
#print axioms least

end
end GaloisForLFunctions.HTGeometry.PauliAction
