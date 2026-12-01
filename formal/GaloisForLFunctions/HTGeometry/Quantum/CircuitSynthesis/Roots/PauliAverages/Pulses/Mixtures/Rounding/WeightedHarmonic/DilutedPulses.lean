import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.Generator
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.AnchoredHull

/-! # An ancilla-free pulse for a weighted mean of circuit generators -/

open Matrix Finset Set NormedSpace Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
open private mean_mem from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where
variable {X : Type*} [Fintype X] {K s : ℕ}

theorem mean_real_smul (c : ℝ) (A : X → Reg K) :
    matrixMean (fun x => c • A x)=c • matrixMean A := by
  simp only [matrixMean,←Finset.smul_sum]
  exact smul_comm ..

private theorem traceSkew_norm (C : TwoQubitCircuit K) : ‖traceSkew C.eval.val‖≤2 := by
  have h := _root_.RHTower.norm_trace_le_card_mul_l2OpNorm C.eval.val
  simp only [CStarRing.norm_coe_unitary,mul_one,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] at h
  have ht : ‖tracePhase C.eval.val‖≤1 := by
    rw [tracePhase,norm_div,norm_pow,Complex.norm_ofNat,div_le_one (by positivity)]
    exact h
  change ‖conj (tracePhase C.eval.val) • C.eval.val-tracePhase C.eval.val • star C.eval.val‖≤2
  apply (norm_sub_le _ _).trans
  simp only [norm_smul,Complex.norm_conj,norm_star,CStarRing.norm_coe_unitary,mul_one]
  change ‖tracePhase C.eval.val‖+‖tracePhase C.eval.val‖≤2
  linarith only [ht]

/-- The convex hull of available pulse generators includes every
weighted mean with individual weights in the unit interval. Unused
mass is assigned to the identity circuit, whose generator vanishes. -/
theorem diluted_pulse {X : Type} [Fintype X] [Nonempty X] (hK : 2≤K)
    (C : X → TwoQubitCircuit K) (hc : ∀ x, (C x).gateCount ≤ s) (w : X → ℝ)
    (hw : ∀ x, 0≤w x ∧ w x≤1) {δ : ℝ} (hδ : 0<δ) (m : ℕ) (hm : 0 < m) :
    let A := matrixMean (fun x => w x • traceSkew (C x).eval.val)
    HasProjectiveCircuitApproximation K (δ+30/(m:ℝ)) (4*(K+1)*m^3*(s+2*K+1)) (exp A) := by
  intro A
  let S : Set (Reg K) := {v | ∃ D : TwoQubitCircuit K, D.gateCount ≤ s ∧
    v=(1/2:ℝ) • traceSkew D.eval.val}
  have hs (v) (hv : v∈S) : ‖v‖≤1 := by
    obtain ⟨D,_,rfl⟩ := hv
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith only [traceSkew_norm D]
  have h0 : (0:Reg K)∈S := by
    obtain ⟨z,hz,D,hD,he⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp (one_mem_phaseCircuitMatrixImageAtMost K s)
    have hz' := traceSkew_phase hz D.eval.val
    rw [←he] at hz'
    have hzero : traceSkew (1:Reg K)=0 := by
      simp [traceSkew,Matrix.trace_one]
    exact ⟨D,hD,by rw [←hz',hzero,smul_zero]⟩
  let Z x := (1/2:ℝ) • traceSkew (C x).eval.val
  have hZ x : Z x∈S := ⟨C x,hc x,rfl⟩
  have hA : (1/2:ℝ) • A∈convexHull ℝ S := by
    change (1/2:ℝ) • matrixMean _∈_
    rw [←mean_real_smul]
    apply convexHull_min (Set.Subset.rfl : convexHull ℝ S ⊆ convexHull ℝ S)
      (convex_convexHull ℝ S) (mean_mem _ (convexHull ℝ S) ?_)
    intro x
    rw [smul_comm]
    have hh := (convex_convexHull ℝ S) (subset_convexHull ℝ S (hZ x)) (subset_convexHull ℝ S h0)
      (hw x).1 (sub_nonneg.mpr (hw x).2) (show w x+(1-w x)=1 by ring)
    simpa only [smul_zero,add_zero] using hh
  obtain ⟨Y,hY,hn,f,hf,he⟩ := uniform_hull hs hA (half_pos hδ)
  letI : Fintype Y := hY
  letI : Nonempty Y := hn
  choose D hD hd using hf
  let B := matrixMean (fun y => traceSkew (D y).eval.val)
  have hnear : ‖B-A‖≤δ := by
    change ‖matrixMean f-(1/2:ℝ) • A‖<δ/2 at he
    rw [funext hd,mean_real_smul,←smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at he
    change (1/2:ℝ)*‖B-A‖<δ/2 at he
    linarith only [he]
  have hA' : A∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => skewAdjoint.smul_mem _ (traceSkew_mem _)))
  have hB' : B∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun y _ => traceSkew_mem _))
  have hdist := exp_skewAdjoint_sub_exp_skewAdjoint_norm_le B A hB' hA' 1
  simp only [one_smul,abs_one,one_mul] at hdist
  obtain ⟨z,hz,D',hc',hfit⟩ := physical_mixture hK D hD m hm zero_le_one le_rfl
  rw [one_smul] at hfit
  refine ⟨z,hz,D',hc',?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (exp B) _).trans
  rw [norm_sub_rev (exp A) (exp B)]
  exact add_le_add (hdist.trans hnear) hfit

#print axioms diluted_pulse
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
