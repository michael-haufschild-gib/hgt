import GaloisForLFunctions.HTGeometry.Quantum.DyadicCircuitCapture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.TranslatedSigns

/-! # Half-date circuit capture conditional on an arbitrary full-date event -/

open Set MeasureTheory Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
noncomputable section

private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
open private conditional_point_tube from GaloisForLFunctions.HTGeometry.Quantum.DyadicCircuitCapture

/-- A quarter-net suffices at error 3/20 since the resulting tube radius
is 2/5. A point tube contains at most one lift of any doubled phase. -/
private theorem root_capture {n d : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin n → Bool) ℂ) (s : ℕ) (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^d * volume.real (projectiveContinuousCircuitCaptureTarget e V s (3/20) ∩
      doubleSpectralPhase ⁻¹' F) ≤ ((atMostQuarterCircuitNet n s).card:ℝ)*volume.real F := by
  let N := atMostQuarterCircuitNet n s
  let A (W : N) := projectiveSpectralPointTube e V W.val.val (2/5) ∩ doubleSpectralPhase ⁻¹' F
  have hsub : projectiveContinuousCircuitCaptureTarget e V s (3/20) ∩ doubleSpectralPhase ⁻¹' F ⊆ ⋃ W, A W := by
    rintro θ ⟨hθ,hfull⟩
    obtain ⟨c,hc,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff e V s _ θ).mp hθ
    obtain ⟨W,hW,hd⟩ := atMostQuarterCircuitNet_cover C hC
    have hdist : ‖c • C.eval.val-c • W.val‖ ≤ 1/4 := by
      rw [←smul_sub,norm_smul,hc,one_mul]
      simpa only [dist_eq_norm] using hd
    refine mem_iUnion.mpr ⟨⟨W,hW⟩,(mem_projectiveSpectralPointTube_iff e V _ _ θ).mpr ⟨c,hc,?_⟩,hfull⟩
    linarith only [hfit,hdist,norm_sub_le_norm_sub_add_norm_sub
      (projectiveSpectralMatrix e V θ) (c • C.eval.val) (c • W.val)]
  calc
    _ ≤ (2:ℝ)^d*∑ W, volume.real (A W) := mul_le_mul_of_nonneg_left
      ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le A)) (by positivity)
    _ = ∑ W, (2:ℝ)^d*volume.real (A W) := Finset.mul_sum ..
    _ ≤ ∑ _W : N, volume.real F := Finset.sum_le_sum fun W _ => conditional_point_tube e V W.val.val F hF
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,N]

/-- Translating the half-date merely translates the doubled conditioning
event by twice the displacement. Both translations preserve Haar measure. -/
private theorem shifted_root {n d : ℕ} (e : (Fin n → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin n → Bool) ℂ) (s : ℕ) (z : Tor d) (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^d * volume.real ((fun θ => θ+z) ⁻¹' projectiveContinuousCircuitCaptureTarget e V s (3/20) ∩
      doubleSpectralPhase ⁻¹' F) ≤ ((atMostQuarterCircuitNet n s).card:ℝ)*volume.real F := by
  let F' := (fun u : Tor d => u + -doubleSpectralPhase z) ⁻¹' F
  have hp := measurePreserving_add_right (volume : Measure (Tor d)) (-doubleSpectralPhase z)
  have hF' : MeasurableSet F' := hF.preimage hp.measurable
  let A := projectiveContinuousCircuitCaptureTarget e V s (3/20)
  have hA := (isClosed_projectiveContinuousCircuitCaptureTarget e V s (3/20)).measurableSet
  have hdouble : Measurable (doubleSpectralPhase (d:=d)) :=
    (continuous_id.const_smul (2:ℤ)).measurable
  have hpre : (fun θ => θ+z) ⁻¹' (A ∩ doubleSpectralPhase ⁻¹' F') =
      (fun θ => θ+z) ⁻¹' A ∩ doubleSpectralPhase ⁻¹' F := by
    ext θ
    change (_ ∧ doubleSpectralPhase (θ+z)+ -doubleSpectralPhase z ∈ F) ↔ _
    rw [show doubleSpectralPhase (θ+z)=doubleSpectralPhase θ+doubleSpectralPhase z
      from smul_add ..,add_neg_cancel_right]
    rfl
  have hmass := (measurePreserving_add_right (volume : Measure (Tor d)) z).measureReal_preimage
    (hA.inter (hF'.preimage hdouble)).nullMeasurableSet
  change volume.real ((fun θ => θ+z) ⁻¹' (A ∩ doubleSpectralPhase ⁻¹' F')) = _ at hmass
  rw [hpre] at hmass
  calc
    _ = (2:ℝ)^d * volume.real (A ∩ doubleSpectralPhase ⁻¹' F') := congrArg ((2:ℝ)^d*·) hmass
    _ ≤ _ * volume.real F' := root_capture e V s F' hF'
    _ = _ := by rw [show volume.real F' = volume.real F from hp.measureReal_preimage hF.nullMeasurableSet]

/-- Even after revealing an arbitrary full-date event, the fraction of
half-date lifts affordable on a grid of shifts costs only its cardinality
times the fraction allowed by the full near-Hilbert gate net. -/
theorem conditional_half_grid {n d : ℕ} {ι : Type*} [Fintype ι] (hn : 64≤n)
    (e : (Fin n → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin n → Bool) ℂ)
    (z : ι → Tor d) (F : Set (Tor d)) (hF : MeasurableSet F) :
    (2:ℝ)^(31*(2^n/64)) * volume.real ((⋃ j, (fun θ => θ+z j) ⁻¹'
      projectiveContinuousCircuitCaptureTarget e V (nearHilbertContinuousCircuitBudget n) (3/20)) ∩
      doubleSpectralPhase ⁻¹' F) ≤ (Fintype.card ι:ℝ)*volume.real F := by
  let P := nearHilbertContinuousCircuitBudget n
  let N := (atMostQuarterCircuitNet n P).card
  let A j := (fun θ => θ+z j) ⁻¹' projectiveContinuousCircuitCaptureTarget e V P (3/20) ∩
    doubleSpectralPhase ⁻¹' F
  let p := (2:ℝ)^(31*(2^n/64))
  have hnet : p*(N:ℝ) ≤ (2:ℝ)^d := by
    dsimp only [p,N,P]
    exact_mod_cast nearHilbert_net_sign_fraction hn e
  have hpoint (j : ι) : p*volume.real (A j) ≤ volume.real F := by
    apply le_of_mul_le_mul_left (a:=(2:ℝ)^d) _ (by positivity)
    calc
      _ = p*((2:ℝ)^d*volume.real (A j)) := mul_left_comm ..
      _ ≤ p*((N:ℝ)*volume.real F) := mul_le_mul_of_nonneg_left (shifted_root e V P (z j) F hF)
        (by dsimp only [p]; positivity)
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hnet measureReal_nonneg
  rw [iUnion_inter]
  calc
    _ ≤ p*∑ j, volume.real (A j) := mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le A)
      (by dsimp only [p]; positivity)
    _ = ∑ j, p*volume.real (A j) := Finset.mul_sum ..
    _ ≤ ∑ _j : ι, volume.real F := Finset.sum_le_sum fun j _ => hpoint j
    _ = _ := by simp

#print axioms conditional_half_grid
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
