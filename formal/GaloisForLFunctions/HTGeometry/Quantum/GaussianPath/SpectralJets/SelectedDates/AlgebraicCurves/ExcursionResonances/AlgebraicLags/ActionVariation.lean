import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.SeparatingEnds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PolynomialTime

/-! # Variation of the phase actions along an algebraic lag branch -/

open Set MeasureTheory Finset Metric Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open private ratio_forces_row from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.RatioRigidity
noncomputable section

private theorem rational_reading {k : ℕ} (w : Levels k → ℤ)
    (x : Fin (Fintype.card (ChainLabel (k+3))) → ℚ) :
    IsAlgebraic ℚ (rowValue w (fun j => (x j:ℝ))) := by
  let S := algebraicClosure ℚ ℝ
  apply mem_algebraicClosure_iff.mp
  unfold rowValue reading
  apply S.sum_mem
  intro i _
  apply S.mul_mem (S.intCast_mem _)
  let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
  exact mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff ι ι.injective).mp
    (AlgebraicTimes.rational_pauli_energy (k+3) x i))

/-- An algebraic lag takes algebraic values at rational parameters. A
constant action would separately fix the spectral ratio and the product
of the lag with its numerator, making the closing gap times lag algebraic. -/
theorem lag_action_varies {k : ℕ} (a w : Levels k → ℤ) (ha : ∑ i, a i=0)
    (hw : ∑ i, w i=0) (hne : w≠0) (κ : ℝ) (hκ : Transcendental ℚ κ)
    (f : Couplings k → ℝ) (x : Couplings k) (r : ℝ) (hr : 0<r)
    (hs : ball x r ⊆ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)))
    (hd : ∀ y∈ball x r, rowValue a y≠0) (hf : ContinuousOn f (ball x r))
    (halg : ∀ v : Fin (Fintype.card (ChainLabel (k+3))) → ℚ,
      (fun i => (v i:ℝ)) ∈ ball x r → IsAlgebraic ℚ (f fun i => (v i:ℝ)))
    (ht : Transcendental ℚ (rowValue a x*f x)) :
    ∃ y∈ball x r, (κ/rowValue a x-f x)*rowValue w x ≠ (κ/rowValue a y-f y)*rowValue w y := by
  let U := ball x r
  let Q (v : Fin (Fintype.card (ChainLabel (k+3))) → ℚ) := fun i => (v i:ℝ)
  have hQ : Dense (range Q) := (show DenseRange Q from DenseRange.piMap fun _ => Rat.denseRange_cast)
  let A (y : Couplings k) := rowValue w y/rowValue a y
  let B (y : Couplings k) := rowValue w y*f y
  have hc (m : Levels k → ℤ) : ContinuousOn (rowValue m) U :=
    fun y hy => (row_analytic m (hs hy)).continuousAt.continuousWithinAt
  have hA : ContinuousOn A U := (hc w).div (hc a) hd
  have hB : ContinuousOn B U := (hc w).mul hf
  have hx : x∈U := mem_ball_self hr
  obtain ⟨z,⟨v,rfl⟩,hv⟩ := hQ.exists_mem_open isOpen_ball ⟨x,hx⟩
  let S := algebraicClosure ℚ ℝ
  have alg (v') (h : Q v'∈U) : IsAlgebraic ℚ (A (Q v')) ∧ IsAlgebraic ℚ (B (Q v')) :=
    ⟨mem_algebraicClosure_iff.mp (S.div_mem (mem_algebraicClosure_iff.mpr (rational_reading w v'))
      (mem_algebraicClosure_iff.mpr (rational_reading a v'))),
     mem_algebraicClosure_iff.mp (S.mul_mem (mem_algebraicClosure_iff.mpr (rational_reading w v'))
      (mem_algebraicClosure_iff.mpr (halg v' h)))⟩
  by_contra! he
  have mix (y) (hy : y∈U) : κ*A y-B y=κ*A x-B x := by
    dsimp only [A,B]
    linear_combination (norm := ring) -(he y hy)
  have H (y) (hy : y∈range Q∩U) : A y=A (Q v) ∧ B y=B (Q v) := by
    obtain ⟨⟨v',rfl⟩,hy'⟩ := hy
    apply (two_ratio_eq_iff hκ (alg v' hy').1 (alg v' hy').2 (alg v hv).1 (alg v hv).2 0 1 one_ne_zero).mp
    simpa only [Int.cast_zero,zero_add,Int.cast_one,one_mul] using (mix _ hy').trans (mix _ hv).symm
  have hcl : U⊆closure (range Q∩U) := by
    intro u hu
    apply _root_.mem_closure_iff.mpr
    intro V hV huv
    obtain ⟨z,hz,hz'⟩ := hQ.exists_mem_open (hV.inter isOpen_ball) ⟨u,huv,hu⟩
    exact ⟨z,hz'.1,hz,hz'.2⟩
  have hratio : EqOn A (fun _ => A (Q v)) U := Set.EqOn.of_subset_closure
    (fun z hz => (H z hz).1) hA continuousOn_const inter_subset_right hcl
  have hprod : EqOn B (fun _ => B (Q v)) U := Set.EqOn.of_subset_closure
    (fun z hz => (H z hz).2) hB continuousOn_const inter_subset_right hcl
  have hnon : A (Q v)≠0 := by
    intro hzero
    have hrow := ratio_forces_row (chainPauliFin _) (chainPauliFin_isHermitian (k+3))
      (chainPauliFin_spectrumEscapesRealRelations k) (fun i => (w i:ℝ)) (fun i => (a i:ℝ))
      (by exact_mod_cast hw) (by exact_mod_cast ha) isOpen_ball ⟨x,hx⟩ hs 0 hd
      (fun y hy => (hratio hy).trans hzero)
    apply hne
    funext j
    exact_mod_cast (show (w j:ℝ)=0 by simpa only [zero_mul] using hrow j)
  apply ht
  have hrepr : rowValue a x*f x=B (Q v)/A (Q v) := by
    apply (eq_div_iff hnon).mpr
    rw [←show A x=A (Q v) from hratio hx,←show B x=B (Q v) from hprod hx]
    dsimp only [A,B]
    field_simp [hd x hx]
  rw [hrepr]
  exact mem_algebraicClosure_iff.mp (S.div_mem (mem_algebraicClosure_iff.mpr (alg v hv).2)
    (mem_algebraicClosure_iff.mpr (alg v hv).1))

#print axioms lag_action_varies
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
