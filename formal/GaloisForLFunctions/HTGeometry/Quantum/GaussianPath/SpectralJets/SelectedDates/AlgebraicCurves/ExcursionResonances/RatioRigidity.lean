import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.RatioSeparation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliCoefficients
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.RealRelations

/-! # No constant mixed action for nonparallel resonance charges -/

open Set Matrix MeasureTheory Filter Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

/-- A locally constant mixture of two ratios with the closing turn as
coefficient forces both ratios to be constant. Rational parameter points
separate their algebraic values, and continuity fills the open region. -/
private theorem constant_ratios {X : Type*} [TopologicalSpace X] {D U : Set X} (hD : Dense D)
    (hU : IsOpen U) (hn : U.Nonempty) (f g : X → ℝ) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (ha : ∀ x∈D∩U, IsAlgebraic ℚ (f x) ∧ IsAlgebraic ℚ (g x))
    (q l : ℤ) (hl : l≠0) (c : ℝ)
    (hc : ∀ x∈U, ((q:ℝ)+SharpOccupation.physicalArc (1/10))*f x-(l:ℝ)*g x=c) :
    ∃ a b : ℝ, EqOn f (fun _ => a) U ∧ EqOn g (fun _ => b) U := by
  obtain ⟨x,hx,hu⟩ := hD.exists_mem_open hU hn
  have hcl : U⊆closure (D∩U) := by
    intro y hy
    apply mem_closure_iff.mpr
    intro V hV hyv
    obtain ⟨v,hd,hv⟩ := hD.exists_mem_open (hV.inter hU) ⟨y,hyv,hy⟩
    exact ⟨v,hv.1,hd,hv.2⟩
  have hp (y) (hy : y∈D∩U) : f y=f x ∧ g y=g x :=
    (two_ratio_eq_iff tenth_closing_turn_transcendental (ha y hy).1 (ha y hy).2
      (ha x ⟨hx,hu⟩).1 (ha x ⟨hx,hu⟩).2 q l hl).mp ((hc y hy.2).trans (hc x hu).symm)
  exact ⟨f x,g x,Set.EqOn.of_subset_closure (fun y hy => (hp y hy).1) hf continuousOn_const
    inter_subset_right hcl,Set.EqOn.of_subset_closure (fun y hy => (hp y hy).2) hg continuousOn_const
    inter_subset_right hcl⟩

/-- Pairing a row of weights with the ordered spectrum. -/
def reading {I : Type*} [Fintype I] (w E : I → ℝ) : ℝ := ∑ i, w i*E i

private theorem ratio_forces_row {n d : ℕ} (P : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, (P i).IsHermitian) (hs : SpectrumEscapesRealRelations (range (spectralEnsembleMatrix P)))
    (w a : Fin d → ℝ) (hw : ∑ i, w i=0) (ha : ∑ i, a i=0)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hn : U.Nonempty) (hsi : U⊆simpleEnsembleLocus hP)
    (c : ℝ) (hne : ∀ x∈U, reading a (sortedEnsembleSpectrum hP x)≠0)
    (h : ∀ x∈U, reading w (sortedEnsembleSpectrum hP x)/reading a (sortedEnsembleSpectrum hP x)=c) :
    ∀ i, w i=c*a i := by
  let v (i : Fin d) := w i-c*a i
  have hv : ∑ i, v i=0 := by simp only [v,sum_sub_distrib,←mul_sum,hw,ha,mul_zero,sub_zero]
  have hz : v=0 := by
    by_contra hh
    obtain ⟨x,hx,hux⟩ := (Measure.dense_of_ae (FirstGate.ae_no_fixed_real_relation P hs v hv hh)).exists_mem_open hU hn
    apply hx _ (injective_sortedTuple (hsi hux)) (matrixCharpolyRelation_sortedEnsembleSpectrum hP x)
    have he := (div_eq_iff (hne x hux)).mp (h x hux)
    change (∑ i, v i*sortedEnsembleSpectrum hP x i)=0
    simpa only [v,reading,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum] using sub_eq_zero.mpr he
  exact fun i => sub_eq_zero.mp (congrFun hz i)

/-- On any open region of simple Pauli spectra, a constant mixed action
makes its numerator proportional to each denominator row. Hence two
nonparallel denominators exclude every nonzero constant action. -/
theorem mixed_action_rigidity (k : ℕ) (w a b : Fin (2^(k+3)) → ℤ)
    (hw : ∑ j, w j=0) (ha : ∑ j, a j=0) (hb : ∑ j, b j=0)
    (q l : ℤ) (hl : l≠0) :
    let P := chainPauliFin_isHermitian (k+3)
    let A (m : Fin (2^(k+3)) → ℤ) (x : Fin (Fintype.card (ChainLabel (k+3))) → ℝ) :=
      reading (fun j => (m j:ℝ)) (sortedEnsembleSpectrum P x)
    ∀ U, IsOpen U → U.Nonempty → U⊆simpleEnsembleLocus P →
      (∀ x∈U, A a x≠0 ∧ A b x≠0) → ∀ c : ℝ,
      (∀ x∈U, ((q:ℝ)+SharpOccupation.physicalArc (1/10))*(A w x/A a x)-(l:ℝ)*(A w x/A b x)=c) →
      ∃ r s : ℝ, (∀ j, (w j:ℝ)=r*(a j:ℝ)) ∧ ∀ j, (w j:ℝ)=s*(b j:ℝ) := by
  intro P A U hU hn hsi hne c hc
  let n := Fintype.card (ChainLabel (k+3))
  let Q (x : Fin n → ℚ) := fun i => (x i:ℝ)
  have hd : DenseRange Q := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hA (m) : ContinuousOn (A m) U := by
    intro x hx
    have h : AnalyticAt ℝ (A m) x := Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (analyticAt_sortedEnsembleSpectrum P (hsi hx) j)
    exact h.continuousAt.continuousWithinAt
  have alg (m) (v : Fin n → ℚ) : IsAlgebraic ℚ (A m (Q v)) := by
    let S := algebraicClosure ℚ ℝ
    apply mem_algebraicClosure_iff.mp
    apply S.sum_mem
    intro i _
    apply S.mul_mem (S.intCast_mem _)
    have h := AlgebraicTimes.rational_pauli_energy (k+3) v i
    let ι := IsScalarTower.toAlgHom ℚ ℝ ℂ
    exact mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  obtain ⟨r,s,hr,hs⟩ := constant_ratios hd hU hn _ _ ((hA w).div (hA a) fun x hx => (hne x hx).1)
    ((hA w).div (hA b) fun x hx => (hne x hx).2) (by
      rintro _ ⟨⟨v,rfl⟩,_⟩
      have hdiv (m) : IsAlgebraic ℚ (A w (Q v)/A m (Q v)) := mem_algebraicClosure_iff.mp
        ((algebraicClosure ℚ ℝ).div_mem (mem_algebraicClosure_iff.mpr (alg w v)) (mem_algebraicClosure_iff.mpr (alg m v)))
      exact ⟨hdiv a,hdiv b⟩) q l hl c hc
  have row (m : Fin (2^(k+3)) → ℤ) (hm : ∑ j, m j=0) (z : ℝ) (hnz : ∀ x∈U, A m x≠0)
      (hrat : ∀ x∈U, A w x/A m x=z) :=
    ratio_forces_row (chainPauliFin _) P (chainPauliFin_spectrumEscapesRealRelations k)
      (fun i => (w i:ℝ)) (fun i => (m i:ℝ)) (by exact_mod_cast hw) (by exact_mod_cast hm)
      hU hn hsi z hnz hrat
  exact ⟨r,s,row a ha r (fun x hx => (hne x hx).1) (fun _ hx => hr hx),
    row b hb s (fun x hx => (hne x hx).2) (fun _ hx => hs hx)⟩

#print axioms mixed_action_rigidity
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
