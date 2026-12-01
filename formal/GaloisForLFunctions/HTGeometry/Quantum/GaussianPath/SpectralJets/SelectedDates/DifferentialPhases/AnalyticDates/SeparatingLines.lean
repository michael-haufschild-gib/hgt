import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.RatioDirections

/-! # Segments separating all integer combinations of energy gaps -/

open Set Matrix MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- Anchoring at level zero balances each integer vector of gap coefficients. -/
private def balanced {d : ℕ} (m : Fin d → ℤ) : Fin (d+1) → ℝ :=
  Fin.cons (-(∑ i, (m i:ℝ))) (fun i => (m i:ℝ))

private theorem balance {d : ℕ} (m : Fin d → ℤ) : ∑ i, balanced m i=0 := by
  rw [Fin.sum_univ_succ]
  simp [balanced]

private theorem anchored_sum {d : ℕ} (m : Fin d → ℤ) (E : Fin (d+1) → ℝ) :
    (∑ i, balanced m i*E i) = ∑ i, (m i:ℝ)*(E i.succ-E 0) := by
  rw [Fin.sum_univ_succ]
  simp only [balanced,Fin.cons_zero,Fin.cons_succ,mul_sub,sum_sub_distrib,←sum_mul,neg_mul]
  ring

/-- Every open simple-spectrum region contains two points at which
all integer gap sums are nonzero at the first point, and no ratio
between sums with different supports agrees at both points. -/
theorem separating_endpoints {n d : ℕ} {P : Fin n → Matrix (Fin (d+1)) (Fin (d+1)) ℂ}
    (hP : ∀ j, (P j).IsHermitian) (hs : SpectrumEscapesRealRelations (range (spectralEnsembleMatrix P)))
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hsim : U⊆simpleEnsembleLocus hP) :
    let E := sortedEnsembleSpectrum hP
    let a (x : Fin n → ℝ) (m : Fin d → ℤ) := ∑ i, (m i:ℝ)*(E x i.succ-E x 0)
    ∃ x∈U, ∃ y∈U, (∀ m : Fin d → ℤ, m≠0 → a x m≠0) ∧
      ∀ (m l : Fin d → ℤ) (j : Fin d), m j≠0 → l j=0 → l≠0 → a x m*a y l≠a x l*a y m := by
  classical
  intro E a
  let Z := Fin d → ℤ
  have hn (m : Z) (hm : m≠0) : balanced m≠0 := by
    intro hz
    apply hm
    funext j
    change m j=0
    have hj := congrFun hz j.succ
    simpa only [balanced,Fin.cons_succ,Pi.zero_apply,Int.cast_eq_zero] using hj
  have H := ae_all_iff.mpr fun m : {m : Z // m≠0} =>
    FirstGate.ae_no_fixed_real_relation P hs (balanced m.val) (balance _) (hn _ m.property)
  obtain ⟨x,hx,hxin⟩ := (Measure.dense_of_ae H).exists_mem_open hU hne
  have hbase (m : Z) (hm : m≠0) : a x m≠0 := by
    change (∑ i, (m i:ℝ)*(E x i.succ-E x 0))≠0
    rw [←anchored_sum]
    exact hx ⟨m,hm⟩ _ (injective_sortedTuple (hsim hxin)) (matrixCharpolyRelation_sortedEnsembleSpectrum hP x)
  let T := {u : Z × Z × Fin d // u.1 u.2.2≠0 ∧ u.2.1 u.2.2=0 ∧ u.2.1≠0}
  let c (u : T) (k : Fin (d+1)) := a x u.val.1*balanced u.val.2.1 k - a x u.val.2.1*balanced u.val.1 k
  have hsum (u : T) : ∑ k, c u k=0 := by simp only [c,sum_sub_distrib,←mul_sum,balance,mul_zero,sub_zero]
  have hne' (u : T) : c u≠0 := by
    intro h
    have hh := congrFun h u.val.2.2.succ
    simp only [c,balanced,Fin.cons_succ,u.property.2.1,Int.cast_zero,mul_zero,zero_sub,
      Pi.zero_apply,neg_eq_zero,mul_eq_zero,Int.cast_eq_zero] at hh
    exact hh.elim (hbase _ u.property.2.2) u.property.1
  have H' := ae_all_iff.mpr fun u : T => FirstGate.ae_no_fixed_real_relation P hs (c u) (hsum u) (hne' u)
  obtain ⟨y,hy,hyin⟩ := (Measure.dense_of_ae H').exists_mem_open hU hne
  refine ⟨x,hxin,y,hyin,hbase,?_⟩
  intro m l j hmj hlj hl heq
  let u : T := ⟨(m,l,j),hmj,hlj,hl⟩
  apply hy u _ (injective_sortedTuple (hsim hyin)) (matrixCharpolyRelation_sortedEnsembleSpectrum hP y)
  simp only [c,u,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,anchored_sum]
  exact sub_eq_zero.mpr heq

#print axioms separating_endpoints
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
