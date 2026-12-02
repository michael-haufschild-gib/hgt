import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.PartialObservations.ConditionalDiameter
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FieldPath

/-! # Measurable exterior tests for a partially observed physical energy table -/

open MeasureTheory Set Function Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

private theorem continuous_energy {n : ℕ} (i : Fin (n+2)→Bool) : Continuous (fun h : Coeff n => energy h i) := by
  have he : LipschitzWith 1 (fun H : selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) => H.2.isHermitian.eigenvalues i) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    change |A.2.isHermitian.eigenvalues i-B.2.isHermitian.eigenvalues i|≤dist A.val B.val
    rw [dist_eq_norm]
    exact ordered_displacement A.2.isHermitian B.2.isHermitian i
  have hgen : Continuous (fun h : Coeff n => (generator h).val) := by
    simp only [generator,pathHamiltonian_eq_sum]
    fun_prop
  exact he.continuous.comp (hgen.subtype_mk _)

private theorem continuous_replacement {n : ℕ} (p : PathLabel n) :
    Continuous (fun w : Coeff n × ℝ => update w.1 p w.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i=p
  · subst i
    simpa only [update_self] using (continuous_snd : Continuous (Prod.snd : Coeff n × ℝ → ℝ))
  · simp only [update_of_ne hi]
    exact (continuous_apply (A:=fun _ : PathLabel n => ℝ) i).comp continuous_fst

/-- A rational field, date and phase are compatible with a translated
energy template after discarding at most H levels. Only the unobserved
field is overwritten. -/
def candidateReadings {n : ℕ} (p : PathLabel n) (m : Coeff n → (Fin (n+2)→Bool)→ℝ)
    (β w B H : ℝ) (z : Fin 3→ℚ) : Set (Coeff n) :=
  {h | |(z 0:ℝ)-β|<w ∧ ∃ S : Finset (Fin (n+2)→Bool), (S.card:ℝ)≤H ∧
    ∀ i∉S, |(z 1:ℝ)*energy (update h p (z 0:ℝ)) i-m h i-(z 2:ℝ)|<B}

theorem measurable_candidates {n : ℕ} (p : PathLabel n)
    (m : Coeff n → (Fin (n+2)→Bool)→ℝ) (hm : ∀ i, Measurable (fun h => m h i))
    (β w B H : ℝ) (z : Fin 3→ℚ) : MeasurableSet (candidateReadings p m β w B H z) := by
  classical
  let f (h : Coeff n) := update h p (z 0:ℝ)
  have hc : Continuous f := (continuous_replacement p).comp (continuous_id.prodMk continuous_const)
  let R (i : Fin (n+2)→Bool) := {h : Coeff n | |(z 1:ℝ)*energy (f h) i-m h i-(z 2:ℝ)|<B}
  have hR (i) : MeasurableSet (R i) := measurableSet_lt
    (((measurable_const.mul ((continuous_energy i).comp hc).measurable).sub (hm i) |>.sub measurable_const).abs) measurable_const
  let good (S : Finset (Fin (n+2)→Bool)) := (S.card:ℝ)≤H
  have hrepr : candidateReadings p m β w B H z =
      { _h | |(z 0:ℝ)-β|<w} ∩ ⋃ S : {S // good S}, ⋂ i : {i // i∉S.val}, R i.val := by
    ext h
    simp only [candidateReadings,mem_setOf_eq,mem_inter_iff,mem_iUnion,mem_iInter,Subtype.exists,
      Subtype.forall,exists_prop,good,R,f]
  rw [hrepr]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun S => MeasurableSet.iInter fun i => hR i.val)

theorem candidates_fixed {n : ℕ} (p : PathLabel n) (m : Coeff n → (Fin (n+2)→Bool)→ℝ)
    (hinv : ∀ h x, m (update h p x)=m h) (β w B H : ℝ) (z : Fin 3→ℚ) (h : Coeff n) (x : ℝ) :
    update h p x∈candidateReadings p m β w B H z ↔ h∈candidateReadings p m β w B H z := by
  simp only [candidateReadings,mem_setOf_eq,update_idem,hinv]

/-- The one-unit slack allows simultaneous rational replacement of the
field, date and phase without changing the discarded labels. -/
theorem exists_candidate {n : ℕ} (p : PathLabel n) (m : Coeff n → (Fin (n+2)→Bool)→ℝ)
    (h : Coeff n) (t a β w B H : ℝ) (S : Finset (Fin (n+2)→Bool)) (hS : (S.card:ℝ)≤H)
    (hc : |h p-β|<w) (hfit : ∀ i∉S, |t*energy h i-m h i-a|≤B) :
    ∃ z, h∈candidateReadings p m β w (B+1) H z := by
  let U := {z : Fin 3→ℝ | |z 0-β|<w} ∩ ⋂ i : {i // i∉S},
    {z : Fin 3→ℝ | |z 1*energy (update h p (z 0)) i.val-m h i.val-z 2|<B+1}
  have hg : Continuous (fun z : Fin 3→ℝ => update h p (z 0)) :=
    (continuous_replacement p).comp (continuous_const.prodMk (continuous_apply _))
  have hU : IsOpen U := (isOpen_lt (((continuous_apply _).sub continuous_const).abs) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt
      (((((continuous_apply _).mul ((continuous_energy i.val).comp hg)).sub continuous_const).sub (continuous_apply _)).abs) continuous_const)
  have hn : U.Nonempty := by
    refine ⟨![h p,t,a],hc,mem_iInter.mpr fun i => ?_⟩
    change |t*energy (update h p (h p)) i.val-m h i.val-a|<B+1
    rw [update_eq_self]
    exact (hfit i.val i.property).trans_lt (lt_add_one _)
  have hd : DenseRange (fun z : Fin 3→ℚ => fun i => (z i:ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨z,hz⟩ := hd.exists_mem_open hU hn
  exact ⟨z,hz.1,S,hS,fun i hi => mem_iInter.mp hz.2 ⟨i,hi⟩⟩

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
