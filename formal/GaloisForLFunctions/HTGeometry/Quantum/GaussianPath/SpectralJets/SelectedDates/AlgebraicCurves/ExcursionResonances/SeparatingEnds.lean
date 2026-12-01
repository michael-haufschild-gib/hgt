import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ActionLevels

/-! # Separating all relative actions on one candidate crossing clock -/

open Set Matrix MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

/-- The coefficient at the anchor makes an integer row of gaps balanced. -/
def extendRow {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ) (j : I) : ℤ :=
  if h : j≠i then m ⟨j,h⟩ else -∑ b, m b

theorem extendRow_off {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ)
    (j : {j // j≠i}) : extendRow i m j.val=m j := dif_pos j.property

theorem extendRow_self {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ) :
    extendRow i m i= -∑ j, m j := dif_neg (not_not_intro rfl)

theorem extendRow_sum {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ) :
    ∑ j, extendRow i m j=0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [extendRow_self,extendRow_off,neg_add_cancel]

theorem extendRow_ne {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ)
    (hm : m≠0) : extendRow i m≠0 := by
  intro h
  apply hm
  funext j
  simpa only [extendRow,dif_pos j.property,Pi.zero_apply] using congrFun h j.val

theorem extendRow_value {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : {j // j≠i} → ℤ)
    (E : I → ℝ) : reading (fun j => (extendRow i m j:ℝ)) E=∑ j, (m j:ℝ)*(E j.val-E i) := by
  rw [reading,Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [extendRow_self,extendRow_off,
    Int.cast_neg,Int.cast_sum,neg_mul,mul_sub,sum_sub_distrib,←sum_mul]
  ring

/-- From every starting vector in an open regular region there is a second
point at which every nonzero integral phase action differs from its value
at the start, simultaneously over all charges. -/
theorem separating_mixed_endpoint {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (hl : l≠0)
    (ha : ∑ i, a i=0) (hb : ∑ i, b i=0) (hd : ¬∃ c : ℝ, ∀ i, (a i:ℝ)=c*(b i:ℝ))
    (i : Levels k) (x : Couplings k) {U : Set (Couplings k)} (ho : IsOpen U) (hn : U.Nonempty)
    (hreg : U⊆regularRows a b) :
    ∃ y∈U, ∀ m : {j // j≠i} → ℤ, m≠0 →
      mixedClock a b q l x*rowValue (extendRow i m) x≠mixedClock a b q l y*rowValue (extendRow i m) y := by
  let T := {m : {j // j≠i} → ℤ // m≠0}
  have h (m : T) := measure_eq_zero_iff_ae_notMem.mp
    (mixed_clock_level_null a b (extendRow i m.val) q l hl ha hb (extendRow_sum i m.val)
      (extendRow_ne i m.val m.property) hd (mixedClock a b q l x*rowValue (extendRow i m.val) x))
  obtain ⟨y,hy,hyU⟩ := (Measure.dense_of_ae (ae_all_iff.mpr h)).exists_mem_open ho hn
  exact ⟨y,hyU,fun m hm he => hy ⟨m,hm⟩ ⟨hreg hyU,he.symm⟩⟩

#print axioms separating_mixed_endpoint
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
