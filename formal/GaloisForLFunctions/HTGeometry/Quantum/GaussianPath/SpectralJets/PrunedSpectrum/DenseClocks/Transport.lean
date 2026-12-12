import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Clock
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # From mesh masses to scalar returns in the same finite record -/

open MeasureTheory Set
open scoped Pointwise
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {ω : I → ℝ} {L k m : ℕ} {x T p : ℝ}

def cell (ω : I → ℝ) (T : ℝ) {L : ℕ} (z : Grid I L) : Set ℝ :=
  {t | code ω L t = z} ∩ Icc 0 T

def mass (ω : I → ℝ) (T : ℝ) {L : ℕ} (z : Grid I L) := volume.real (cell ω T z)

omit [DecidableEq I] in
private theorem cell_measurable (z : Grid I L) : MeasurableSet (cell ω T z) :=
  ((measurableSet_singleton z).preimage (code_measurable ω L)).inter measurableSet_Icc

omit [DecidableEq I] [Fintype I] in
private theorem cell_finite (z : Grid I L) : volume (cell ω T z) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne

theorem mass_total [NeZero L] (ω : I → ℝ) (hT : 0 ≤ T) : ∑ z : Grid I L, mass ω T z = T := by
  have hd : (↑(Finset.univ : Finset (Grid I L)) : Set (Grid I L)).PairwiseDisjoint (cell ω T) :=
    fun _ _ _ _ h => disjoint_left.mpr fun _ hx hy => h (hx.1.symm.trans hy.1)
  have he : (⋃ z ∈ (Finset.univ : Finset (Grid I L)), cell ω T z) = Icc 0 T := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_right) ?_
    intro t ht
    exact mem_iUnion₂.mpr ⟨code ω L t,Finset.mem_univ _,rfl,ht⟩
  unfold mass
  rw [←measureReal_biUnion_finset hd (fun z _ => cell_measurable z) (fun z _ => cell_finite z),
    he,Real.volume_real_Icc_of_le hT,sub_zero]

private theorem row_transport [NeZero L] {z : Grid I L} {a b r : Word I}
    (hm : m ≤ L) (hs : ((m:ℝ)+1)*k ≤ L*(x/2))
    (ha : a ∈ digits I k) (hb : b ∈ digits I k) (hr : r ∈ digits I m)
    (hp : 0 < mass ω T (z+address (m+1) b r)) :
    ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Icc (-T) T ∧
      (∀ t ∈ U, slot ω L m x r (a-b) t) ∧
      volume.real U = ∑ y ∈ digits I m, mass ω T (z+address (m+1) a y) := by
  have hv : (cell ω T (z+address (m+1) b r)).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    rw [mass,he,measureReal_empty] at hp
    exact hp.false
  obtain ⟨v,hv₁,hv₂⟩ := hv
  let f (y : Word I) := cell ω T (z+address (m+1) a y)
  let B := ⋃ y ∈ digits I m, f y
  have hd : (↑(digits I m) : Set _).PairwiseDisjoint f := by
    intro y hy y' hy' hne
    exact disjoint_left.mpr fun _ ht ht' =>
      hne (row_unique hy hy' hm (add_left_cancel (ht.1.symm.trans ht'.1)))
  have hB : MeasurableSet B := Finset.measurableSet_biUnion _ (fun _ _ => cell_measurable _)
  have hmap := measurePreserving_add_right (volume : Measure ℝ) v
  refine ⟨(fun t => t+v) ⁻¹' B,hB.preimage hmap.measurable,?_,?_,?_⟩
  · intro t ht
    obtain ⟨y,_,_,hlo,hhi⟩ := mem_iUnion₂.mp (show t+v ∈ B from ht)
    exact ⟨by linarith only [hlo,hv₂.2],by linarith only [hhi,hv₂.1]⟩
  · intro t ht
    obtain ⟨y,hy,hc,_⟩ := mem_iUnion₂.mp (show t+v ∈ B from ht)
    exact coded_slot hs ha hb hr hy hc hv₁
  · exact (hmap.measureReal_preimage hB.nullMeasurableSet).trans
      (measureReal_biUnion_finset hd (fun _ _ => cell_measurable _) (fun _ _ => cell_finite _))

omit [DecidableEq I] in
private theorem positive_half (ω : I → ℝ) (x T : ℝ) :
    volume.real (returns ω x ∩ Icc (-T) T) ≤ 2*volume.real (returns ω x ∩ Icc 0 T) := by
  let U := returns ω x ∩ Icc 0 T
  have hm : MeasurableSet U := (returns_measurable ω x).inter measurableSet_Icc
  have hh := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hn : volume U ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  have hn' : volume (Neg.neg ⁻¹' U) ≠ ⊤ := by rwa [hh.measure_preimage hm.nullMeasurableSet]
  have hs : returns ω x ∩ Icc (-T) T ⊆ U ∪ Neg.neg ⁻¹' U := by
    rintro t ⟨ht,hl,hu⟩
    rcases le_total 0 t with h|h
    · exact Or.inl ⟨ht,h,hu⟩
    refine Or.inr ⟨fun i => ?_,neg_nonneg.mpr h,neg_le.mpr hl⟩
    obtain ⟨n,hn⟩ := ht i
    exact ⟨-n,by simpa only [neg_mul,Int.cast_neg,neg_sub_neg,abs_sub_comm] using hn⟩
  apply (measureReal_mono hs (measure_union_ne_top hn hn')).trans
  apply (measureReal_union_le ..).trans_eq
  rw [hh.measureReal_preimage hm.nullMeasurableSet,two_mul]

/-- Every distinct difference of the selected cells supplies a disjoint
portion of the return set. Both the input and output lie on the same
clock, and no difference date has magnitude above the record length. -/
theorem return_mass [NeZero L] {z : Grid I L} {s : Finset (Word I)} {r : Word I}
    (hm : m ≤ L) (hs : ((m:ℝ)+1)*k ≤ L*(x/2)) (hx : x ≤ 1)
    (ha : s ⊆ digits I k) (hr : r ∈ digits I m)
    (h : ∀ a ∈ s, 0 < mass ω T (z+address (m+1) a r) ∧
      p ≤ 2*∑ y ∈ digits I m, mass ω T (z+address (m+1) a y)) :
    (s-s).card * p ≤ 4*volume.real (returns ω x ∩ Icc 0 T) := by
  have hex (d) (hd : d ∈ s-s) :
      ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Icc (-T) T ∧
        (∀ t ∈ U, slot ω L m x r d t) ∧ p ≤ 2*volume.real U := by
    obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_sub.mp hd
    obtain ⟨U,hU,hu,hsl,he⟩ := row_transport hm hs (ha ha') (ha hb') hr (h b hb').1
    exact ⟨U,hU,hu,hsl,he.symm ▸ (h a ha').2⟩
  choose! U hu hsub hslot hp using hex
  have hd : (↑(s-s) : Set _).PairwiseDisjoint U := by
    intro d hd e he hne
    exact disjoint_left.mpr fun _ ht ht' =>
      hne ((hslot _ hd _ ht).unique (hslot _ he _ ht') hx)
  have he : (⋃ d ∈ s-s, U d) ⊆ returns ω x ∩ Icc (-T) T :=
    iUnion₂_subset fun d h' _ ht => ⟨(hslot d h' _ ht).mem,hsub d h' ht⟩
  have hh := (measureReal_mono he (measure_ne_top_of_subset inter_subset_right
    measure_Icc_lt_top.ne)).trans (positive_half ω x T)
  rw [measureReal_biUnion_finset hd hu
    (fun d hh => measure_ne_top_of_subset (hsub d hh) measure_Icc_lt_top.ne)] at hh
  have hf := Finset.sum_le_sum hp
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hf
  exact hf.trans (by linarith only [hh])

#print axioms return_mass
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
