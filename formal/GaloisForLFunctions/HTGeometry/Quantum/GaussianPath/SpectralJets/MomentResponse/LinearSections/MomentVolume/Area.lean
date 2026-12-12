import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A volume bound using the number of regular preimages

Only injectivity on small open sets is needed. A countable partition
prices each point of the target by the number of pieces above it. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d : ℕ}
open scoped ENNReal Function

private theorem cover {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : MeasurableSet S) {f : X → X}
    (h : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ InjOn f V) :
    ∃ U : ℕ → Set X, (∀ i, MeasurableSet (U i)) ∧ (∀ i, InjOn f (U i)) ∧
      Pairwise (Disjoint on U) ∧ ⋃ i, U i = S := by
  classical
  rcases S.eq_empty_or_nonempty with he|hs
  · exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ => injOn_empty _,
      fun _ _ _ => Set.disjoint_empty _,by simp [he]⟩
  choose V ho hx hi using fun x : S => h x.val x.property
  obtain ⟨I,hI,hu⟩ := (IsLindelof.of_coe (s:=S)).elim_countable_subcover V ho
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  have hcover (x : X) (hxs : x ∈ S) : ∃ i ∈ I, x ∈ V i := by
    simpa only [mem_iUnion,exists_prop] using hu hxs
  obtain ⟨x,hxs⟩ := hs
  obtain ⟨i,hi',_⟩ := hcover x hxs
  obtain ⟨a,ha⟩ := hI.exists_eq_range ⟨i,hi'⟩
  let T (k : ℕ) := S ∩ V (a k)
  have ht (k : ℕ) : MeasurableSet (T k) := hS.inter (ho _).measurableSet
  refine ⟨disjointed T,?_,?_,disjoint_disjointed T,?_⟩
  · exact fun k => MeasurableSet.disjointed ht k
  · exact fun k => (hi _).mono ((disjointed_subset T k).trans inter_subset_right)
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
  intro z hz
  obtain ⟨j,hj,hv⟩ := hcover z hz
  rw [ha] at hj
  obtain ⟨k,rfl⟩ := hj
  exact mem_iUnion.mpr ⟨k,hz,hv⟩

private theorem overlap {X : Type} {f : X → X} {N : ℕ} {S : Set X}
    {U : ℕ → Set X} (hd : Pairwise (Disjoint on U)) (hu : ⋃ i, U i = S)
    (hc : ∀ {ι : Type} [Fintype ι] (x : ι → X), Function.Injective x →
      (∀ i, x i ∈ S) → (∀ i j, f (x i) = f (x j)) → Fintype.card ι ≤ N)
    (y : X) :
    ∑' i, (f '' U i).indicator (fun _ => (1 : ℝ≥0∞)) y ≤ N := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let J := s.filter fun i => y ∈ f '' U i
  have hj (i : J) : ∃ x ∈ U i.val, f x=y := (Finset.mem_filter.mp i.property).2
  choose x hx he using hj
  have hin : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (hd (show i.val≠j.val from fun h => hne (Subtype.ext h)))
      (hx i) (hij.symm ▸ hx j)
  have hcard := hc x hin (fun i => by rw [←hu]; exact mem_iUnion.mpr ⟨i.val,hx i⟩)
    (fun i j => (he i).trans (he j).symm)
  simp only [Set.indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Fintype.card_coe] at hcard
  exact Nat.cast_le.mpr hcard

theorem area {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure]
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : X → X} {A : X → X →L[ℝ] X} (hf : MapsTo f S T)
    (ha : ∀ x ∈ S, HasFDerivAt f (A x) x)
    (hi : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ InjOn f V)
    {L : ℝ} (hl : ∀ x ∈ S, L ≤ |(A x).det|) {N : ℕ}
    (hc : ∀ {ι : Type} [Fintype ι] (x : ι → X), Function.Injective x →
      (∀ i, x i ∈ S) → (∀ i j, f (x i) = f (x j)) → Fintype.card ι ≤ N) :
    ENNReal.ofReal L * μ S ≤ N * μ T := by
  obtain ⟨U,hm,hj,hd,hu⟩ := cover hS hi
  have hs (k : ℕ) : U k ⊆ S := by rw [←hu]; exact subset_iUnion U k
  have h' (k : ℕ) (x : X) (hx : x ∈ U k) : HasFDerivWithinAt f (A x) (U k) x :=
    (ha x (hs k hx)).hasFDerivWithinAt
  have hI (k : ℕ) : MeasurableSet (f '' U k) := measurable_image_of_fderivWithin (hm k) (h' k) (hj k)
  have hb (k : ℕ) :
      ENNReal.ofReal L * μ (U k) ≤ ∫⁻ y, (f '' U k).indicator (fun _ => (1:ℝ≥0∞)) y ∂μ := by
    rw [lintegral_indicator (hI k),setLIntegral_const,one_mul,
      ←lintegral_abs_det_fderiv_eq_addHaar_image μ (hm k) (h' k) (hj k),
      ←setLIntegral_const]
    exact setLIntegral_mono' (hm k) fun x hx => ENNReal.ofReal_le_ofReal (hl x (hs k hx))
  rw [←hu,measure_iUnion hd hm,←ENNReal.tsum_mul_left]
  apply (ENNReal.tsum_le_tsum hb).trans
  rw [←lintegral_tsum (fun k => (measurable_const.indicator (hI k)).aemeasurable),
    ←setLIntegral_const,←lintegral_indicator hT]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    exact overlap hd hu hc y
  have hny (k : ℕ) : y ∉ f '' U k := by
    rintro ⟨x,hx,rfl⟩
    exact hy (hf (hs k hx))
  rw [indicator_of_notMem hy]
  simp only [indicator_of_notMem (hny _),tsum_zero,le_refl]

#print axioms area

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
