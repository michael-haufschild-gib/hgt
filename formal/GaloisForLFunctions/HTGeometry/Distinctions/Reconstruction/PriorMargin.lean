import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorPair
import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorGaps

/-!
# Optimal finite designs under bounded observation error

For a finite pair of laws take the least of the two-atom triangle
heights. One well-placed threshold per consecutive posterior gap attains
that worst-case gain. The minimizing two-point merger certifies the same
upper bound even if every possible prior is queried.
-/

open scoped Classical NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorMargin

open PriorFibres PriorPair PriorGaps

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype X]
  {μ ν : Measure X} {S : Finset ℝ≥0} {r : ℝ} {f : X → Y}

def levels (μ ν : Measure X) : Finset ℝ≥0 :=
  (Finset.univ.filter (Active μ ν)).image (posterior μ ν)

theorem mem_levels {a : ℝ≥0} : a ∈ levels μ ν ↔ ∃ x, Active μ ν x ∧ posterior μ ν x = a := by
  simp [levels]

def InOrder (μ ν : Measure X) (x y : X) : Prop :=
  Active μ ν x ∧ Active μ ν y ∧ posterior μ ν x < posterior μ ν y

def Fits (μ ν : Measure X) (r : ℝ) (S : Finset ℝ≥0) : Prop :=
  ∀ x y, InOrder μ ν x y → ∃ t ∈ S, (posterior μ ν x : ℝ) + r / mass μ ν x ≤ t ∧
    (t : ℝ) ≤ (posterior μ ν y : ℝ) - r / mass μ ν y

omit [Fintype X] in
theorem interior {x y : X} {t : ℝ≥0} (d : 0 < r) (k : InOrder μ ν x y)
    (l : (posterior μ ν x : ℝ) + r / mass μ ν x ≤ t)
    (u : (t : ℝ) ≤ (posterior μ ν y : ℝ) - r / mass μ ν y) :
    posterior μ ν x < t ∧ t < posterior μ ν y := by
  have a : 0 < mass μ ν x := k.1
  have b : 0 < mass μ ν y := k.2.1
  exact ⟨NNReal.coe_lt_coe.mp ((lt_add_of_pos_right _ (div_pos d a)).trans_le l),
    NNReal.coe_lt_coe.mp (u.trans_lt (sub_lt_self _ (div_pos d b)))⟩

theorem Fits.hits (h : Fits μ ν r S) (d : 0 < r) : Hits (levels μ ν) S := by
  intro a p b q e
  obtain ⟨x, l, rfl⟩ := mem_levels.mp p
  obtain ⟨y, u, rfl⟩ := mem_levels.mp q
  have k : InOrder μ ν x y := ⟨l, u, e⟩
  obtain ⟨t, v, m, n⟩ := h x y k
  exact ⟨t, v, interior d k m n⟩

private theorem one_threshold (d : 0 < r) (h : ∀ x y, InOrder μ ν x y → r ≤ peak μ ν x y)
    (a : ℝ≥0) : ∃ t : ℝ≥0, ∀ x y, InOrder μ ν x y → posterior μ ν x = a →
      (posterior μ ν x : ℝ) + r / mass μ ν x ≤ t ∧
      (t : ℝ) ≤ (posterior μ ν y : ℝ) - r / mass μ ν y := by
  let A := Finset.univ.filter fun x => Active μ ν x ∧ posterior μ ν x = a
  by_cases e : A.Nonempty
  · obtain ⟨z, p, q⟩ := A.exists_max_image (fun z => r / mass μ ν z) e
    obtain ⟨u, v⟩ := (Finset.mem_filter.mp p).2
    have w : 0 < mass μ ν z := u
    have l := add_nonneg (NNReal.coe_nonneg a) (div_pos d w).le
    refine ⟨Real.toNNReal ((a : ℝ) + r / mass μ ν z), ?_⟩
    intro x y k b
    have m : InOrder μ ν z y := ⟨u, k.2.1, by rw [v, ← b]; exact k.2.2⟩
    have n := (le_peak u k.2.1).mp (h z y m)
    rw [v] at n
    rw [Real.coe_toNNReal _ l, b]
    exact ⟨add_le_add le_rfl (q x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.1, b⟩)), n⟩
  exact ⟨0, fun x _ k b => (e ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.1, b⟩⟩).elim⟩

/-- For every nonmaximal level a use the largest a+r/m over its atoms.
This one threshold also works against every higher level. -/
theorem exists_fit (d : 0 < r) (h : ∀ x y, InOrder μ ν x y → r ≤ peak μ ν x y) :
    ∃ S, Fits μ ν r S ∧ S.card = (levels μ ν).card - 1 := by
  let L := levels μ ν
  by_cases p : L.Nonempty
  · choose τ w using one_threshold d h
    let S := (L.erase (L.max' p)).image τ
    have a : Fits μ ν r S := by
      intro x y k
      have u : posterior μ ν x ∈ L := mem_levels.mpr ⟨x, k.1, rfl⟩
      have v : posterior μ ν y ∈ L := mem_levels.mpr ⟨y, k.2.1, rfl⟩
      have e := k.2.2.trans_le (L.le_max' _ v)
      exact ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨e.ne, u⟩, rfl⟩, w _ x y k rfl⟩
    refine ⟨S, a, le_antisymm ?_ (PriorGaps.lower (a.hits d))⟩
    exact Finset.card_image_le.trans_eq (Finset.card_erase_of_mem (L.max'_mem p))
  have z := Finset.not_nonempty_iff_eq_empty.mp p
  refine ⟨∅, ?_, ?_⟩
  · exact fun x _ k => (p ⟨_, mem_levels.mpr ⟨x, k.1, rfl⟩⟩).elim
  change (∅ : Finset ℝ≥0).card = L.card - 1
  simp [z]

theorem no_pair : (levels μ ν).card ≤ 1 ↔ ¬ ∃ x y, InOrder μ ν x y := by
  rw [Finset.card_le_one]
  constructor
  · rintro a ⟨x, y, p, q, h⟩
    exact h.ne (a _ (mem_levels.mpr ⟨x, p, rfl⟩) _ (mem_levels.mpr ⟨y, q, rfl⟩))
  intro n a p b q
  obtain ⟨x, u, rfl⟩ := mem_levels.mp p
  obtain ⟨y, v, rfl⟩ := mem_levels.mp q
  exact le_antisymm (le_of_not_gt fun h => n ⟨y, x, v, u, h⟩)
    (le_of_not_gt fun h => n ⟨x, y, u, v, h⟩)

theorem least_pair (e : 1 < (levels μ ν).card) :
    ∃ x y, InOrder μ ν x y ∧ ∀ i j, InOrder μ ν i j → peak μ ν x y ≤ peak μ ν i j := by
  let A := Finset.univ.filter (fun z : X × X => InOrder μ ν z.1 z.2)
  have k : A.Nonempty := by
    have p := mt no_pair.mpr (not_le_of_gt e)
    obtain ⟨x, y, b⟩ := not_not.mp p
    exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, b⟩⟩
  obtain ⟨z, p, q⟩ := A.exists_min_image (fun z => peak μ ν z.1 z.2) k
  exact ⟨z.1, z.2, (Finset.mem_filter.mp p).2, fun i j h =>
    q (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Fits.guarantee (a : Fits μ ν r S) (d : 0 < r) {x y : X}
    (k : InOrder μ ν x y) (e : f x = f y) :
    ∃ t ∈ S, t ≤ 1 ∧ r ≤ gain f μ ν t := by
  obtain ⟨t, u, l, v⟩ := a x y k
  have b := (interior d k l v).2.le.trans (posterior_le_one k.2.1)
  refine ⟨t, u, b, le_trans ?_ (PriorPair.lower e k.1 k.2.1 b)⟩
  apply le_min
  · apply (div_le_iff₀ (show 0 < mass μ ν x from k.1)).mp
    linarith only [l]
  apply (div_le_iff₀ (show 0 < mass μ ν y from k.2.1)).mp
  linarith only [v]

/-- A record compatible both with real gains and with zero at error η. -/
def Ambiguous (f : X → Y) (μ ν : Measure X) (η : ℝ) (S : Set ℝ≥0) : Prop :=
  ∃ z : ℝ≥0 → ℝ, ∀ t ∈ S, t ≤ 1 → |z t| ≤ η ∧ |z t - gain f μ ν t| ≤ η

omit [Fintype X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ambiguous_iff {η : ℝ} {T : Set ℝ≥0} :
    Ambiguous f μ ν η T ↔ ∀ t ∈ T, t ≤ 1 → gain f μ ν t ≤ 2 * η := by
  constructor
  · rintro ⟨z, n⟩ t u b
    obtain ⟨l, v⟩ := n t u b
    linarith only [(abs_le.mp l).2, (abs_le.mp v).1]
  intro k
  refine ⟨fun t => gain f μ ν t / 2, fun t u b => ?_⟩
  have h : 0 ≤ gain f μ ν t := measureReal_nonneg
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [h, k t u b]

/-- No smaller error can obscure a merger for a design fitting r. -/
theorem Fits.robust (a : Fits μ ν r S) (d : 0 < r) {η : ℝ} (l : η < r / 2)
    {x y : X} (k : InOrder μ ν x y) (e : f x = f y) : ¬ Ambiguous f μ ν η ↑S := by
  intro b
  obtain ⟨t, u, v, w⟩ := a.guarantee d k e
  linarith only [w, ambiguous_iff.mp b t u v, l]

omit [MeasurableSingletonClass Y] in
theorem pair_ambiguous {x y : X} (k : InOrder μ ν x y) (T : Set ℝ≥0) :
    Ambiguous (joinPair x y) μ ν (peak μ ν x y / 2) T := by
  apply ambiguous_iff.mpr
  intro t _ b
  linarith only [PriorPair.upper k.1 k.2.1 k.2.2 b]

#print axioms exists_fit
#print axioms least_pair
#print axioms Fits.guarantee
#print axioms Fits.robust
#print axioms pair_ambiguous

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorMargin
