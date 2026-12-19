import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelDense
import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorCalibration

/-!
# Optimal recovery tests for a known finite experiment

For a fixed pair of laws, take the distinct posterior levels on their
combined support. One open-interval test between each consecutive pair
suffices uniformly over all partitions. Each omission has a witness
merging only two points.
-/

open scoped Classical NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open PriorFibres PriorGaps PriorMargin PriorPair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Countable X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : X → Y} {S : Finset ℝ≥0}

theorem passes_iff :
    Passes (↑S) f μ ν ↔ ∀ x y, f x = f y → Active μ ν x → Active μ ν y →
      ∀ t ∈ S, posterior μ ν x < t → t < posterior μ ν y → False := by
  constructor
  · intro e x y k p q t u l r
    have b := r.le.trans (posterior_le_one q)
    exact (silent f b).mp (e t u b) x y k p q l r
  intro e t u b
  exact (silent f b).mpr fun x y k p q => e x y k p q t u

variable [Nonempty X]

/-- Equal answers may merge only active atoms at the same posterior level. -/
theorem posterior_iff :
    Decodable f μ ν ↔ ∀ x y, f x = f y → Active μ ν x → Active μ ν y →
      posterior μ ν x = posterior μ ν y := by
  have h := measurable_of_countable f
  constructor
  · intro a
    have k (x y : X) (w : f x = f y) (p : Active μ ν x) (q : Active μ ν y) :
        posterior μ ν y ≤ posterior μ ν x := by
      apply le_of_not_gt
      intro e
      obtain ⟨t, l, r⟩ := exists_between e
      have b := r.le.trans (posterior_le_one q)
      exact (silent f b).mp (a.passes h univ t (mem_univ _) b) x y w p q l r
    exact fun x y w p q => le_antisymm (k y x w.symm q p) (k x y w p q)
  intro a
  apply (decoder_iff h).mpr
  intro t _ b
  apply (silent f b.le).mpr
  intro x y w p q l r
  exact (l.trans r).ne (a x y w p q)

section Finite

variable {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
  {P Q : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Output names may be drawn from the source, so all partitions occur. -/
def Identifies (P Q : Measure A) (S : Finset ℝ≥0) : Prop :=
  ∀ f : A → A, Passes (↑S) f P Q ↔ Decodable f P Q

/-- The output space may have any cardinality, including unused labels. -/
theorem fixed_sufficient [Nonempty A] (h : Hits (levels P Q) S) (f : A → Y) :
    Passes (↑S) f P Q ↔ Decodable f P Q := by
  refine ⟨?_, fun a => a.passes (measurable_of_countable _) S⟩
  intro a
  apply (decoder_iff (measurable_of_countable f)).mpr
  intro t _ u
  apply (silent f u.le).mpr
  intro x y e p q r s
  obtain ⟨b, c, i, j⟩ := h _ (mem_levels.mpr ⟨x, p, rfl⟩) _
    (mem_levels.mpr ⟨y, q, rfl⟩) (r.trans s)
  exact passes_iff.mp a x y e p q b c i j

/-- Necessity uses a map merging exactly two atoms. -/
theorem fixed_design_iff : Identifies P Q S ↔ Hits (levels P Q) S := by
  constructor
  · intro h a p b q l
    obtain ⟨x, w, rfl⟩ := mem_levels.mp p
    obtain ⟨y, z, rfl⟩ := mem_levels.mp q
    letI : Nonempty A := ⟨x⟩
    by_contra n
    have v : Passes (↑S) (joinPair x y) P Q := by
      apply passes_iff.mpr
      intro i j e _ _ t u r s
      rcases joined e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (lt_irrefl _ (r.trans s))
      · exact n ⟨t, u, r, s⟩
      exact (not_lt_of_ge l.le) (r.trans s)
    exact l.ne (posterior_iff.mp ((h _).mp v) x y (by simp [joinPair]) w z)
  intro h f
  cases isEmpty_or_nonempty A with
  | inl k =>
    have e : f = id := funext fun x => (k.false x).elim
    exact ⟨fun _ => ⟨ProbabilityTheory.Kernel.id, inferInstance, by simp [e]⟩,
      fun a => a.passes (measurable_of_countable _) S⟩
  | inr k => exact fixed_sufficient h f

theorem fixed_minimum (P Q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (∃ S, Identifies P Q S ∧ S.card = (levels P Q).card - 1) ∧
    ∀ S, Identifies P Q S → (levels P Q).card - 1 ≤ S.card := by
  obtain ⟨S, a, b⟩ := minimum (levels P Q)
  exact ⟨⟨S, fixed_design_iff.mpr a, b⟩, fun _ e => PriorGaps.lower (fixed_design_iff.mp e)⟩

theorem robust_decoder [Nonempty A] {r η : ℝ} (a : Fits P Q r S) (d : 0 < r)
    (v : 0 ≤ η) (l : η < r / 2) (f : A → Y) :
    Ambiguous f P Q η ↑S ↔ Decodable f P Q := by
  constructor
  · intro b
    apply posterior_iff.mpr
    intro x y e p q
    exact le_antisymm (le_of_not_gt fun k => a.robust d l ⟨q, p, k⟩ e.symm b)
      (le_of_not_gt fun k => a.robust d l ⟨p, q, k⟩ e b)
  intro h
  apply ambiguous_iff.mpr
  intro t u m
  rw [gain, measureReal_def, h.passes (measurable_of_countable _) S t u m, ENNReal.toReal_zero]
  exact mul_nonneg (by norm_num) v

/-- Either every partition already suffices, or a design of minimum size
attains the largest possible tolerance. At the endpoint one two-point
merger looks lossless within error even if all priors are queried. -/
theorem robust_minimum (P Q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ((levels P Q).card ≤ 1 ∧ Identifies P Q ∅) ∨
    ∃ x y S, InOrder P Q x y ∧ 0 < peak P Q x y ∧
      (∀ i j, InOrder P Q i j → peak P Q x y ≤ peak P Q i j) ∧
      Identifies P Q S ∧ S.card = (levels P Q).card - 1 ∧
      (∀ (f : A → A) (η : ℝ), 0 ≤ η → η < peak P Q x y / 2 →
        (Ambiguous f P Q η ↑S ↔ Decodable f P Q)) ∧
      ¬ Decodable (joinPair x y) P Q ∧
      ∀ T, Ambiguous (joinPair x y) P Q (peak P Q x y / 2) T := by
  rcases le_or_gt (levels P Q).card 1 with e | e
  · left
    refine ⟨e, fixed_design_iff.mpr ?_⟩
    intro x p y q h
    exact (h.ne (Finset.card_le_one.mp e x p y q)).elim
  obtain ⟨x, y, k, v⟩ := least_pair e
  letI : Nonempty A := ⟨x⟩
  have d := peak_pos k.1 k.2.1 k.2.2
  obtain ⟨S, a, c⟩ := exists_fit d v
  refine Or.inr ⟨x, y, S, k, d, v, fixed_design_iff.mpr (a.hits d), c,
    fun f _ b l => robust_decoder a d b l f, ?_, pair_ambiguous k⟩
  exact fun h => k.2.2.ne (posterior_iff.mp h x y (by simp [joinPair]) k.1 k.2.1)

end Finite

open Calibration (P Q tests)

/-- The two queries 1/3, 2/3 are optimal for these fixed probabilities.
At error 1/12 merging atoms 0 and 2 can mimic zero gain at every prior. -/
theorem calibration :
    Identifies P Q tests ∧ tests.card = 2 ∧
    (∀ S, Identifies P Q S → 2 ≤ S.card) ∧
    (∀ (f : Fin 3 → Fin 3) (η : ℝ), 0 ≤ η → η < 1/12 →
      (Ambiguous f P Q η ↑tests ↔ Decodable f P Q)) ∧
    ¬ Decodable (joinPair 0 2) P Q ∧
    ∀ T, Ambiguous (joinPair 0 2) P Q (1/12) T := by
  have d : (0 : ℝ) < 1/6 := by norm_num
  refine ⟨fixed_design_iff.mpr (Calibration.placement.hits d), Calibration.counts.2,
    ?_, ?_, ?_, Calibration.ambiguity⟩
  · intro S h
    have u := (fixed_minimum P Q).2 S h
    rw [Calibration.counts.1] at u
    exact u
  · intro f η b l
    exact robust_decoder Calibration.placement d b (by linarith only [l]) f
  intro h
  obtain ⟨p, q, k⟩ := Calibration.witness
  exact k.ne (posterior_iff.mp h 0 2 (by simp [joinPair]) p q)

#print axioms passes_iff
#print axioms posterior_iff
#print axioms fixed_sufficient
#print axioms fixed_design_iff
#print axioms fixed_minimum
#print axioms robust_decoder
#print axioms robust_minimum
#print axioms calibration

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
