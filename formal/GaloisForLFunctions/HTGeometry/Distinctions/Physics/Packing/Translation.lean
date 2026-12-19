import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Occupation from a finite list of forbidden shifts

If a measurable set misses each of its translates by h, ..., (p-1)h,
its pieces in p consecutive cells fold disjointly into the first cell.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open MeasureTheory Set

variable {h a t : ℝ} {p : ℕ}

private theorem cell_cover (hp : 0 < p) (ht : t ∈ Icc a (a + p*h)) :
    ∃ j ∈ Finset.range p, t ∈ Icc (a + j*h) (a + h + j*h) := by
  induction p with
  | zero => omega
  | succ p ih =>
    have u : t ≤ a + h + p*h := by
      have e := ht.2
      rw [Nat.cast_succ,add_mul,one_mul] at e
      linarith only [e]
    by_cases b : a + p*h ≤ t
    · exact ⟨p,Finset.mem_range.mpr (Nat.lt_succ_self _),b,u⟩
    have nonzero : 0 < p := by
      by_contra! d
      have e := Nat.eq_zero_of_le_zero d
      exact b (by simpa [e] using ht.1)
    obtain ⟨j,hj,r⟩ := ih nonzero ⟨ht.1,le_of_not_ge b⟩
    exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),r⟩

/-- A packet of p equally spaced dates meets A at most once. The
total duration bound applies to intervals with arbitrary real origins. -/
theorem packet_duration {A : Set ℝ} (hm : MeasurableSet A) (hp : 0 < p) (hh : 0 ≤ h)
    (sep : ∀ t ∈ A, ∀ k : ℕ, 0 < k → k < p → t + k*h ∉ A) (a : ℝ) :
    volume.real (A ∩ Icc a (a + p*h)) ≤ h := by
  let cell (j : ℕ) := A ∩ Icc (a + j*h) (a + h + j*h)
  let fold (j : ℕ) := (fun t => t + j*h) ⁻¹' cell j
  have cover : A ∩ Icc a (a + p*h) ⊆ ⋃ j ∈ Finset.range p, cell j := by
    rintro t ⟨b,d⟩
    obtain ⟨j,hj,e⟩ := cell_cover hp d
    exact mem_iUnion₂.mpr ⟨j,hj,b,e⟩
  have disj {i j : ℕ} (lt : i < j) (q : j < p) : Disjoint (fold i) (fold j) := by
    refine Set.disjoint_left.mpr fun t b c => ?_
    apply sep _ b.1 (j-i) (by omega) (by omega)
    rw [Nat.cast_sub lt.le,sub_mul,add_add_sub_cancel]
    exact c.1
  have hd : (↑(Finset.range p) : Set ℕ).PairwiseDisjoint fold := by
    intro i hi j hj ne
    rcases ne.lt_or_gt with lt|gt
    · exact disj lt (Finset.mem_range.mp hj)
    exact (disj gt (Finset.mem_range.mp hi)).symm
  have meas (j : ℕ) (_ : j ∈ Finset.range p) : MeasurableSet (fold j) :=
    (hm.inter measurableSet_Icc).preimage (measurable_id'.add_const _)
  have sub : (⋃ j ∈ Finset.range p, fold j) ⊆ Icc a (a+h) := by
    refine iUnion₂_subset fun j _ t b => ?_
    have c : a + j*h ≤ t + j*h ∧ t + j*h ≤ a + h + j*h := b.2
    exact ⟨le_of_add_le_add_right c.1,le_of_add_le_add_right c.2⟩
  have l : volume (A ∩ Icc a (a + p*h)) ≤ ENNReal.ofReal h := by
    calc
      _ ≤ ∑ j ∈ Finset.range p, volume (cell j) :=
        (measure_mono cover).trans (measure_biUnion_finset_le _ _)
      _ = ∑ j ∈ Finset.range p, volume (fold j) :=
        Finset.sum_congr rfl fun j _ => (measure_preimage_add_right volume (j*h) (cell j)).symm
      _ = volume (⋃ j ∈ Finset.range p, fold j) := (measure_biUnion_finset hd meas).symm
      _ ≤ volume (Icc a (a+h)) := measure_mono sub
      _ = _ := by rw [Real.volume_Icc,add_sub_cancel_left]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans_eq (ENNReal.toReal_ofReal hh)

#print axioms packet_duration

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
