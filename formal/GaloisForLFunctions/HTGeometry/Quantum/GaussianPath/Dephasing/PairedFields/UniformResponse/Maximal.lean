import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weak bound for the largest symmetric second difference

Disjoint intervals have disjoint ranges of supporting slopes.
A single selection therefore handles every positive radius. -/

open Set Metric MeasureTheory
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
noncomputable section

def steep (f : ℝ → ℝ) (A : ℝ) : Set ℝ :=
  {x | ∃ r > (0:ℝ), A*r^2 < f (x+r)+f (x-r)-2*f x}

def ranges (g : ℝ → ℝ) (p : ℝ × ℝ) := Ioo (g (p.1-p.2)) (g (p.1+p.2))

private theorem disjoint_ranges {g : ℝ → ℝ} (hg : Monotone g)
    {u : Set (ℝ × ℝ)} (hp : ∀ p ∈ u, 0 < p.2)
    (hd : u.PairwiseDisjoint (fun p => closedBall p.1 p.2)) :
    u.PairwiseDisjoint (ranges g) := by
  intro p h q k hne
  have hh := hd h k hne
  change Disjoint (closedBall p.1 p.2) (closedBall q.1 q.2) at hh
  rw [Real.closedBall_eq_Icc,Real.closedBall_eq_Icc] at hh
  have h₁ := hp p h
  have h₂ := hp q k
  apply Ioo_disjoint_Ioo.mpr
  by_cases h' : p.1+p.2 ≤ q.1-q.2
  · exact (min_le_left ..).trans ((hg h').trans (le_max_right ..))
  have h'' : q.1+q.2 ≤ p.1-p.2 := by
    by_contra! he
    refine (disjoint_left.mp hh) (a:=max (p.1-p.2) (q.1-q.2)) ?_ ?_
    · exact ⟨le_max_left ..,max_le (by linarith only [h₁]) (le_of_not_ge h')⟩
    · exact ⟨le_max_right ..,max_le he.le (by linarith only [h₂])⟩
  exact (min_le_right ..).trans ((hg h'').trans (le_max_left ..))

theorem maximal {f g : ℝ → ℝ} {L A : ℝ} (ha : 0 < A)
    (hl : ∀ t, |g t| ≤ L) (hs : ∀ x y, f x + g x*(y-x) ≤ f y) :
    volume (steep f A) ≤ ENNReal.ofReal (16*L/A) := by
  have hg : Monotone g := by
    intro x y h
    rcases h.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact le_of_mul_le_mul_right (by linarith only [hs x y,hs y x]) (sub_pos.mpr hlt)
  let t : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ A*p.2 < g (p.1+p.2)-g (p.1-p.2)}
  have hbound (p : ℝ × ℝ) (hp : p ∈ t) : p.2 ≤ 2*L/A := by
    apply (le_div_iff₀' ha).mpr
    exact hp.2.le.trans (by linarith only [(abs_le.mp (hl (p.1+p.2))).2,
      (abs_le.mp (hl (p.1-p.2))).1])
  obtain ⟨u,hu,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t Prod.fst Prod.snd _ hbound 4 (by norm_num)
  let B (p : ℝ × ℝ) := closedBall p.1 (4*p.2)
  have hsub : steep f A ⊆ ⋃ p ∈ u, B p := by
    rintro x ⟨r,hr,h⟩
    have ht : (x,r) ∈ t := by
      refine ⟨hr,?_⟩
      change A*r < g (x+r)-g (x-r)
      apply lt_of_mul_lt_mul_right _ hr.le
      linarith only [hs (x+r) x,hs (x-r) x,h]
    obtain ⟨p,hp,hsu⟩ := hc (x,r) ht
    exact mem_iUnion₂.mpr ⟨p,hp,hsu (mem_closedBall_self hr.le)⟩
  have hp (p) (h : p ∈ u) : 0 < p.2 := (hu h).1
  have hd' := disjoint_ranges hg hp hd
  have hn (p) (h : p ∈ u) : (ranges g p).Nonempty :=
    exists_between (sub_pos.mp ((mul_pos ha (hp p h)).trans (hu h).2))
  have hcnt := hd'.countable_of_isOpen (fun _ _ => isOpen_Ioo) hn
  have hv : (∑' p : u, volume (ranges g p.val)) ≤ ENNReal.ofReal (2*L) := by
    rw [←measure_biUnion hcnt hd' (fun _ _ => measurableSet_Ioo)]
    have hslice : (⋃ p ∈ u, ranges g p) ⊆ Icc (-L) L := by
      refine iUnion₂_subset fun p _ z hz => ?_
      exact ⟨(abs_le.mp (hl _)).1.trans hz.1.le,hz.2.le.trans (abs_le.mp (hl _)).2⟩
    apply (measure_mono hslice).trans_eq
    rw [Real.volume_Icc,sub_neg_eq_add,two_mul]
  have hj (p : u) : volume (B p.val) ≤ ENNReal.ofReal (8/A) * volume (ranges g p.val) := by
    unfold B
    rw [Real.volume_closedBall,ranges,Real.volume_Ioo,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [(hu p.property).2]
  apply (measure_mono hsub).trans ((measure_biUnion_le volume hcnt B).trans _)
  apply (ENNReal.tsum_le_tsum hj).trans
  rw [ENNReal.tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hv bot_le).trans_eq
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

#print axioms maximal

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
