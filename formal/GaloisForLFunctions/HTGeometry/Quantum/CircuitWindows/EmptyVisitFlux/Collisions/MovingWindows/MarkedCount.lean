import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.WindowCounts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.MarkedEntries

/-! # Finite-record discrepancy for marked physical spectral collisions -/
open Finset Set Real
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
open SharpOccupation SpectralGapMass.Bulk ReturnExcursions.OriginalWait.PrecisionResponse
open private beatDates mem_beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
open private pair_facts from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.GaussianLaw
open private beat_card from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.WindowCounts
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Distinct positive turn dates for a specified set of ordered level pairs. -/
def markedCollisions (E : I→ℝ) (S : Finset (I×I)) (T : ℝ) : Finset ℝ :=
  let w (i) := E i/(2*π)
  S.biUnion fun p => beatDates (w p.1-w p.2) T

/-- Distinct marked turns in the half-open record (a,b]. -/
def markedWindow (E : I→ℝ) (S : Finset (I×I)) (a b : ℝ) : Finset ℝ :=
  markedCollisions E S b \ markedCollisions E S a

omit [Fintype I] [DecidableEq I] in
private theorem mem_marked (E : I→ℝ) (S : Finset (I×I)) {T t : ℝ} (hT : 0 ≤ T) :
    let w (i) := E i/(2*π)
    t∈markedCollisions E S T ↔ 0<t ∧ t ≤ T ∧ ∃ p∈S, w p.2 < w p.1 ∧ flow w t p.1=flow w t p.2 := by
  intro w
  constructor
  · intro ht
    obtain ⟨p,hp,hb⟩ := mem_biUnion.mp ht
    have hh := pair_facts w p.1 p.2 hT hb
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    have hpos : 0<w p.1-w p.2 := sub_pos.mpr hh.1
    have hl : (j:ℝ) ≤ T*(w p.1-w p.2) := by
      have h := (Nat.cast_le.mpr (mem_Icc.mp hj).2 : (j:ℝ) ≤ _).trans
        (Nat.floor_le (mul_nonneg hT (le_max_left ..)))
      rwa [max_eq_right hpos.le] at h
    exact ⟨hh.2.1,he ▸ (div_le_iff₀ hpos).mpr hl,p,hp,hh.1,hh.2.2⟩
  · rintro ⟨ht,hb,p,hp,hg,he⟩
    exact mem_biUnion.mpr ⟨p,hp,mem_beatDates w hg ht hb he⟩

omit [Fintype I] [DecidableEq I] in
/-- The time mark records a genuine equality of the two physical phases. -/
theorem mem_markedWindow (E : I→ℝ) (S : Finset (I×I)) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let w (i) := E i/(2*π)
    t∈markedWindow E S a b ↔ a<t ∧ t ≤ b ∧ ∃ p∈S, w p.2<w p.1 ∧ flow w t p.1=flow w t p.2 := by
  intro w
  have hA := mem_marked E S (t:=t) ha
  have hB := mem_marked E S (t:=t) (ha.trans hab)
  dsimp only at hA hB
  rw [markedWindow,Finset.mem_sdiff,hB,hA]
  constructor
  · rintro ⟨⟨ht,hb,hm⟩,hh⟩
    exact ⟨lt_of_not_ge (fun h => hh ⟨ht,h,hm⟩),hb,hm⟩
  · rintro ⟨h,hb,hm⟩
    exact ⟨⟨ha.trans_lt h,hb,hm⟩,fun hh => h.not_ge hh.2.1⟩

/-- Every selected positive gap contributes its integer number of turns.
Independent relative energies exclude any overlap between pair clocks. -/
theorem marked_floor_sum (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (S : Finset (I×I))
    {T : ℝ} (hT : 0 ≤ T) : (markedCollisions E S T).card =
      ∑ p∈S, ⌊T*(max 0 (E p.1-E p.2)/(2*π))⌋₊ := by
  let w (i) := E i/(2*π)
  have hdis : (↑S : Set (I×I)).PairwiseDisjoint (fun p => beatDates (w p.1-w p.2) T) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨hg,hp,he⟩ := pair_facts w p.1 p.2 hT ht
    obtain ⟨hg',_,he'⟩ := pair_facts w q.1 q.2 hT ht'
    exact hpq (unique_positive_collision E hi t hp p.1 p.2 q.1 q.2
      ((div_lt_div_iff_of_pos_right two_pi_pos).mp hg)
      ((div_lt_div_iff_of_pos_right two_pi_pos).mp hg') he he')
  change (S.biUnion (fun p => beatDates (w p.1-w p.2) T)).card=_
  rw [Finset.card_biUnion hdis]
  simp only [w,beat_card,←sub_div,←max_div_div_right two_pi_pos.le,zero_div]

private theorem cumulative_error (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (S : Finset (I×I))
    {T : ℝ} (hT : 0 ≤ T) :
    T*selectedRate E S-((markedCollisions E S T).card:ℝ) ∈ Icc (0:ℝ) (S.card:ℝ) := by
  let g (p : I×I) := max 0 (E p.1-E p.2)/(2*π)
  have hn (p : I×I) : 0 ≤ T*g p := mul_nonneg hT (div_nonneg (le_max_left ..) two_pi_pos.le)
  rw [marked_floor_sum E hi S hT,Nat.cast_sum,selectedRate,mul_sum,←sum_sub_distrib]
  refine ⟨sum_nonneg (fun p _ => sub_nonneg.mpr (Nat.floor_le (hn p))),?_⟩
  have h := sum_le_sum (s:=S) (g:=fun _ => (1:ℝ)) (fun p _ =>
    (show T*g p-(⌊T*g p⌋₊:ℝ) ≤ 1 by linarith only [Nat.lt_floor_add_one (T*g p)]))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h

/-- One turn per selected pair bounds discrepancy at every observation origin. -/
theorem marked_discrepancy (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (S : Finset (I×I))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |((markedWindow E S a b).card:ℝ)-(b-a)*selectedRate E S| ≤ S.card := by
  have hsub : markedCollisions E S a ⊆ markedCollisions E S b := by
    intro t ht
    obtain ⟨hp,hl,hh⟩ := (mem_marked E S ha).mp ht
    exact (mem_marked E S (ha.trans hab)).mpr ⟨hp,hl.trans hab,hh⟩
  have h₁ := cumulative_error E hi S ha
  have h₂ := cumulative_error E hi S (ha.trans hab)
  rw [markedWindow,card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub),sub_mul]
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₂.1,h₁.2]⟩

#print axioms mem_markedWindow
#print axioms marked_discrepancy
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
