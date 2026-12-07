import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.MomentBound

/-! # Near-collisions of local-expectation vectors

Only the multiplicity weight of close pairs of distinct order-q multisets
enters the independent-field moment. The tail of that weight over a random
base field is controlled by the small-ball probability of one pair at a
time, with no union over pairs. -/

open Finset Real MeasureTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Multiplicity weight of the pairs of distinct order-q occupation vectors
whose total local expectations are at squared distance below δ. -/
def nearCollisionWeight (w : I → ℝ) (v : J → I → ℝ) (q : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ (univ : Finset I).piAntidiag q, ∑ k ∈ (univ : Finset I).piAntidiag q,
    if p ≠ k ∧ ∑ l, (slopeDifference v p k l)^2<δ then fidelityReplicaMultiplicityWeight w p k else 0

theorem nearCollisionWeight_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : J → I → ℝ) (q : ℕ) (δ : ℝ) :
    0 ≤ nearCollisionWeight w v q δ :=
  sum_nonneg fun p _ => sum_nonneg fun k _ => by
    split_ifs
    · exact fidelityReplicaMultiplicityWeight_nonneg hw p k
    · exact le_rfl

/-- Separated vectors have no near-collisions. -/
theorem nearCollisionWeight_of_separated (w : I → ℝ) {v : J → I → ℝ} {q : ℕ} {δ : ℝ}
    (hsep : slopeSeparated v q δ) : nearCollisionWeight w v q δ=0 :=
  sum_eq_zero fun p hp => sum_eq_zero fun k hk =>
    if_neg fun h => (not_lt.mpr (hsep p hp k hk h.1)) h.2

/-- The moment is its diagonal, the weight of the near-collisions, and one
Gaussian tail for all remaining pairs. -/
theorem collision_slope_moment {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (v : J → I → ℝ) (q : ℕ) (L δ : ℝ) :
    slopeMoment w v q L ≤
      fidelityReplicaPermutationFloor w q+nearCollisionWeight w v q δ+exp (-(L^2*δ)/2) := by
  let W := fidelityReplicaMultiplicityWeight w
  let S := (univ : Finset I).piAntidiag q
  have hterm (p k : I → ℕ) :
      W p k*exp (-(∑ l, (L*slopeDifference v p k l)^2)/2) ≤
        (if p=k then W p p else 0)+
          (if p ≠ k ∧ ∑ l, (slopeDifference v p k l)^2<δ then W p k else 0)+
          W p k*exp (-(L^2*δ)/2) := by
    have hn : 0 ≤ W p k := fidelityReplicaMultiplicityWeight_nonneg hw p k
    have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have hle : W p k*exp (-(∑ l, (L*slopeDifference v p k l)^2)/2) ≤ W p k := by
      apply mul_le_of_le_one_right hn
      rw [exp_le_one_iff]
      have h0 : 0 ≤ ∑ l, (L*slopeDifference v p k l)^2 := sum_nonneg fun l _ => sq_nonneg _
      linarith only [h0]
    have ht : 0 ≤ W p k*exp (-(L^2*δ)/2) := mul_nonneg hn (exp_pos _).le
    by_cases h : p=k
    · subst h
      rw [if_pos rfl,if_neg (fun hh => hh.1 rfl)]
      linarith only [hle,ht]
    · rw [if_neg h,zero_add]
      by_cases hd : ∑ l, (slopeDifference v p k l)^2<δ
      · rw [if_pos ⟨h,hd⟩]
        linarith only [hle,ht]
      · rw [if_neg (fun hh => hd hh.2),zero_add]
        apply mul_le_mul_of_nonneg_left _ hn
        apply exp_le_exp.mpr
        rw [he]
        linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hd) (sq_nonneg L)]
  have hdiag : (∑ p ∈ S, ∑ k ∈ S, if p=k then W p p else 0)=fidelityReplicaPermutationFloor w q := by
    unfold fidelityReplicaPermutationFloor
    apply sum_congr rfl
    intro p hp
    rw [sum_ite_eq S p (fun _ => W p p),if_pos hp]
  have htotal : (∑ p ∈ S, ∑ k ∈ S, W p k)=1 := sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum
  calc
    slopeMoment w v q L ≤ ∑ p ∈ S, ∑ k ∈ S, ((if p=k then W p p else 0)+
        (if p ≠ k ∧ ∑ l, (slopeDifference v p k l)^2<δ then W p k else 0)+
        W p k*exp (-(L^2*δ)/2)) :=
      sum_le_sum fun p _ => sum_le_sum fun k _ => hterm p k
    _ = _ := by
      simp only [sum_add_distrib,←sum_mul]
      rw [hdiag,htotal,one_mul]
      rfl

/-- Conversely the near-collisions at scale δ are damped by at most
exp(-L²δ/2), so the moment is small only if their weight is small. -/
theorem slope_moment_ge_collisions {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : J → I → ℝ) (q : ℕ)
    (L δ : ℝ) :
    fidelityReplicaPermutationFloor w q+exp (-(L^2*δ)/2)*nearCollisionWeight w v q δ ≤
      slopeMoment w v q L := by
  let W := fidelityReplicaMultiplicityWeight w
  let S := (univ : Finset I).piAntidiag q
  have hterm (p k : I → ℕ) :
      (if p=k then W p p else 0)+
          exp (-(L^2*δ)/2)*(if p ≠ k ∧ ∑ l, (slopeDifference v p k l)^2<δ then W p k else 0) ≤
        W p k*exp (-(∑ l, (L*slopeDifference v p k l)^2)/2) := by
    have hn : 0 ≤ W p k := fidelityReplicaMultiplicityWeight_nonneg hw p k
    have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    by_cases h : p=k
    · subst h
      have h0 : (∑ l, (L*slopeDifference v p p l)^2)=0 := by
        simp only [slopeDifference,sub_self,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,sum_const_zero]
      rw [if_pos rfl,if_neg (fun hh => hh.1 rfl),h0,neg_zero,zero_div,exp_zero,mul_one,mul_zero,
        add_zero]
    · rw [if_neg h,zero_add]
      by_cases hd : ∑ l, (slopeDifference v p k l)^2<δ
      · rw [if_pos ⟨h,hd⟩,mul_comm]
        apply mul_le_mul_of_nonneg_left _ hn
        apply exp_le_exp.mpr
        rw [he]
        linarith only [mul_le_mul_of_nonneg_left hd.le (sq_nonneg L)]
      · rw [if_neg (fun hh => hd hh.2),mul_zero]
        exact mul_nonneg hn (exp_pos _).le
  have hdiag : (∑ p ∈ S, ∑ k ∈ S, if p=k then W p p else 0)=fidelityReplicaPermutationFloor w q := by
    unfold fidelityReplicaPermutationFloor
    apply sum_congr rfl
    intro p hp
    rw [sum_ite_eq S p (fun _ => W p p),if_pos hp]
  calc
    _ = ∑ p ∈ S, ∑ k ∈ S, ((if p=k then W p p else 0)+
        exp (-(L^2*δ)/2)*(if p ≠ k ∧ ∑ l, (slopeDifference v p k l)^2<δ then W p k else 0)) := by
      simp only [sum_add_distrib,←mul_sum]
      rw [hdiag]
      rfl
    _ ≤ _ := sum_le_sum fun p _ => sum_le_sum fun k _ => hterm p k

/-- Markov's inequality for a nonnegative combination of indicators of
arbitrary sets: measurable hulls carry the integral. -/
theorem weighted_indicator_tail {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (A : ι → Set α) {c : ℝ} (hc : 0<c) :
    μ.real {x | c<∑ i ∈ s, (A i).indicator (fun _ => a i) x} ≤ (∑ i ∈ s, a i*μ.real (A i))/c := by
  let B (i : ι) := toMeasurable μ (A i)
  let F (x : α) : ℝ := ∑ i ∈ s, (B i).indicator (fun _ => a i) x
  have hB (i : ι) : MeasurableSet (B i) := measurableSet_toMeasurable μ (A i)
  have hF0 (x : α) : 0 ≤ F x := sum_nonneg fun i hi => Set.indicator_nonneg (fun _ _ => ha i hi) x
  have hint (i : ι) : Integrable ((B i).indicator fun _ : α => a i) μ :=
    (integrable_const (a i)).indicator (hB i)
  have hsub : {x | c<∑ i ∈ s, (A i).indicator (fun _ => a i) x} ⊆ {x | c ≤ F x} := by
    intro x hx
    have hx' : c<∑ i ∈ s, (A i).indicator (fun _ => a i) x := hx
    refine hx'.le.trans (sum_le_sum fun i hi => ?_)
    by_cases hxA : x ∈ A i
    · rw [Set.indicator_of_mem hxA,Set.indicator_of_mem (subset_toMeasurable μ (A i) hxA)]
    · rw [Set.indicator_of_notMem hxA]
      exact Set.indicator_nonneg (fun _ _ => ha i hi) x
  have hm := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ hF0)
    (integrable_finsetSum s fun i _ => hint i) c
  have hI : ∫ x, F x ∂μ=∑ i ∈ s, a i*μ.real (A i) := by
    rw [integral_finsetSum s fun i _ => hint i]
    apply sum_congr rfl
    intro i _
    rw [integral_indicator_const _ (hB i),smul_eq_mul,mul_comm,measureReal_def,measureReal_def,
      measure_toMeasurable]
  rw [le_div_iff₀ hc]
  calc
    _ ≤ μ.real {x | c ≤ F x}*c := mul_le_mul_of_nonneg_right (measureReal_mono hsub) hc.le
    _ = c*μ.real {x | c ≤ F x} := mul_comm _ _
    _ ≤ _ := hm.trans_eq hI

/-- Mean probability, under the multiplicity weights, that a pair of
distinct order-q occupation vectors is a near-collision. -/
def meanCollisionProbability {α : Type*} [MeasurableSpace α] (μ : Measure α) (w : I → ℝ)
    (v : α → J → I → ℝ) (q : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ (univ : Finset I).piAntidiag q, ∑ k ∈ (univ : Finset I).piAntidiag q,
    if p ≠ k then fidelityReplicaMultiplicityWeight w p k*
      μ.real {x | ∑ l, (slopeDifference (v x) p k l)^2<δ} else 0

/-- The total near-collision weight exceeds c with probability at most the
mean collision probability divided by c. No union over pairs is taken. -/
theorem near_collision_tail_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (v : α → J → I → ℝ) (q : ℕ) (δ : ℝ) {c : ℝ} (hc : 0<c) :
    μ.real {x | c<nearCollisionWeight w (v x) q δ} ≤ meanCollisionProbability μ w v q δ/c := by
  let W := fidelityReplicaMultiplicityWeight w
  let S := (univ : Finset I).piAntidiag q
  let P := (S ×ˢ S).filter fun z : (I → ℕ) × (I → ℕ) => z.1 ≠ z.2
  let A (z : (I → ℕ) × (I → ℕ)) : Set α := {x | ∑ l, (slopeDifference (v x) z.1 z.2 l)^2<δ}
  have hW (z : (I → ℕ) × (I → ℕ)) : 0 ≤ W z.1 z.2 := fidelityReplicaMultiplicityWeight_nonneg hw _ _
  have hweight (x : α) : nearCollisionWeight w (v x) q δ=
      ∑ z ∈ P, (A z).indicator (fun _ => W z.1 z.2) x := by
    unfold nearCollisionWeight
    rw [←sum_product' S S fun p k => if p ≠ k ∧ ∑ l, (slopeDifference (v x) p k l)^2<δ then
      fidelityReplicaMultiplicityWeight w p k else 0,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : z.1 ≠ z.2
    · rw [if_pos hz]
      by_cases hx : ∑ l, (slopeDifference (v x) z.1 z.2 l)^2<δ
      · rw [if_pos ⟨hz,hx⟩,Set.indicator_of_mem (show x ∈ A z from hx)]
      · rw [if_neg (fun hh => hx hh.2),Set.indicator_of_notMem (show x ∉ A z from hx)]
    · rw [if_neg hz,if_neg (fun hh => hz hh.1)]
  have hmean : meanCollisionProbability μ w v q δ=∑ z ∈ P, W z.1 z.2*μ.real (A z) := by
    unfold meanCollisionProbability
    rw [←sum_product' S S fun p k => if p ≠ k then fidelityReplicaMultiplicityWeight w p k*
      μ.real {x | ∑ l, (slopeDifference (v x) p k l)^2<δ} else 0,sum_filter]
  have htail := weighted_indicator_tail μ P (fun z => W z.1 z.2) (fun z _ => hW z) A hc
  simp only [hweight]
  rw [hmean]
  exact htail

/-- A common bound for the collision probabilities of all pairs bounds
their mean. -/
theorem meanCollisionProbability_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (v : α → J → I → ℝ) (q : ℕ) (δ : ℝ)
    {ψ : ℝ} (hψ : 0 ≤ ψ)
    (hball : ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q, p ≠ k →
      μ.real {x | ∑ l, (slopeDifference (v x) p k l)^2<δ} ≤ ψ) :
    meanCollisionProbability μ w v q δ ≤ ψ := by
  let W := fidelityReplicaMultiplicityWeight w
  let S := (univ : Finset I).piAntidiag q
  calc
    meanCollisionProbability μ w v q δ ≤ ∑ p ∈ S, ∑ k ∈ S, W p k*ψ :=
      sum_le_sum fun p hp => sum_le_sum fun k hk => by
        have hn : 0 ≤ W p k := fidelityReplicaMultiplicityWeight_nonneg hw p k
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hball p hp k hk h) hn
        · exact mul_nonneg hn hψ
    _ = ψ := by
      simp only [←sum_mul]
      rw [sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum,one_mul]

#print axioms collision_slope_moment
#print axioms slope_moment_ge_collisions
#print axioms near_collision_tail_mean
#print axioms meanCollisionProbability_le
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge