import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.GaussianActions
import GaloisForLFunctions.HTGeometry.FiniteWindowReplicaCollisionResolution
import GaloisForLFunctions.HTGeometry.FiniteGridCoherenceMoment

/-! # Separated local-expectation vectors bound the independent-field moment

The independent-field moment sums a Gaussian of the Euclidean distance
between the total local-expectation vectors of two order-q multisets of
levels. If distinct multisets are separated, only the diagonal survives. -/

open Finset Real
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Distinct order-q occupation vectors have total local expectations at
squared Euclidean distance at least δ. -/
def slopeSeparated (v : J → I → ℝ) (q : ℕ) (δ : ℝ) : Prop :=
  ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q, p ≠ k →
    δ ≤ ∑ l, (slopeDifference v p k l)^2

/-- Every zero-sum combination of the level vectors has squared length at
least κ times the squared length of its coefficients. This is a lower
bound for the singular values of the differences of the level vectors. -/
def affinelyConditioned (v : J → I → ℝ) (κ : ℝ) : Prop :=
  ∀ c : I → ℝ, ∑ i, c i = 0 → κ*∑ i, (c i)^2 ≤ ∑ l, (∑ i, c i*v l i)^2

/-- Under separation the moment is its diagonal plus one Gaussian tail.
The off-diagonal weights sum to at most one at every replica order. -/
theorem separated_slope_moment {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (v : J → I → ℝ) (q : ℕ) (L : ℝ) {δ : ℝ} (hsep : slopeSeparated v q δ) :
    slopeMoment w v q L ≤ fidelityReplicaPermutationFloor w q+exp (-(L^2*δ)/2) := by
  let W := fidelityReplicaMultiplicityWeight w
  let S := (univ : Finset I).piAntidiag q
  have hterm (p k : I → ℕ) (hp : p ∈ S) (hk : k ∈ S) :
      W p k*exp (-(∑ l, (L*slopeDifference v p k l)^2)/2) ≤
        (if p=k then W p p else 0)+W p k*exp (-(L^2*δ)/2) := by
    have hn : 0 ≤ W p k := fidelityReplicaMultiplicityWeight_nonneg hw p k
    by_cases h : p=k
    · subst h
      have h0 : (∑ l, (L*slopeDifference v p p l)^2)=0 := by
        simp only [slopeDifference,sub_self,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,sum_const_zero]
      rw [if_pos rfl,h0,neg_zero,zero_div,exp_zero,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hn (exp_pos _).le)
    · rw [if_neg h,zero_add]
      apply mul_le_mul_of_nonneg_left _ hn
      apply exp_le_exp.mpr
      have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (hsep p hp k hk h) (sq_nonneg L)]
  have hdiag : (∑ p ∈ S, ∑ k ∈ S, if p=k then W p p else 0)=fidelityReplicaPermutationFloor w q := by
    unfold fidelityReplicaPermutationFloor
    apply sum_congr rfl
    intro p hp
    rw [sum_ite_eq S p (fun _ => W p p),if_pos hp]
  have htotal : (∑ p ∈ S, ∑ k ∈ S, W p k)=1 := sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum
  calc
    slopeMoment w v q L ≤ ∑ p ∈ S, ∑ k ∈ S, ((if p=k then W p p else 0)+W p k*exp (-(L^2*δ)/2)) :=
      sum_le_sum fun p hp => sum_le_sum fun k hk => hterm p k hp hk
    _ = _ := by
      simp only [sum_add_distrib,←sum_mul]
      rw [hdiag,htotal,one_mul]

private theorem one_le_sq_sub {a b : ℕ} (h : a ≠ b) : (1:ℝ) ≤ ((a:ℝ)-b)^2 := by
  have hz : ((a:ℤ)-b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have h1 : (1:ℤ) ≤ ((a:ℤ)-b)^2 := by linarith only [sq_pos_of_ne_zero hz]
  exact_mod_cast h1

/-- Two occupation vectors of equal order differ in at least two levels.
Affine conditioning therefore separates all orders at once. -/
theorem slopeSeparated_of_conditioned {v : J → I → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hc : affinelyConditioned v κ) (q : ℕ) : slopeSeparated v q (2*κ) := by
  intro p hp k hk hne
  let c : I → ℝ := fun i => (p i:ℝ)-k i
  have hpS : ∑ i, p i=q := (mem_piAntidiag.mp hp).1
  have hkS : ∑ i, k i=q := (mem_piAntidiag.mp hk).1
  have hzero : ∑ i, c i=0 := by
    simp only [c,sum_sub_distrib]
    rw [←Nat.cast_sum,←Nat.cast_sum,hpS,hkS,sub_self]
  have hdiff (l : J) : slopeDifference v p k l=∑ i, c i*v l i := by
    simp only [slopeDifference,replicaMultiplicityEnergy,c,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨i₀,h₀⟩ : ∃ i, p i ≠ k i := Function.ne_iff.mp hne
  obtain ⟨i₁,h₁,h₁'⟩ : ∃ i, i ≠ i₀ ∧ p i ≠ k i := by
    by_contra hcon
    push Not at hcon
    have he : ∑ i ∈ univ.erase i₀, p i=∑ i ∈ univ.erase i₀, k i :=
      sum_congr rfl fun i hi => hcon i (ne_of_mem_erase hi)
    have hp' : p i₀+∑ i ∈ univ.erase i₀, p i=∑ i, p i := add_sum_erase univ p (mem_univ i₀)
    have hk' : k i₀+∑ i ∈ univ.erase i₀, k i=∑ i, k i := add_sum_erase univ k (mem_univ i₀)
    rw [he] at hp'
    exact h₀ (by omega)
  have hnorm : 2 ≤ ∑ i, (c i)^2 := by
    have hsub : ∑ i ∈ ({i₀,i₁} : Finset I), (c i)^2 ≤ ∑ i, (c i)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
    rw [sum_pair h₁.symm] at hsub
    linarith only [hsub,one_le_sq_sub h₀,one_le_sq_sub h₁']
  calc
    2*κ ≤ κ*∑ i, (c i)^2 := by nlinarith only [hκ,hnorm]
    _ ≤ ∑ l, (∑ i, c i*v l i)^2 := hc c hzero
    _ = _ := by simp only [hdiff]

/-- Uniform weights on r levels have diagonal at most q!/r^q. -/
theorem uniform_permutation_floor (hI : 0 < Fintype.card I) (q : ℕ) :
    fidelityReplicaPermutationFloor (fun _ : I => ((Fintype.card I:ℝ))⁻¹) q ≤
      (q.factorial:ℝ)/(Fintype.card I:ℝ)^q := by
  have hr : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr hI
  apply (fidelityReplicaPermutationFloor_le_factorial_mul_sqMoment
    (fun _ => (inv_pos.mpr hr).le) q).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,←inv_pow]
  congr 2
  field_simp

#print axioms separated_slope_moment
#print axioms slopeSeparated_of_conditioned
#print axioms uniform_permutation_floor
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
