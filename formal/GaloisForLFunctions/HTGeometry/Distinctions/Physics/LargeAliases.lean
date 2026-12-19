import GaloisForLFunctions.HTGeometry.Distinctions.Physics.InteractionPulse
import GaloisForLFunctions.RHTower.CCM.CCMPrimePoleFiniteCoherence

/-!
# Arbitrarily strong interactions can be hidden on every finite schedule

The common denominator in simultaneous approximation is now a coupling
multiplier. This gives one perturbation working simultaneously for every
labelled population, every background and every interaction face.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling Real _root_.HTGeometry

/-- An explicit multiplier bounded solely by the number of dates and
requested accuracy. It works for every binary perturbation. -/
theorem approximate_coupling (T : Finset ℝ) (B : ℝ) (Q : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (Q+1)^T.card ∧
      ∀ t ∈ T, |sin (t * (n * B) / 2)| ≤ π / (Q+1 : ℝ) := by
  let e := Fintype.equivFin (↥T)
  let x := fun i => (e.symm i : ℝ) * B / (2 * π)
  obtain ⟨n,h,l,r,m⟩ := _root_.RHTower.exists_fin_simultaneous_integer_approximation_quantitative
    (Q := Q) x
  refine ⟨n,h,by simpa only [Fintype.card_coe] using l,fun t a => ?_⟩
  let i := e ⟨t,a⟩
  have g : π * (n * x i) = t * (n * B) / 2 := by
    have d : (e.symm i : ℝ) = t := by simp [i]
    unfold x
    rw [d]
    field_simp
  have b := norm_ee_sub_one_le_two_pi_mul_of_integer_approximation _ (m i)
  rw [norm_ee_sub_one,g,← mul_div_assoc,mul_one,mul_div_assoc (2:ℝ) π] at b
  linarith only [b]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most (Q+1)^d times the starting scale suffices, where d is
the number of dates. The flat-background loss is quadratic. -/
theorem large_aliases (T : Finset ℝ) (B : ℝ) (Q : ℕ) :
    ∃ r : ℝ, B < r ∧ 0 < r ∧ r ≤ (((Q+1)^T.card : ℕ) : ℝ) * (|B|+1) ∧
      ∀ t ∈ T, ∀ s : Finset V, ∀ w, Probability w →
        (∀ E : Finset V → ℝ, |snapshot w (addTerm E s r) t - snapshot w E t| ≤ π/(Q+1 : ℝ)) ∧
        |snapshot w (addTerm (fun _ => 0) s r) t - 1| ≤ (π/(Q+1 : ℝ))^2 := by
  obtain ⟨n,p,l,h⟩ := approximate_coupling T (|B|+1) Q
  have b : 0 < |B|+1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have a : |B|+1 ≤ n*(|B|+1) := by
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr p) b.le)
  refine ⟨n*(|B|+1),lt_of_lt_of_le (by linarith only [le_abs_self B]) a,b.trans_le a,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) b.le,fun t c s w hw => ?_⟩
  simp only [snapshot_eq]
  constructor
  · intro E
    exact (shift_bound hw E (fun i => s ⊆ i) _ _).trans (h t c)
  have f := flat_shift_bound hw (fun i => s ⊆ i) (n*(|B|+1)) t
  rw [flat_survival hw] at f
  exact f.trans
    (sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (h t c))

/-- Every positive tolerance is defeated by a single large coupling
that is independent of the face, the model and all tested preparations. -/
theorem no_uniform_tolerance (T : Finset ℝ) (B : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ r : ℝ, B < r ∧ 0 < r ∧
      ∀ K : Finset (Finset V), ∀ s ∉ K, ∀ E, Fits K E →
        ¬Fits K (addTerm E s r) ∧
        ∀ t ∈ T, ∀ w, Probability w → |snapshot w (addTerm E s r) t - snapshot w E t| < ε := by
  obtain ⟨Q,h⟩ := exists_nat_gt (π/ε)
  have small : π/(Q+1 : ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < Q + 1)).mpr
    linarith only [(div_lt_iff₀ p).mp h,p]
  obtain ⟨r,b,q,_,e⟩ := large_aliases (V := V) T B Q
  refine ⟨r,b,q,fun K s n E old => ⟨fun new => ?_,fun t a w hw =>
    ((e t a s w hw).1 E).trans_lt small⟩⟩
  have bad := (fits_iff _ _).mp new s n
  rw [addTerm_detuning,(fits_iff _ _).mp old s n,if_pos rfl,zero_add] at bad
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) q.ne' bad

#print axioms approximate_coupling
#print axioms large_aliases
#print axioms no_uniform_tolerance

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
