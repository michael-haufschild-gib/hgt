import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarResponse
import GaloisForLFunctions.HTGeometry.WeakInteractionRecurrenceSingularityLaw

/-!
# Exact moment response at arbitrarily weak coupling

Keep every old interaction coefficient unchanged. A common positive
rational scaling of all newly added coefficients preserves independence.
Thus arbitrarily weak operator perturbations give the full strict scalar
response as soon as their first distinguishing face becomes visible.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V] {K L : Finset (Finset V)}
  {c d : Finset V → ℝ}

/-- Leave old terms fixed and rescale every available new one by the
same positive rational. Every finite subfamily remains independent. -/
theorem scale_missing (K : Finset (Finset V)) (hc : LinearIndependent ℚ c)
    {r : ℚ} (p : 0 < r) :
    ∃ d, LinearIndependent ℚ d ∧ (∀ t ∈ K, d t = c t) ∧
      ∀ t ∉ K, d t = (r : ℝ) * c t := by
  let f : Finset V → ℚˣ := fun t => if t ∈ K then 1 else Units.mk0 r p.ne'
  refine ⟨f • c,hc.units_smul f,?_,?_⟩
  · intro t h
    simp [f,h]
  intro t n
  simp [f,n,Units.smul_def,Rat.smul_def]

private theorem scale_change (h : K ⊆ L) {r : ℚ} (old : ∀ t ∈ K, d t = c t)
    (new : ∀ t ∉ K, d t = (r : ℝ) * c t) (x : Finset V) :
    energy L d x - energy K c x = (r : ℝ) * (energy L c x - energy K c x) := by
  have a : energy K c x = energy K d x := by
    apply sum_congr rfl
    intro t b
    rw [old t b]
  conv_lhs =>
    rhs
    rw [a]
  unfold energy
  rw [← sum_sdiff_eq_sub h,← sum_sdiff_eq_sub h,mul_sum]
  apply sum_congr rfl
  intro t b
  rw [new t (mem_sdiff.mp b).2]
  split
  · rfl
  exact (mul_zero _).symm

variable [Fintype V]

/-- Every old interaction is held fixed. The conclusion is uniform
over all replica orders and positive preparations. -/
theorem weak_scalar_drop (hK : Hereditary K) (hL : Hereditary L) (h : K ⊆ L)
    (hc : LinearIndependent ℚ c) {ε : ℝ} (p : 0 < ε) :
    ∃ d : Finset V → ℝ, LinearIndependent ℚ d ∧ (∀ s ∈ K, d s = c s) ∧
      ‖_root_.RHTower.finiteIndexDiagonalHamiltonian (energy L d) -
        _root_.RHTower.finiteIndexDiagonalHamiltonian (energy K c)‖ < ε ∧
      ∀ w : Finset V → ℝ, (∀ x, 0 < w x) → ∀ m : ℕ,
        (fidelityReplicaCollisionMass w (energy L d) m <
          fidelityReplicaCollisionMass w (energy K c) m ↔
          ∃ s ∈ L, s ∉ K ∧ Visible m s) := by
  obtain ⟨B,b⟩ := (Set.finite_range (fun x => |energy L c x - energy K c x|)).bddAbove
  have t : 0 < |B| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨r,a,l⟩ := exists_pos_rat_lt (div_pos p t)
  obtain ⟨d,hd,old,new⟩ := scale_missing K hc a
  refine ⟨d,hd,old,?_,fun _ hw => hereditary_moment_drop hK hL h hc hd hw⟩
  have rp : 0 < (r : ℝ) := Rat.cast_pos.mpr a
  refine lt_of_le_of_lt (finiteIndexDiagonalHamiltonian_norm_sub_le _ _ _
    (mul_pos rp t).le ?_) ((lt_div_iff₀ t).mp l)
  intro x
  rw [scale_change h old new,abs_mul,abs_of_pos rp]
  apply mul_le_mul_of_nonneg_left _ rp.le
  exact (b ⟨x,rfl⟩).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))

#print axioms scale_missing
#print axioms weak_scalar_drop

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
