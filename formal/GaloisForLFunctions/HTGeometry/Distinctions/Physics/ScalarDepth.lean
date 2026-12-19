import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarInverse
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarResponse
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SinglePreparation

/-!
# The first scalar distinguishing order

For a fixed distinguishable pair there is a least absolute profile
distinguishing it. No bound in the number of labels alone is possible.
Even at three levels every prescribed positive cutoff occurs, with a
strict scalar separation at every later order for every positive state.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Scalar

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  {E F : X → ℝ}

/-- First scalar difference for an arbitrary fixed pair. Every lower
order is blind for every preparation, even one chosen after seeing E and F. -/
theorem first_scalar_difference
    (h : ¬∃ σ, ∀ z, z ∈ projectiveSpectralRelationLattice E ↔
      signed σ z ∈ projectiveSpectralRelationLattice F) :
    ∃ d : ℕ, 0 < d ∧
      (∃ z, variation z = 2 * d ∧ signCount (observable E) z ≠ signCount (observable F) z) ∧
      (∀ N, (∀ m ≤ N, ∀ w, Preparation w → SameLimit E F w m) ↔ N < d) ∧
      (∀ w, Preparation w → UniversalAt w d → ¬SameLimit E F w d) := by
  let D (k : ℕ) := ∃ z, variation z = 2 * k ∧
    signCount (observable E) z ≠ signCount (observable F) z
  have even (z : X → ℤ) (n : signCount (observable E) z ≠ signCount (observable F) z) :
      ∃ k, variation z = 2 * k := by
    by_contra f
    exact n ((signCount_zero _ f).trans (signCount_zero _ f).symm)
  have witness : ∃ d, D d := by
    by_contra n
    apply h
    refine (all_counts_iff (A := observable E) (B := observable F)).mp ?_
    intro z
    by_contra a
    obtain ⟨k,b⟩ := even z a
    exact n ⟨k,z,b,a⟩
  let d := Nat.find witness
  obtain ⟨z,e,a⟩ := Nat.find_spec witness
  have nz : 0 < d := by
    by_contra! f
    have r : variation z = 0 := by change variation z = 2 * d at e; omega
    have q := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => (z i).natAbs)
      (fun _ _ => Nat.zero_le _)).mp r
    have t : z = 0 := by
      funext i
      have b := q i (mem_univ _)
      change z i = (0 : ℤ)
      omega
    have zero (σ : X → Bool) : signed σ 0 = 0 := by funext i; simp [signed]
    simp [t,signCount,zero,Scalar.indicator,Accept] at a
  have rule (N : ℕ) : (∀ m ≤ N, ∀ w, Preparation w → SameLimit E F w m) ↔ N < d := by
    rw [scalar_inverse]
    constructor
    · intro p
      exact lt_of_not_ge fun k => a (p z (e.trans_le (Nat.mul_le_mul_left 2 k)))
    intro k y b
    by_contra n
    obtain ⟨t,c⟩ := even y n
    have dmin : d ≤ t := Nat.find_min' witness ⟨y,c,n⟩
    omega
  refine ⟨d,nz,⟨z,e,a⟩,rule,fun w _ s q => ?_⟩
  apply (lt_irrefl d)
  apply (rule d).mp
  intro m r
  rcases r.eq_or_lt with u | v
  · subst m
    exact (s E F).mp q
  exact (rule m).mpr v m le_rfl

/-- Every positive order occurs as the sharp scalar cutoff already
on three labels. Every positive population detects all subsequent orders. -/
theorem scalar_three_levels (d : ℕ) (p : 0 < d) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (m : ℕ) :
    (SameLimit independentThreeLevelSpectrum (delayedThreeLevelSpectrum d) w m ↔ m < d) ∧
    (fidelityReplicaCollisionMass w independentThreeLevelSpectrum m <
      fidelityReplicaCollisionMass w (delayedThreeLevelSpectrum d) m ↔ d ≤ m) := by
  have sub (z : Fin 3 → ℤ) (h : ResolvedReplicaDetects independentThreeLevelSpectrum m z) :
      ResolvedReplicaDetects (delayedThreeLevelSpectrum d) m z := by
    have e := (independentThreeLevel_resolvedReplicaDetects_iff_eq_zero m z).mp h
    refine ⟨h.1,?_⟩
    rw [e]
    simp [finiteTorusCharacterDetuning]
  have q := scalar_comparison hw sub
  have r : ResolvedReplicaDetects independentThreeLevelSpectrum m =
      ResolvedReplicaDetects (delayedThreeLevelSpectrum d) m ↔ m < d := by
    constructor
    · intro eq
      by_contra! n
      have e := (delayedThreeLevelRelation_detected_iff d m p).mpr n
      rw [← eq] at e
      exact delayedThreeLevelRelation_ne_zero d
        ((independentThreeLevel_resolvedReplicaDetects_iff_eq_zero _ _).mp e)
    intro n
    funext z
    exact propext ((independentThreeLevel_resolvedReplicaDetects_iff_eq_zero _ _).trans
      (resolvedReplicaDetects_delayedThreeLevel_iff_eq_zero_of_lt d m p n z).symm)
  constructor
  · rw [same_limit_iff,q.2,r]
  rw [lt_iff_le_and_ne,and_iff_right q.1,Ne,q.2,r,not_lt]

#print axioms first_scalar_difference
#print axioms scalar_three_levels

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
