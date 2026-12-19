import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationClock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationOverlap
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationExponent
import GaloisForLFunctions.HTGeometry.UniformObservations.GeometricFactors

/-!
# Clock data from minimum extension sizes

Exclusion geometry, a single anonymous partition and a nonzero branch
of the splitter recognize exactly the same cuts. Requiring costs to add
on the first description already selects the logarithmic clock.
Its recurrence exponent counts possible irreducible first cuts.
Overlapping endpoint clocks account for the exact loss of additivity.
-/

open Finset Filter
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry UniformObservations
open Exclusion.Geometry

theorem minimum_iff (n a b : ℕ+) : Combines a.val b.val n.val ↔ Exhibits n a b := by
  rw [combines_iff,exhibits_iff]
  exact ⟨fun p => PNat.coe_injective (p.2.2.symm.trans (PNat.mul_coe a b).symm),
    by rintro rfl; exact ⟨a.pos,b.pos,(PNat.mul_coe a b).symm⟩⟩

theorem minimum_iff_branch (n a b : ℕ+) :
    Combines a.val b.val n.val ↔ 0 < histogram n a.val b.val := by
  rw [minimum_iff,histogram_pos_iff]

theorem join_eq_compose (a b : ℕ+) : Exclusion.joinSize a b = compose a b :=
  (Exclusion.joinSize_eq _ _).trans (compose_eq _ _).symm

/-- Increasing the number of alternatives cannot reduce the cost. The
cost of the least extension is the sum of the costs of the two cliques. -/
def WedgeCost (p : ℕ+ → ℝ) : Prop :=
  Monotone p ∧ ∀ n a b : ℕ+, Combines a.val b.val n.val → p n = p a + p b

theorem wedge_cost_iff (p : ℕ+ → ℝ) : WedgeCost p ↔ Consistent p := by
  unfold WedgeCost Consistent
  simp only [minimum_iff_branch,Function.Embedding.nonempty_iff_card_le,Fintype.card_fin]
  exact ⟨fun h => ⟨fun _ _ a => h.1 a,h.2⟩, fun h => ⟨fun _ _ => h.1 _ _,h.2⟩⟩

theorem calibration (p : ℕ+ → ℝ) :
    WedgeCost p ↔ ∃! c : ℝ, 0 ≤ c ∧ ∀ n, p n = c * Real.log (n.val : ℝ) := by
  rw [wedge_cost_iff,consistent_iff]
  simp only [measuredEnergy_eq,energy]

/-- The geometric experiment can count these distinct sizes without
following any full route of successive cuts or observing a flow. -/
def firstSplits (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => Atomic p ∧ ∃ k, Combines p k n

theorem splits_eq (n : ℕ) : firstSplits n = n.primeFactors := by
  ext p
  simp only [firstSplits,mem_filter,mem_range,Nat.lt_succ_iff,atomic_iff,
    combines_iff,Nat.mem_primeFactors]
  constructor
  · rintro ⟨_,h,k,hp,hk,rfl⟩
    exact ⟨h,⟨k,rfl⟩,(Nat.mul_pos hp hk).ne'⟩
  · rintro ⟨h,e,nz⟩
    have pos := Nat.pos_of_ne_zero nz
    refine ⟨Nat.le_of_dvd pos e,h,?_⟩
    obtain ⟨k,rfl⟩ := e
    exact ⟨k,h.pos,Nat.pos_of_mul_pos_left pos,rfl⟩

theorem recurrence_from_minima (d : ℕ) :
    (∃ S : Table (Fin (d+1)), Optimal S) ∧
    ∀ S : Table (Fin (d+1)), Optimal S →
      projectiveTemporalRank (packet S 0) = (firstSplits (d+1)).card ∧
      ((∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔ (firstSplits (d+1)).card ≤ 1) ∧
      Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (packet S 0) ε) /
        Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((firstSplits (d+1)).card : ℝ)) := by
  rw [splits_eq]
  exact recurrence_from_observations d

variable (X Y : Type*) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem count_rank :
    (densities X).card = 2 ^ Module.finrank ℚ (rates X) := by
  rw [densities_card,rates_rank,atom_count]

theorem exponent_rank : observedExponent X = (Module.finrank ℚ (rates X) : ℝ) := by
  rw [observedExponent_eq,rates_rank]

theorem exponent_balance :
    observedExponent (X × Y) + (Module.finrank ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) : ℝ) =
      observedExponent X + observedExponent Y := by
  rw [exponent_rank,exponent_rank,exponent_rank,← Nat.cast_add,← Nat.cast_add,rank_balance]

theorem density_balance :
    (densities X).card * (densities Y).card =
      (densities (X × Y)).card * 2 ^ Module.finrank ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) := by
  rw [count_rank,count_rank,count_rank,← pow_add,← pow_add,rank_balance]

theorem joint_iff_distinct_counts :
    JointCoordinates X Y ↔
      (densities (X × Y)).card = (densities X).card * (densities Y).card := by
  rw [joint_iff_additive_rank,count_rank,count_rank,count_rank,← pow_add,
    Nat.pow_right_inj (by decide : 1 < (2 : ℕ))]

theorem shared_splits :
    Module.finrank ℚ (rates X ⊓ rates Y : Submodule ℚ ℝ) =
      (firstSplits (Fintype.card X) ∩ firstSplits (Fintype.card Y)).card := by
  rw [rank_overlap,splits_eq,splits_eq,
    Nat.primeFactors_gcd Fintype.card_ne_zero Fintype.card_ne_zero]

theorem terminal_rank {T : Table X} (h : Optimal T) :
    terminal (total X) = ((sector T (Fintype.card X)).rank : ℝ) / Fintype.card X := by
  obtain ⟨q,e⟩ := Shape.cut_exists (X := X) (dvd_refl (Fintype.card X))
  rw [terminal_eq,← e,h.sector_rank,q.mass_eq,e]
  rfl

#print axioms minimum_iff_branch
#print axioms join_eq_compose
#print axioms calibration
#print axioms recurrence_from_minima
#print axioms exponent_balance
#print axioms density_balance
#print axioms joint_iff_distinct_counts
#print axioms shared_splits
#print axioms terminal_rank

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
