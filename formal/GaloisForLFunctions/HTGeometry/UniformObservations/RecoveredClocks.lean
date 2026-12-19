import GaloisForLFunctions.HTGeometry.UniformObservations.FactorSizes
import GaloisForLFunctions.HTGeometry.UniformObservations.GeometricFactors
import GaloisForLFunctions.HTGeometry.UniformObservations.RateOverlap
import GaloisForLFunctions.HTGeometry.UniformObservations.Recurrence

/-!
# The recovered readings in the logarithmic observation clock

The two actual partitions, including their classes of alternatives,
fit together in an exact family precisely when the two measured sizes
are coprime. Their common rational directions are the rates at the
greatest common divisor. Their union controls completed returns.
-/

open Filter Set
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}
    (h : Binary.Responds N m) {a b : ℕ}

theorem row_width : Uniform h.roles.left (Fintype.card h.roles.R) := by
  have p := uniform_coordinate h.chart
  have e : Setoid.ker (fun x => (h.chart x).1) = h.roles.left :=
    Setoid.ext fun _ _ => Quotient.eq
  rwa [e] at p

theorem col_width : Uniform h.roles.right (Fintype.card h.roles.L) := by
  let e := h.chart.trans (Equiv.prodComm _ _)
  have p := uniform_coordinate e
  have g : Setoid.ker (fun x => (e x).1) = h.roles.right :=
    Setoid.ext fun _ _ => Quotient.eq
  rwa [g] at p

variable [Nonempty E]

theorem coexist_roles :
    Coexist h.roles.left h.roles.right ↔ JointCoordinates h.roles.L h.roles.R := by
  have bij : Function.Bijective (coordinates h.roles.left h.roles.right) := h.chart.bijective
  rw [coexist_iff (row_width h) (col_width h) bij,jointCoordinates_iff,Nat.coprime_comm]

theorem coexist_rates :
    Coexist h.roles.left h.roles.right ↔ Disjoint (rates h.roles.L) (rates h.roles.R) :=
  (coexist_roles h).trans (joint_iff_disjoint _ _)

theorem total_rates : rates E = rates h.roles.L ⊔ rates h.roles.R := by
  rw [← rates_product]
  have eq := Fintype.card_congr h.chart
  exact le_antisymm (rates_mono _ _ (dvd_of_eq eq)) (rates_mono _ _ (dvd_of_eq eq.symm))

theorem coexist_rank : Coexist h.roles.left h.roles.right ↔
    Module.finrank ℚ (rates E) = Module.finrank ℚ (rates h.roles.L) +
      Module.finrank ℚ (rates h.roles.R) := by
  rw [coexist_roles,joint_iff_additive_rank,total_rates h,rates_product]

namespace Sides

variable (s : Sides (returned N) a b)

include s

theorem minimum : Geometry.Combines a b (Fintype.card E) := by
  have sz := s.2
  rw [Module.finrank_pi] at sz
  have pos : 0 < a*b := sz.symm ▸ Fintype.card_pos
  exact Geometry.combines_iff.mpr ⟨Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos,sz⟩

theorem prime_support :
    (Fintype.card E).primeFactors = a.primeFactors ∪ b.primeFactors := by
  obtain ⟨p,q,f⟩ := Geometry.combines_iff.mp s.minimum
  rw [← f,Nat.primeFactors_mul p.ne' q.ne']

theorem coexist : Coexist h.roles.left h.roles.right ↔ a.Coprime b := by
  rw [coexist_roles,jointCoordinates_iff]
  rcases s.orient h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Nat.coprime_comm

theorem shared : Module.finrank ℚ (rates h.roles.L ⊓ rates h.roles.R : Submodule ℚ ℝ) =
    (a.gcd b).primeFactors.card := by
  rw [rank_overlap]
  rcases s.orient h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [Nat.gcd_comm]

theorem common (Z : Type*) [Fintype Z] [Nonempty Z] (eq : Fintype.card Z = a.gcd b) :
    rates h.roles.L ⊓ rates h.roles.R = rates Z := by
  apply rates_common
  rw [eq]
  rcases s.orient h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Nat.gcd_comm _ _

omit s in
/-- For the unit logarithmic calibration, the number of distinct possible
first cuts across the two measured sizes determines the exponent and
the criterion for exact operator return at positive time. -/
theorem recurrence {d : ℕ} {M : Set (Set (Fin (d+1)))} (u : Sides (returned M) a b) :
    (∃ S : Table (Fin (d+1)), Optimal S) ∧
    ∀ S : Table (Fin (d+1)), Optimal S →
      projectiveTemporalRank (packet S 0) = (a.primeFactors ∪ b.primeFactors).card ∧
      ((∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔ (a.primeFactors ∪ b.primeFactors).card ≤ 1) ∧
      Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (packet S 0) ε) /
        Real.log ε) (nhdsWithin 0 (Ioi 0)) (nhds ((a.primeFactors ∪ b.primeFactors).card : ℝ)) := by
  have e := u.prime_support
  rw [Fintype.card_fin] at e
  rw [← e]
  exact recurrence_from_observations d

#print axioms row_width
#print axioms col_width
#print axioms coexist_rates
#print axioms total_rates
#print axioms coexist_rank
#print axioms minimum
#print axioms coexist
#print axioms shared
#print axioms common
#print axioms recurrence

end Sides

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
