import GaloisForLFunctions.HTGeometry.Distinctions.ExtraObservations
import GaloisForLFunctions.HTGeometry.Distinctions.CollisionWindow

/-!
# The first scalar excess of diagonal binary interactions

Nonuniform weights contribute one product per signed cube. At uniform
weights the excess has a formula in factorials and Stirling numbers,
with the surviving diagrams counted after adding interactions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Physics

open Finset Contrast Contrast.Gap

variable {V U X : Type*} [DecidableEq V] [Fintype V]
  {c d : Finset V → ℝ} {K : Finset (Finset V)}
  {z : Finset V → ℤ} {k m n : ℕ} {s t : Finset V}


open Contrast.Lists Contrast.Binary

omit [Fintype V] [DecidableEq V] in
theorem distinct_histograms {p q : Finset V → ℕ} :
    p ≠ q ↔ diff p q ≠ 0 := by
  constructor
  · intro n e
    apply n
    funext x
    have s := congrFun e x
    simp [diff,sub_eq_zero] at s
    exact s
  rintro g rfl
  exact g (funext fun _ => sub_self _)

theorem same_sum (h : LinearIndependent ℚ c) (p q : Finset V → ℕ) :
    replicaMultiplicityEnergy (energy (through V k) c) p =
    replicaMultiplicityEnergy (energy (through V k) c) q ↔
      Quiet probe (diff p q) (k+1) := by
  change _ ↔ hidden V k (replicaMultiplicityCharacter p q)
  rw [← hidden_resonance h,finiteTorusCharacterDetuning_replicaMultiplicityCharacter,
    sub_eq_zero]

omit [DecidableEq V] in
theorem list_coefficient (w : Finset V → ℝ) (p q : Finset V → ℕ) :
    fidelityReplicaMultiplicityWeight w p q = weighted w p q := by
  simp only [fidelityReplicaMultiplicityWeight,weighted,orderings,Nat.cast_mul,
    pow_add,prod_mul_distrib]
  ac_rfl

/-- The physical excess at every order is a weighted sum over invisible differences. -/
theorem excess_by_lists (h : LinearIndependent ℚ c) (w : Finset V → ℝ) (k m : ℕ) :
    fidelityReplicaResonanceExcess w (energy (through V k) c) m =
      pairs m (undetected k) (weighted w) := by
  rw [fidelityReplicaResonanceExcess,pairs]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [distinct_histograms,same_sum h,list_coefficient,undetected]
  split_ifs <;> rfl

/-- Uniform weights convert ordered counts into moments by a single scaling. -/
theorem uniform_excess (h : LinearIndependent ℚ c) (a : ℝ) (k m : ℕ) :
    fidelityReplicaResonanceExcess (fun _ => a) (energy (through V k) c) m =
      (↑(pairs m (undetected (V := V) k) orderings) : ℝ) * a^(m+m) := by
  rw [excess_by_lists h,uniform_pairs]

theorem uniform_first (h : LinearIndependent ℚ c) (l : k < Fintype.card V) (a : ℝ) :
    fidelityReplicaResonanceExcess (fun _ => a) (energy (through V k) c) (2^k) =
      Nat.cast ((2^k : ℕ).factorial^2 * (Nat.stirlingSecond (Fintype.card V+1) (k+2) *
        (2^(Fintype.card V-(k+1))*2))) * a^((2^k+2^k) : ℕ) := by
  rw [uniform_excess h,first_total l]

/-- Intervention faces as observation regions. -/
def regions (K : Finset (Finset V)) := (fun s : Finset V => (s : Set V)) '' (K : Set _)

theorem panel (h : LinearIndependent ℚ c) (u : Hereditary K) (g : through V k ⊆ K)
    (p q : Finset V → ℕ) :
    (p ≠ q ∧ replicaMultiplicityEnergy (energy K c) p = replicaMultiplicityEnergy (energy K c) q) ↔
    undetected k (diff p q) ∧ respects (regions K) (diff p q) := by
  have r : replicaMultiplicityEnergy (energy K c) p = replicaMultiplicityEnergy (energy K c) q ↔
      ∀ s ∈ K, ¬ Detects probe (diff p q) (s : Set V) := by
    rw [← sub_eq_zero,← finiteTorusCharacterDetuning_replicaMultiplicityCharacter]
    exact resonance_classes id _ u h
  rw [distinct_histograms,r]
  constructor
  · rintro ⟨n,v⟩
    refine ⟨⟨n,?_⟩,?_⟩
    · intro B f l
      rw [← f.coe_toFinset,Set.ncard_coe_finset] at l
      rw [← f.coe_toFinset]
      exact v _ (g (mem_through.mpr (Nat.le_of_lt_succ l)))
    rintro _ ⟨s,a,rfl⟩
    exact v _ a
  rintro ⟨⟨n,_⟩,b⟩
  exact ⟨n,fun s l => b _ ⟨s,l,rfl⟩⟩

theorem panel_excess (h : LinearIndependent ℚ c) (u : Hereditary K) (g : through V k ⊆ K)
    (w : Finset V → ℝ) (m : ℕ) :
    fidelityReplicaResonanceExcess w (energy K c) m =
      pairs m (fun z => undetected k z ∧ respects (regions K) z) (weighted w) := by
  rw [fidelityReplicaResonanceExcess,pairs]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [panel h u g,list_coefficient]
  split_ifs <;> rfl

/-- Each surviving signed cube contributes once with its actual support weights. -/
theorem actual_first (h : LinearIndependent ℚ c) (u : Hereditary K) (g : through V k ⊆ K)
    (w : Finset V → ℝ) :
    fidelityReplicaResonanceExcess w (energy K c) (2^k) =
      ((2^k : ℕ).factorial : ℝ)^2 *
        ∑ z ∈ visible (2^k) (fun z => undetected k z ∧ leaves (regions K) (diagram z)),
          value w z := by
  rw [panel_excess h u g,weighted_after]

theorem after_adding (h : LinearIndependent ℚ c) (u : Hereditary K) (g : through V k ⊆ K)
    (s : k < Fintype.card V) (a : ℝ) :
    fidelityReplicaResonanceExcess (fun _ => a) (energy K c) (2^k) =
      Nat.cast ((2^k : ℕ).factorial^2 * ((allowed (k+1) (leaves (regions K))).ncard *
        (2^(Fintype.card V-(k+1))*2))) * a^((2^k+2^k) : ℕ) := by
  rw [panel_excess h u g,uniform_pairs,ordered_after s]

#print axioms distinct_histograms
#print axioms same_sum
#print axioms list_coefficient
#print axioms excess_by_lists
#print axioms uniform_excess
#print axioms uniform_first
#print axioms panel
#print axioms panel_excess
#print axioms actual_first
#print axioms after_adding

end Physics

end GaloisForLFunctions.HTGeometry.Distinctions
