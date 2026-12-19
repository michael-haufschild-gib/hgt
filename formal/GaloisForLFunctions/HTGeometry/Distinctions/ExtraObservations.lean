import GaloisForLFunctions.HTGeometry.Distinctions.FirstExcessCount

/-!
# Extra observations and nonuniform weights

After an intervention only those diagrams remain for which every extra
observation misses a whole group. All have the same multiplicity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap Lists

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m r n : ℕ}
  {x y o : Finset V} {z : Finset V → ℤ}
  {F : Set (Set V) → Prop}

variable {R : Type*} [CommSemiring R] {P Q : (Finset V → ℤ) → Prop}

theorem equal_pairs (h : visible m P = visible m Q)
    {X : Type*} [AddCommMonoid X] (f : (Finset V → ℕ) → (Finset V → ℕ) → X) :
    pairs m P f = pairs m Q f := by rw [by_difference,by_difference,h]

theorem uniform_pairs (m : ℕ) (P : (Finset V → ℤ) → Prop) (a : R) :
    pairs m P (weighted fun _ => a) = (↑(pairs m P orderings) : R) * a^(m+m) := by
  rw [pairs,pairs,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro q hq
  by_cases t : P (diff p q)
  · rw [if_pos t,if_pos t,weighted,prod_pow_eq_pow_sum,sum_add_distrib,entries.mp hp,
      entries.mp hq]
  rw [if_neg t,if_neg t,Nat.cast_zero,zero_mul]

/-- Impose additional observations without imposing names for the active directions. -/
def respects (K : Set (Set V)) (z : Finset V → ℤ) :=
  ∀ s ∈ K, ¬Detects probe z s

def leaves (K P : Set (Set V)) := ∀ s ∈ K, ¬Meets s P

theorem restrict_diagrams (k : ℕ) (K : Set (Set V)) :
    visible (2^k) (fun z => undetected k z ∧ respects K z) =
      visible (2^k) (fun z => undetected k z ∧ leaves K (diagram z)) := by
  apply Finset.ext
  intro z
  rw [visible_iff,visible_iff]
  by_cases u : undetected k z
  · by_cases l : height z ≤ 2^k
    · have g := alternatives u
      have p := Nat.two_pow_pos k
      have h := first_iff.mpr ⟨u,show height z = 2^k by omega⟩
      simp only [respects,leaves,detect_groups h]
    simp [l]
  simp [u]

theorem weighted_after (k : ℕ) (K : Set (Set V)) (w : Finset V → R) :
    pairs (2^k) (fun z => undetected k z ∧ respects K z) (weighted w) =
      ((2^k : ℕ).factorial : R)^2 *
        ∑ z ∈ visible (2^k) (fun z => undetected k z ∧ leaves K (diagram z)), value w z := by
  rw [equal_pairs (restrict_diagrams k K),at_minimum]

theorem ordered_after (h : k < Fintype.card V) (K : Set (Set V)) :
    pairs (2^k) (fun z => undetected k z ∧ respects K z) orderings =
      (2^k : ℕ).factorial^2 * ((allowed (k+1) (leaves K)).ncard *
        (2^(Fintype.card V-(k+1))*2)) := by
  rw [equal_pairs (restrict_diagrams k K),first_count _ h]

#print axioms equal_pairs
#print axioms uniform_pairs
#print axioms restrict_diagrams
#print axioms weighted_after
#print axioms ordered_after

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
