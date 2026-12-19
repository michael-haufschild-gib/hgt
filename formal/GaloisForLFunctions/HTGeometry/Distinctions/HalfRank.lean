import GaloisForLFunctions.HTGeometry.Distinctions.GapsInFibreSizes

/-!
# A sharp bound on the number of separate questions after a collision

A partition into more than half as many parts as points
has subunions of every size. At equality either all parts
have size two or just one part has more than one point.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

variable [Finite Q]

theorem count_image (s : Q → Q) (u : U ⊆ Set.range s) : U.ncard ≤ (s ⁻¹' U).ncard := by
  have k := Set.ncard_image_le (s := s ⁻¹' U) (f := s)
  rwa [Set.image_preimage_eq_of_subset u] at k

theorem complement_counts (s : Q → Q) (u : U ⊆ Set.range s) :
    (Set.range s \ U).ncard + U.ncard = (Set.range s).ncard ∧
    (s ⁻¹' (Set.range s \ U)).ncard + (s ⁻¹' U).ncard = Nat.card Q := by
  constructor
  · rw [Set.ncard_sdiff u,Nat.sub_add_cancel (Set.ncard_le_ncard u)]
  have h : s ⁻¹' U ⊆ s ⁻¹' Set.range s := fun _ t => u t
  rw [Set.preimage_sdiff,Set.ncard_sdiff h,Nat.sub_add_cancel (Set.ncard_le_ncard h),
    Set.preimage_range,Set.ncard_univ]

theorem half_count {d b m a n r : ℕ} (j : d + a = r) (k : b + m = n)
    (t : a ≤ m) (v : 0 < d) (l : (m + 2) * d ≤ b) :
    2 * r ≤ n ∧ (2 * r = n → a = m ∧ (m = 0 ∨ d = 1)) := by
  rw [Nat.add_mul] at l
  have g : m ≤ m * d := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m v
  refine ⟨by omega,fun e => ⟨by omega,?_⟩⟩
  by_cases y : d = 1
  · exact .inr y
  have h : m * 2 ≤ m * d := Nat.mul_le_mul_left _ (by omega)
  exact .inl (by omega)

theorem tight (k : ¬ Covers s (Set.range s)) :
    2 * (Set.range s).ncard ≤ Nat.card Q ∧
    (2 * (Set.range s).ncard = Nat.card Q →
      ∃ U ⊆ Set.range s, U.ncard = (s ⁻¹' U).ncard ∧
        ((U = ∅ ∧ ∀ i ∈ Set.range s, 2 ≤ (s ⁻¹' {i}).ncard) ∨
          (Set.range s \ U).ncard = 1)) := by
  obtain ⟨U,h,c,m⟩ := maximal_cover s
  obtain ⟨x,v⟩ : (Set.range s \ U).Nonempty := by
    by_contra b
    have e := Set.Subset.antisymm h (fun x t => by_contra fun w => b ⟨x,t,w⟩)
    exact k (e ▸ c)
  have t := complement_counts s h
  obtain ⟨p,r⟩ := half_count t.1 t.2 (count_image s h) ((Set.ncard_pos (s := Set.range s \ U)).mpr ⟨x,v⟩)
    (count_large s _ m)
  refine ⟨p,fun e => ⟨U,h,(r e).1,?_⟩⟩
  rcases (r e).2 with b|b
  · have f := (Set.ncard_eq_zero (s := U)).mp ((r e).1.trans b)
    exact .inl ⟨f,fun i y => by
      have j := m i ⟨y,by rw [f]; exact Set.notMem_empty _⟩
      rwa [b,Nat.zero_add] at j⟩
  exact .inr b

theorem missing_size [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (p : ¬ Function.Surjective (row a)) (l : Valid a s) (n : ¬ Function.Injective s) :
    ¬ Covers s (Set.range s) := by
  intro t
  apply p
  intro U
  have b : U.ncard ≤ (s ⁻¹' Set.range s).ncard := by
    rw [Set.preimage_range]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  obtain ⟨V,_,e⟩ := t _ b
  exact h.layers _ _ ((singular d h (finite_closed a) n).mp l V) e

theorem half_rank [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (p : ¬ Function.Surjective (row a)) (l : Valid a s) (n : ¬ Function.Injective s) :
    2 * (Set.range s).ncard ≤ Nat.card Q := (tight (missing_size d h p l n)).1

#print axioms count_image
#print axioms complement_counts
#print axioms half_count
#print axioms tight
#print axioms missing_size
#print axioms half_rank

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
