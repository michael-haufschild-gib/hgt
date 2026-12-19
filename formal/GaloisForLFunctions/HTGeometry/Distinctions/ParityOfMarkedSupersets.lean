import GaloisForLFunctions.HTGeometry.Distinctions.ComputingTheParitySpectrum

/-!
# A single involution gives the spectrum, linear rank and geometry

Read the parity of the number of marked supersets at each address. Applying that same transform again recovers the original bit. A sample is represented by the addresses in the transformed support containing it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

open Tile (zeta zeta_twice)

theorem principal (S : Set X) : Mode (Set.Iic S) := by
  refine ⟨Set.empty_subset _,fun U V => ?_⟩
  exact ⟨fun e => ⟨Set.subset_union_left.trans e,Set.subset_union_right.trans e⟩,
    fun h => Set.union_subset h.1 h.2⟩

variable [Fintype X]

/-- S belongs precisely when it has an odd number of marked supersets. -/
def dual (M : Set (Set X)) := {S | zeta (bit M) S ≠ 0}

theorem dual_bit (M : Set (Set X)) : bit (dual M) = zeta (bit M) := by
  funext S
  rcases two_values (zeta (bit M) S) with h|h <;> simp [bit,dual,h]

theorem dual_twice (M : Set (Set X)) : dual (dual M) = M := by
  apply bit_injective
  rw [dual_bit,dual_bit,zeta_twice]

theorem dual_iff :
    S ∈ dual M ↔ ¬Even {T ∈ M | S ⊆ T}.ncard := by
  have e : zeta (bit M) S = ∑ T, if T ∈ M ∧ S ⊆ T then (1 : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl
    intro T _
    by_cases t : T ∈ M <;> by_cases s : S ⊆ T <;> simp [bit,t,s]
  change zeta (bit M) S ≠ 0 ↔ _
  rw [e,Finset.sum_boole,ne_eq,ZMod.natCast_eq_zero_iff_even,
    Set.ncard_eq_toFinset_card,Set.Finite.toFinset_setOf]

def modesOf (N : Set (Set X)) := N.toFinset.image Set.Iic

theorem mem_modes : A ∈ modesOf N ↔ ∃ T ∈ N, Set.Iic T = A := by
  simp [modesOf]

theorem principal_mem : Set.Iic S ∈ modesOf N ↔ S ∈ N := by
  simp [mem_modes,Set.Iic_inj]

theorem number_of_modes (N : Set (Set X)) : (modesOf N).card = N.ncard := by
  rw [modesOf,Finset.card_image_of_injective _ (fun _ _ t => Set.Iic_inj.mp t),
    Set.toFinset_card,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

theorem dual_spectrum (M : Set (Set X)) : Spectrum (dual M) (modesOf M) := by
  constructor
  · intro A a
    obtain ⟨T,_,rfl⟩ := mem_modes.mp a
    exact principal T
  intro S
  have e : M.toFinset = univ.filter (fun T => T ∈ M) := by ext; simp
  rw [dual_bit,sumBits,modesOf,Finset.sum_image (fun _ _ _ _ t => Set.Iic_inj.mp t),
    e,Finset.sum_filter,zeta]
  apply Finset.sum_congr rfl
  intro T _
  have q : S ∈ Set.Iic T ↔ S ⊆ T := Iff.rfl
  by_cases t : T ∈ M <;> by_cases s : S ⊆ T <;> simp [bit,q,t,s]

theorem canonical_spectrum (M : Set (Set X)) : Spectrum M (modesOf (dual M)) := by
  have h := dual_spectrum (dual M)
  rwa [dual_twice] at h

theorem count_dual (M : Set (Set X)) : cost M = (dual M).ncard :=
  (canonical_spectrum M).rank.trans (number_of_modes _)

theorem profile_test :
    profile M S = profile M T ↔ ∀ U ∈ dual M, S ⊆ U ↔ T ⊆ U := by
  rw [(canonical_spectrum M).profiles]
  refine ⟨fun h U t => h _ (principal_mem.mpr t),fun h A a => ?_⟩
  obtain ⟨U,t,rfl⟩ := mem_modes.mp a
  exact h U t

theorem hull_test :
    x ∈ hull M S ↔ ∀ U ∈ dual M, S ⊆ U → x ∈ U := by
  rw [(canonical_spectrum M).hull_iff]
  refine ⟨fun h U u t => Set.singleton_subset_iff.mp (h _ (principal_mem.mpr u) t),
    fun h A a b => ?_⟩
  obtain ⟨U,t,rfl⟩ := mem_modes.mp a
  exact Set.singleton_subset_iff.mpr (h U t b)

#print axioms principal
#print axioms dual_bit
#print axioms dual_twice
#print axioms dual_iff
#print axioms mem_modes
#print axioms principal_mem
#print axioms number_of_modes
#print axioms dual_spectrum
#print axioms canonical_spectrum
#print axioms count_dual
#print axioms profile_test
#print axioms hull_test

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
