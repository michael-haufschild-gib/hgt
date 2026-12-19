import GaloisForLFunctions.HTGeometry.Distinctions.HalfRank

/-!
# The two shapes at half rank

At equality every substitution fibre has size two, or just
one has size one more than the rank and the rest are singletons.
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

theorem exact_blocks (s : Q → Q) {n : ℕ} (k : ∀ i ∈ U, n ≤ (s ⁻¹' {i}).ncard)
    (w : n * U.ncard = (s ⁻¹' U).ncard) (l : i ∈ U) : (s ⁻¹' {i}).ncard = n := by
  let V := U \ {i}
  have m : i ∉ V := fun b => b.2 rfl
  have b : insert i V = U := by
    ext z
    simp only [V,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    grind only
  have c := count_large (U := V) s n (fun x t => k _ t.1)
  have p := k i l
  rw [← b,Set.ncard_insert_of_notMem m,Nat.mul_succ,count_more s m] at w
  omega

def Twos (s : Q → Q) := ∀ i ∈ Set.range s, (s ⁻¹' {i}).ncard = 2

def OneLarge (s : Q → Q) := ∃ i ∈ Set.range s,
  (s ⁻¹' {i}).ncard = (Set.range s).ncard + 1 ∧
  ∀ j ∈ Set.range s, j ≠ i → (s ⁻¹' {j}).ncard = 1

theorem either_shape (k : ¬ Covers s (Set.range s))
    (l : 2 * (Set.range s).ncard = Nat.card Q) : Twos s ∨ OneLarge s := by
  obtain ⟨U,h,m,⟨-,r⟩|r⟩ := (tight k).2 l
  · exact .inl (fun _ b => exact_blocks s r (by rw [Set.preimage_range,Set.ncard_univ,l]) b)
  obtain ⟨i,t⟩ := Set.ncard_eq_one.mp r
  have v : i ∈ Set.range s := (t.ge (Set.mem_singleton _)).1
  obtain ⟨p,b⟩ := complement_counts s h
  rw [t] at b
  refine .inr ⟨i,v,by omega,?_⟩
  have c (j) (u : j ∈ U) : 1 ≤ (s ⁻¹' {j}).ncard := by
    have e := count_image s (Set.singleton_subset_iff.mpr (h u))
    rwa [Set.ncard_singleton] at e
  intro j y n
  exact exact_blocks s c (by rw [Nat.one_mul,m]) (by_contra fun z => n (t.le ⟨y,z⟩))

#print axioms exact_blocks
#print axioms either_shape

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
