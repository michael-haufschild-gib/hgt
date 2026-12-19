import GaloisForLFunctions.HTGeometry.Distinctions.OneBitForEveryFiniteGeometry
import Mathlib.Data.ZMod.Basic

/-!
# The independent binary characters of sample union

An ideal takes unions to conjunctions. Every finite list of distinct such characters is independent over the binary field. A test separating a maximal differing ideal from the others recovers a coefficient.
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

/-- A two-valued character sending union to conjunction. These are
precisely the nonempty ideals of the sample semilattice. -/
def Mode (A : Set (Set X)) := ∅ ∈ A ∧ ∀ S T, S ∪ T ∈ A ↔ S ∈ A ∧ T ∈ A

def bit (M : Set (Set X)) (S : Set X) : ZMod 2 := if S ∈ M then 1 else 0

theorem two_values (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h x

theorem bit_eq : bit M S = bit N T ↔ (S ∈ M ↔ T ∈ N) := by
  by_cases b : S ∈ M <;> by_cases v : T ∈ N <;> simp [bit,b,v]

theorem bit_injective : Function.Injective (bit (X := X)) :=
  fun _ _ h => Set.ext fun _ => bit_eq.mp (congrFun h _)

theorem Mode.down (h : Mode A) (b : T ∈ A) (l : S ⊆ T) : S ∈ A :=
  ((h.2 S T).mp (by rwa [Set.union_eq_right.mpr l])).1

theorem Mode.mul (h : Mode A) (S T : Set X) :
    bit A (S ∪ T) = bit A S * bit A T := by
  by_cases b : S ∈ A <;> by_cases c : T ∈ A <;> simp [bit,h.2,b,c]

theorem Mode.witness (h : Mode A) (R : Finset I) (f : I → Set (Set X))
    (k : ∀ i ∈ R, Mode (f i)) :
    ∃ T ∈ A, ∀ i ∈ R, T ∈ f i ↔ A ⊆ f i := by
  have b : ∃ T ∈ A, ∀ i ∈ R, T ∈ f i → A ⊆ f i := by
    induction R using Finset.induction_on with
    | empty => exact ⟨_,h.1,by simp⟩
    | @insert i R _ ih =>
      obtain ⟨T,t,l⟩ := ih fun j a => k j (mem_insert_of_mem a)
      by_cases p : A ⊆ f i
      · refine ⟨T,t,fun j a => ?_⟩
        rcases mem_insert.mp a with rfl|a
        · exact fun _ => p
        exact l j a
      obtain ⟨U,m,n⟩ := Set.not_subset.mp p
      refine ⟨U ∪ T,(h.2 _ _).mpr ⟨m,t⟩,fun j a r => ?_⟩
      have z := ((k _ a).2 _ _).mp r
      rcases mem_insert.mp a with rfl|a
      · exact (n z.1).elim
      exact l j a z.2
  obtain ⟨T,t,l⟩ := b
  exact ⟨T,t,fun i p => ⟨l i p,fun a => a t⟩⟩

def combination (R : Finset I) (f : I → Set (Set X)) (w : I → ZMod 2) (S : Set X) :=
  ∑ i ∈ R, w i * bit (f i) S

/-- A largest character with different coefficients has a test that
isolates its contribution from all other differing characters. -/
theorem coefficient_uniqueness (k : ∀ i ∈ R, Mode (f i)) (d : Set.InjOn f R)
    (h : ∀ S, combination R f w S = combination R f v S) :
    ∀ i ∈ R, w i = v i := by
  intro i wi
  by_contra n
  let D := {j ∈ (R : Set I) | w j ≠ v j}
  have b : D.Finite := R.finite_toSet.subset fun _ t => t.1
  obtain ⟨_,⟨j,⟨a,q⟩,rfl⟩,z⟩ :=
    (b.image f).exists_maximal ⟨f i,i,⟨wi,n⟩,rfl⟩
  obtain ⟨T,t,l⟩ := (k j a).witness R f k
  have p : combination (R.erase j) f w T = combination (R.erase j) f v T := by
    apply Finset.sum_congr rfl
    intro m r
    obtain ⟨u,c⟩ := mem_erase.mp r
    by_cases e : w m = v m
    · rw [e]
    have y : T ∉ f m := by
      intro s
      have sub := (l _ c).mp s
      have eq := Set.Subset.antisymm sub (z ⟨m,⟨c,e⟩,rfl⟩ sub)
      exact u (d c a eq.symm)
    rw [bit,if_neg y,mul_zero,mul_zero]
  have e := h T
  unfold combination at e p
  rw [← Finset.sum_erase_add _ _ a,← Finset.sum_erase_add R (fun m => v m * bit (f m) T) a,
    p,add_right_inj,bit,if_pos t,mul_one,mul_one] at e
  exact q e

#print axioms two_values
#print axioms bit_eq
#print axioms bit_injective
#print axioms Mode.down
#print axioms Mode.mul
#print axioms Mode.witness
#print axioms coefficient_uniqueness

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
