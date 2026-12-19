import GaloisForLFunctions.HTGeometry.Distinctions.ThreeRepeatedAnswers
import Mathlib.Combinatorics.Hall.Finite

/-!
# A necessary failure of distinct representatives

A set making at most one choice per target answer must
miss a whole pair. Hence some group of readings has
strictly fewer answers on its chosen confusions than
it has members.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

variable {P Q : I → X}

def colours (g : X → Z) (P Q : I → X) (i : I) : Finset Z := {g (P i),g (Q i)}

theorem colour {z : Z} :
    z ∈ colours g P Q j ↔ z = g (P j) ∨ z = g (Q j) := by
  rw [colours,Finset.mem_insert,Finset.mem_singleton]

theorem Mixed.size (m : Mixed g P Q) (i : I) : (colours g P Q i).card = 2 :=
  Finset.card_pair (m i)

theorem Covers.misses (h : Covers g P Q) (l : Set.InjOn g A) :
    ∃ i, P i ∉ A ∧ Q i ∉ A := by
  obtain ⟨i,q|q⟩ := h.2 A
  · exact ⟨i,q⟩
  obtain ⟨z,b,v,e⟩ := q.1
  obtain ⟨w,c,u,f⟩ := q.2
  exact ⟨i,fun m => v (l b m e),fun m => u (l c m f)⟩

theorem Covers.no_choice (h : Covers g P Q) {r : I → Z} (d : Function.Injective r)
    (l : ∀ i, r i ∈ colours g P Q i) : False := by
  have p (i : I) : ∃ x, g x = r i ∧ (x = P i ∨ x = Q i) := by
    rcases colour.mp (l i) with a|a
    · exact ⟨_,a.symm,.inl rfl⟩
    exact ⟨_,a.symm,.inr rfl⟩
  choose t a b using p
  have k : Set.InjOn g (Set.range t) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    exact congrArg t (d ((a i).symm.trans (e.trans (a j))))
  obtain ⟨i,c,v⟩ := h.misses k
  exact (b i).elim (fun e => c ⟨i,e⟩) fun e => v ⟨i,e⟩

theorem Covers.deficient [Finite I] (h : Covers g P Q) :
    ∃ S : Finset I, (S.biUnion (colours g P Q)).card < S.card := by
  by_contra l
  have k := (Finset.all_card_le_biUnion_card_iff_existsInjective' (colours g P Q)).mp
    fun S => le_of_not_gt (fun t => l ⟨S,t⟩)
  obtain ⟨r,p,m⟩ := k
  exact h.no_choice p m

#print axioms colour
#print axioms Mixed.size
#print axioms Covers.misses
#print axioms Covers.no_choice
#print axioms Covers.deficient

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
