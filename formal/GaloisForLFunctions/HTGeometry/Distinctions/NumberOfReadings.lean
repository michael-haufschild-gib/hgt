import GaloisForLFunctions.HTGeometry.Distinctions.StrictDepth

/-!
# Empty families and the size of a set of readings

With no readings a set can be distinguished from the empty
set only if the original domain is empty. The next level
contains an object even in this case.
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

def AtLeast (n : ℕ) (I : Type*) := Nonempty (Fin n ↪ I)

theorem AtLeast.finite [Fintype I] : AtLeast n I ↔ n ≤ Fintype.card I := by
  rw [AtLeast,Function.Embedding.nonempty_iff_card_le,Fintype.card_fin]

theorem AtLeast.infinite [Infinite I] : AtLeast n I :=
  ⟨Fin.valEmbedding.trans (Infinite.natEmbedding I)⟩

theorem AtLeast.smaller (t : AtLeast n I) (l : m ≤ n) : AtLeast m I :=
  t.elim fun e => ⟨(Fin.castLEEmb l).trans e⟩

theorem AtLeast.two : AtLeast 2 I ↔ Nontrivial I := by
  rcases finite_or_infinite I with t|t
  · letI := Fintype.ofFinite I
    exact AtLeast.finite.trans Fintype.one_lt_card_iff_nontrivial
  exact ⟨fun _ => inferInstance,fun _ => AtLeast.infinite⟩

theorem Occurs.raise {k : ℕ} (p : Occurs n g (Fin k)) (h : 0 < k) (l : AtLeast k I) :
    Occurs n g I := by
  letI : Nonempty (Fin k) := ⟨⟨0,h⟩⟩
  exact l.elim p.more

theorem no_readings [IsEmpty I] :
    (Depth 0 F g ↔ ∀ x y, g x = g y) ∧
    (Depth 1 F g ↔ IsEmpty X) ∧ ¬Depth 2 F g := by
  refine ⟨⟨fun h x y => base.mp h _ _ fun i => isEmptyElim i,
    fun h => base.mpr fun x y _ => h x y⟩,
    ⟨fun h => isEmpty_iff.mpr fun x => ?_,fun h => first.mpr fun x => h.elim x⟩,fun h => ?_⟩
  · obtain ⟨i,_⟩ := first.mp h x
    exact isEmptyElim i
  obtain ⟨i,_⟩ := second.mp h ∅
  exact isEmptyElim i

theorem empty_breaks [IsEmpty I] :
    (Occurs 0 g I ↔ Nonempty X ∧ ∀ x y, g x = g y) ∧
    (Occurs 1 g I ↔ IsEmpty X) ∧ ¬Occurs 2 g I := by
  let W (_ : I) := fun (_ : X) => (∅ : Set X)
  obtain ⟨a,b,c⟩ := no_readings (F := W) (g := g)
  refine ⟨⟨?_,fun ⟨⟨x⟩,h⟩ => ⟨W,a.mpr h,fun l => (b.mp l).elim x⟩⟩,
    ⟨fun ⟨_,h,_⟩ => no_readings.2.1.mp h,fun h => ⟨W,b.mpr h,c⟩⟩,
    fun ⟨_,h,_⟩ => no_readings.2.2 h⟩
  rintro ⟨R,h,k⟩
  obtain ⟨m,l,_⟩ := no_readings (F := R) (g := g)
  refine ⟨?_,m.mp h⟩
  rcases isEmpty_or_nonempty X with t|t
  · exact (k (l.mpr t)).elim
  exact t

#print axioms AtLeast.finite
#print axioms AtLeast.infinite
#print axioms AtLeast.smaller
#print axioms AtLeast.two
#print axioms Occurs.raise
#print axioms no_readings
#print axioms empty_breaks

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
