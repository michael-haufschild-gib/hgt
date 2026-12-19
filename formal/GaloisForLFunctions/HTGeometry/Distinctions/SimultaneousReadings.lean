import GaloisForLFunctions.HTGeometry.Distinctions.ComputingArbitraryJoins

/-!
# A simultaneous answer is a pointwise infimum

Retain the whole vector of answers, identifying two inputs
only when every component does. The greatest element of each
class, if it exists, is exactly the infimum of the separate
upper answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

namespace Simultaneous

variable {w : Loss B} {S : Set (Loss B)}

abbrev vector (S : Set (Loss B)) := sInf (answers '' S)

def Lower (S : Set (Loss B)) (x y : B) :=
  ∀ u ∈ S, y ≤ u.may x

theorem together : vector S x y ↔ ∀ u ∈ S, u.may x = u.may y := by
  rw [vector,Setoid.sInf_iff]
  constructor
  · intro h u m
    exact h _ (Set.mem_image_of_mem answers m)
  rintro h _ ⟨u,m,rfl⟩
  exact h u m

theorem lower : vector S x y → Lower S x y :=
  fun k u m => (u.above _).trans (together.mp k u m).ge

theorem lower_add (h : Lower S x y) : vector S x (x ⊔ y) := by
  apply together.mpr
  intro u m
  exact le_antisymm (u.mono le_sup_left)
    ((u.keeps_may _).le.mpr (sup_le (u.above x) (h u m)))

theorem peak_vector : IsGreatest (block (vector S) x) y ↔
    ∀ z, z ≤ y ↔ Lower S x z := by
  constructor
  · intro k z
    exact ⟨fun t u p => t.trans (lower k.1 u p),fun m =>
      le_sup_right.trans (k.2 (lower_add m))⟩
  intro h
  have m := (h y).mp le_rfl
  have r : x ≤ y := (h x).mpr (fun u _ => u.above x)
  exact ⟨sup_eq_right.mpr r ▸ lower_add m,fun _ p => (h _).mpr (lower p)⟩

theorem support_peak : Supported (vector S) ↔ Peaks (vector S) := by
  refine ⟨fun t x => ?_,Peaks.supported⟩
  obtain ⟨y,k⟩ := t x
  refine ⟨y,peak_vector.mpr fun z => ⟨?_,fun m => le_sup_right.trans (k.1 (lower_add m))⟩⟩
  intro l u a
  exact l.trans (k.2 fun _ p => lower p u a)

theorem represents : answers w = vector S ↔
    ∀ x y, y ≤ w.may x ↔ Lower S x y := by
  constructor
  · intro p x
    apply peak_vector.mp
    rw [← p]
    exact ⟨same_upper _ _,fun z k => (w.above z).trans (collision.mp k).ge⟩
  intro a
  apply Setoid.ext
  intro x y
  rw [collision]
  constructor
  · intro e
    have hx : vector S x (w.may x) := (peak_vector.mpr (a x)).1
    have hy : vector S y (w.may y) := (peak_vector.mpr (a y)).1
    rw [e] at hx
    exact (vector S).trans hx ((vector S).symm hy)
  intro k
  apply le_antisymm
  · exact (a y _).mpr fun u l => ((a x _).mp le_rfl u l).trans (together.mp k u l).le
  exact (a x _).mpr fun u l => ((a y _).mp le_rfl u l).trans (together.mp k u l).ge

theorem exact_meet (k : answers w = vector S) : IsGLB S w := by
  constructor
  · exact fun u p => order.mpr fun x => (represents.mp k x _).mp le_rfl u p
  exact fun _ m => order.mpr fun x => (represents.mp k x _).mpr fun _ t => order.mp (m t) x

theorem reading : (∃! u, answers u = vector S) ↔
    Reciprocal (vector S) ∧ Supported (vector S) := by rw [by_maxima,support_peak]

theorem pair_lower : Lower {u,v} x y ↔ y ≤ u.may x ⊓ v.may x := by
  refine ⟨fun k => le_inf (k _ (.inl rfl)) (k _ (.inr rfl)),?_⟩
  rintro k _ (rfl|rfl)
  · exact k.trans inf_le_left
  exact k.trans inf_le_right

theorem pair : answers w = vector {u,v} ↔ ∀ x, w.may x = u.may x ⊓ v.may x := by
  rw [represents]
  simp only [pair_lower]
  exact ⟨fun k x => le_antisymm ((k _ _).mp le_rfl) ((k _ _).mpr le_rfl),
    fun k x y => by rw [k]⟩

theorem pair_reciprocal :
    Reciprocal (vector {u,v}) ↔ ∃! w, answers w = vector {u,v} := by
  apply Iff.symm
  rw [by_maxima]
  exact and_iff_left (fun _ => ⟨_,peak_vector.mpr fun _ => pair_lower.symm⟩)

#print axioms together
#print axioms peak_vector
#print axioms support_peak
#print axioms represents
#print axioms exact_meet
#print axioms reading
#print axioms pair
#print axioms pair_reciprocal

end Simultaneous

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
