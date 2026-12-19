import GaloisForLFunctions.HTGeometry.Distinctions.Displacements

/-!
# Which changes reverse the answer?

An observable question assigns a uniform sign to every surjective
change. The resulting set of reversals meets every loop in an even
number of places. The signs apply to all states at once.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def flips (F : I → X → X) (A : Set I) (P : Set X) :=
  {i ∈ A | ∃ x, ¬(F i x ∈ P ↔ x ∈ P)}

def allowed (F : I → X → X) (A : Set I) :=
  {S | S ⊆ A ∧ localLoops F A ⊆ vanishes S}

theorem flip_test (r : Surjections F A) (p : P ∈ questions F A)
    (a : i ∈ A) (x : X) : i ∉ flips F A P ↔ (F i x ∈ P ↔ x ∈ P) :=
  ⟨fun n => by_contra fun e => n ⟨a,x,e⟩,fun e t => by
    obtain ⟨y,n⟩ := t.2
    exact n (((p i a).onto (r _ a)).same x y |>.mp e)⟩

theorem Listing.sign (v : Listing F D f) (r : Surjections F A) (p : P ∈ questions F A)
    (d : D ⊆ A) (x : X) : (f x ∈ P ↔ x ∈ P) ↔ D ∈ vanishes (flips F A P) := by
  induction v with
  | nil => exact iff_of_true Iff.rfl (vanishes_linear _).1
  | @add i D f n v ih =>
    have a : i ∈ A := d (Or.inl rfl)
    rw [insert_toggle n,mask_sum _ (Set.finite_singleton _) v.finite,mask_one,
      flip_test r p a (f x),← ih ((Set.subset_insert _ _).trans d),Function.comp_apply]
    tauto

theorem move_sign (r : Surjections F A) (p : P ∈ questions F A)
    (d : D ∈ parts A) (x : X) :
    (move F D x ∈ P ↔ x ∈ P) ↔ D ∈ vanishes (flips F A P) :=
  (listed _ d.1).sign r p d.2 x

theorem flips_allowed (r : Surjections F A) (p : P ∈ questions F A) :
    flips F A P ∈ allowed F A := by
  refine ⟨fun _ t => t.1,?_⟩
  rintro D ⟨d,x,l⟩
  exact (move_sign r p d x).mp (by rw [l])

theorem inertia (r : Surjections F A) (d : D ∈ hull (localLoops F A)) (x : X) :
    lost F A (move F D x) x := by
  have e : D ∈ parts A := hull_le (parts_linear _) (fun _ q => q.1) d
  exact same_answer.mpr fun P p => (move_sign r p e x).mpr
    (hull_le (vanishes_linear _) (flips_allowed r p).2 d)

#print axioms flip_test
#print axioms Listing.sign
#print axioms move_sign
#print axioms flips_allowed
#print axioms inertia

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
