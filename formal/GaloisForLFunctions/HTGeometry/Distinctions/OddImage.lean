import GaloisForLFunctions.HTGeometry.Distinctions.ExperimentOrder

/-!
# How changes descend along any identification of readings

A changed place contributes to its image once. Coincident changes
cancel. This map is characterised by the parity it induces on every
question, and commutes with all successive identifications.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}
variable {J H : Type*} {r : Setoid I}

def oddImage (f : I → J) (D : Set I) := {j | ¬Even ((f ⁻¹' {j}) ∩ D).ncard}

theorem oddImage_zero (f : I → J) : oddImage f ∅ = ∅ := by
  ext j
  simp [oddImage,Set.ncard_empty]

theorem oddImage_one (f : I → J) (i : I) : oddImage f {i} = {f i} := by
  ext j
  simp only [oddImage,Set.mem_setOf_eq,Maps.singleton_even,not_not,Set.mem_preimage,
    Set.mem_singleton_iff,eq_comm (a := j)]

theorem oddImage_add (f : I → J) (d : D.Finite) (e : E.Finite) :
    oddImage f (toggle D E) = toggle (oddImage f D) (oddImage f E) := by
  ext j
  simp only [oddImage,Set.mem_setOf_eq,mem_toggle,inter_toggle,toggle_even
    (d.subset Set.inter_subset_right) (e.subset Set.inter_subset_right)]
  tauto

theorem oddImage_pair (f : I → J) (i j : I) :
    oddImage f (toggle {i} {j}) = toggle {f i} {f j} := by
  rw [oddImage_add _ (Set.finite_singleton _) (Set.finite_singleton _),
    oddImage_one,oddImage_one]

theorem oddImage_finite (f : I → J) (d : D.Finite) : (oddImage f D).Finite := by
  induction D,d using Set.Finite.induction_on with
  | empty => rw [oddImage_zero]; exact Set.finite_empty
  | @insert i D n t ih =>
    rw [insert_toggle n,oddImage_add _ (Set.finite_singleton _) t,oddImage_one]
    exact toggle_finite (Set.finite_singleton _) ih

theorem dual (f : I → J) (d : D.Finite) (T : Set J) :
    Even (T ∩ oddImage f D).ncard ↔ Even ((f ⁻¹' T) ∩ D).ncard := by
  induction D,d using Set.Finite.induction_on with
  | empty => rw [oddImage_zero,Set.inter_empty,Set.inter_empty,Set.ncard_empty,Set.ncard_empty]
  | @insert i D n t ih =>
    rw [insert_toggle n,oddImage_add _ (Set.finite_singleton _) t,oddImage_one,
      inter_toggle,inter_toggle,toggle_even
        ((Set.finite_singleton _).subset Set.inter_subset_right)
        ((oddImage_finite _ t).subset Set.inter_subset_right),
      toggle_even ((Set.finite_singleton _).subset Set.inter_subset_right)
        (t.subset Set.inter_subset_right),Maps.singleton_even,Maps.singleton_even,ih]
    exact Iff.rfl

theorem oddImage_even (f : I → J) (d : D ∈ evenFinite I) :
    oddImage f D ∈ evenFinite J := by
  have t := dual f d.1 Set.univ
  rw [Set.preimage_univ,Set.univ_inter,Set.univ_inter] at t
  exact ⟨oddImage_finite _ d.1,t.mpr d.2⟩

theorem oddImage_comp (f : I → J) (g : J → H) (d : D.Finite) :
    oddImage g (oddImage f D) = oddImage (g ∘ f) D :=
  Set.ext fun h => not_congr (dual f d (g ⁻¹' {h}))

theorem oddImage_id (D : Set I) : oddImage id D = D := by
  ext i
  change ¬Even ((id ⁻¹' {i}) ∩ D).ncard ↔ _
  rw [Set.preimage_id,Set.inter_comm,Maps.singleton_even,not_not]

theorem oddImage_lift (r : Setoid I) {B : Set (Quotient r)} (d : B.Finite) :
    oddImage (Quotient.mk r) (oddImage Quotient.out B) = B := by
  have t : Quotient.mk r ∘ Quotient.out = id := funext Quotient.out_eq
  rw [oddImage_comp _ _ d,t,oddImage_id]

#print axioms oddImage_add
#print axioms oddImage_finite
#print axioms dual
#print axioms oddImage_even
#print axioms oddImage_comp
#print axioms oddImage_lift

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
