import GaloisForLFunctions.HTGeometry.Distinctions.OddImage

/-!
# Forgetting which places within a block changed

The class of invisible changes forced by the least changes is
the exact kernel of parity transport to the blocks. The remaining
freedom lives on the blocks themselves, with no further pair
identifications.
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

theorem saturated (a : r ≤ questionOf S) : ∃ T : Set (Quotient r), Quotient.mk r ⁻¹' T = S := by
  refine ⟨Quotient.mk r '' S,?_⟩
  ext i
  exact ⟨fun ⟨_,g,k⟩ => (asks _ _ _).mp (a (Quotient.exact k)) |>.mp g,
    fun g => ⟨i,g,rfl⟩⟩

theorem span_iff :
    D ∈ span r ↔ D ∈ evenFinite I ∧ oddImage (Quotient.mk r) D = ∅ := by
  constructor
  · intro p
    refine ⟨p.1,Set.eq_empty_iff_forall_notMem.mpr fun j k => k (p.2 _ ?_)⟩
    apply Setoid.le_def.mpr
    intro x y w
    apply (asks _ _ _).mpr
    rw [Set.mem_preimage,Set.mem_preimage,show Quotient.mk r x = Quotient.mk r y
      from Quotient.sound w]
  rintro ⟨d,g⟩
  refine ⟨d,fun S a => ?_⟩
  obtain ⟨T,rfl⟩ := saturated a
  rw [← dual _ d.1,g,Set.inter_empty,Set.ncard_empty]
  exact ⟨0,rfl⟩

def project (r : Setoid I) (K : Set (Set I)) := oddImage (Quotient.mk r) '' K

def lift (r : Setoid I) (L : Set (Set (Quotient r))) :=
  {D ∈ evenFinite I | oddImage (Quotient.mk r) D ∈ L}

def Reduced (L : Set (Set J)) :=
  legal L ∧ ∀ i j : J, toggle {i} {j} ∈ L → i = j

theorem lift_legal {N : Set (Set (Quotient r))} (n : legal N) : legal (lift r N) := by
  refine ⟨⟨⟨(evenLinear _).1,by rw [oddImage_zero]; exact n.1.1⟩,?_⟩,fun _ u => u.1⟩
  rintro D E ⟨d,a⟩ ⟨e,b⟩
  exact ⟨(evenLinear _).2 d e,by rw [oddImage_add _ d.1 e.1]; exact n.1.2 a b⟩

theorem project_legal (r : Setoid I) (k : legal K) : legal (project r K) := by
  refine ⟨⟨⟨_,k.1.1,oddImage_zero _⟩,?_⟩,?_⟩
  · rintro _ _ ⟨D,d,rfl⟩ ⟨E,e,rfl⟩
    exact ⟨_,k.1.2 d e,oddImage_add _ (k.2 d).1 (k.2 e).1⟩
  rintro _ ⟨_,d,rfl⟩
  exact oddImage_even _ (k.2 d)

theorem project_lift {N : Set (Set (Quotient r))} (n : legal N) :
    project r (lift r N) = N := by
  ext T
  constructor
  · rintro ⟨_,u,rfl⟩
    exact u.2
  intro t
  have w := oddImage_lift r (n.2 t).1
  exact ⟨_,⟨oddImage_even _ (n.2 t),w.symm ▸ t⟩,w⟩

theorem lift_project (k : legal K) (a : r ≤ partition K) :
    lift r (project r K) = K := by
  ext D
  refine ⟨?_,fun d => ⟨k.2 d,_,d,rfl⟩⟩
  rintro ⟨d,E,e,t⟩
  have b : toggle D E ∈ span r := by
    apply span_iff.mpr
    exact ⟨(evenLinear _).2 d (k.2 e),by rw [oddImage_add _ d.1 (k.2 e).1,t,toggle_same]⟩
  have w := k.1.2 ((adjunction k).mpr a b) e
  rwa [return_diff] at w

theorem partition_lift {N : Set (Set (Quotient r))} (n : legal N) (i j : I) :
    partition (lift r N) i j ↔ toggle {Quotient.mk r i} {Quotient.mk r j} ∈ N := by
  rw [partition_iff (lift_legal n).1]
  have t : toggle {i} {j} ∈ evenFinite I := ((orth_pair Set.univ i j).mpr rfl).1
  exact (and_iff_right t).trans (by rw [oddImage_pair])

theorem reduced_lift {N : Set (Set (Quotient r))} (n : Reduced N) :
    partition (lift r N) = r := by
  apply Setoid.ext
  intro i j
  rw [partition_lift n.1]
  refine ⟨fun k => Quotient.exact (n.2 _ _ k),fun g => ?_⟩
  rw [show Quotient.mk r i = Quotient.mk r j from Quotient.sound g,toggle_same]
  exact n.1.1.1

theorem reduced_project (k : legal K) (e : partition K = r) : Reduced (project r K) := by
  have t := project_legal r k
  refine ⟨t,fun i j a => ?_⟩
  have w := partition_lift t i.out j.out
  rw [lift_project k e.ge,e,Quotient.out_eq,Quotient.out_eq] at w
  have g : Quotient.mk r i.out = Quotient.mk r j.out := Quotient.sound (w.mpr a)
  rwa [Quotient.out_eq,Quotient.out_eq] at g

def residual (r : Setoid I) :
    {K // legal K ∧ partition K = r} ≃ {N : Set (Set (Quotient r)) // Reduced N} where
  toFun K := ⟨_,reduced_project K.property.1 K.property.2⟩
  invFun N := ⟨_,lift_legal N.property.1,reduced_lift N.property⟩
  left_inv K := Subtype.ext (lift_project K.property.1 K.property.2.ge)
  right_inv N := Subtype.ext (project_lift N.property.1)

#print axioms span_iff
#print axioms lift_legal
#print axioms project_legal
#print axioms project_lift
#print axioms lift_project
#print axioms reduced_lift
#print axioms reduced_project
#print axioms residual

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
