import GaloisForLFunctions.HTGeometry.UniformObservations.OriginCount

/-!
# All labellings of a rectangle give admissible tables

A labelling identifies each alternative with one cell. The associated
table accepts exactly the partial matchings. The number of rejections
at any reference is independent of this labelling.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture

variable {E I J : Type*} (e : E ≃ I × J)

def arranged : Set (Set E) :=
  {S | Set.InjOn (fun x => (e x).1) S ∧ Set.InjOn (fun x => (e x).2) S}

theorem touches (x y : E) :
    Touch (arranged e) x y ↔ (e x).1 = (e y).1 ∨ (e x).2 = (e y).2 := by
  have p : Presents (arranged e) (fun x => (e x).1) (fun x => (e x).2) :=
    ⟨e.injective,fun _ => Iff.rfl⟩
  exact p.touch x y

def cross (x y : E) := e.symm ((e x).1,(e y).2)

theorem cross_eq (x y : E) : e (cross e x y) = ((e x).1,(e y).2) :=
  e.apply_symm_apply _

theorem responds : Binary.Responds (arranged e) (cross e) := by
  refine ⟨?_,?_,?_⟩
  · intro x y t
    rcases (touches e _ _).mp t with l|r
    · right
      exact e.injective ((cross_eq e _ _).trans (Prod.ext l rfl))
    left
    exact e.injective ((cross_eq e _ _).trans (Prod.ext rfl r.symm))
  · intro x y z
    rw [touches,touches,cross_eq,cross_eq,cross_eq,cross_eq]
    exact ⟨.inl rfl,.inr rfl⟩
  intro x y z t
  rw [touches,cross_eq,cross_eq] at t
  rcases t with l|r
  · right
    exact e.injective ((cross_eq e _ _).trans (Prod.ext l.symm rfl))
  left
  exact e.injective ((cross_eq e _ _).trans (Prod.ext rfl r))

variable [Fintype E]

theorem closed_table : Mixes (accepted (returned (arranged e))) :=
  (mixes_iff _).mpr ⟨_,responds e⟩

variable [Fintype I] [Fintype J]

theorem dimensions (o : E) :
    Shape (accepted (returned (arranged e))) o (Fintype.card I) (Fintype.card J) :=
  ⟨(cross_count e o (touches e o)).symm,by rw [← Fintype.card_prod,Fintype.card_congr e]⟩

theorem same_count (o : E) (f : E ≃ I × J) :
    (rejected (accepted (returned (arranged e))) o).card =
      (rejected (accepted (returned (arranged f))) o).card :=
  Nat.add_right_cancel ((dimensions e o).1.symm.trans (dimensions f o).1)

theorem prediction (o : E) :
    Predicts (accepted (returned (arranged e))) o ↔
      Fintype.card I = 1 ∨ Fintype.card J = 1 ∨ Fintype.card I = Fintype.card J := by
  rw [predicts_iff (responds e)]
  rcases (shape_iff (responds e) o _ _).mp (dimensions e o) with ⟨a,b⟩|⟨a,b⟩ <;> omega

/-- Both examples have sixteen sites and the test is independent of
the identity of the marked site and of all other labels. -/
theorem sixteen (a : E ≃ Fin 4 × Fin 4) (b : E ≃ Fin 2 × Fin 8) (o : E) :
    Fintype.card E = 16 ∧
    (rejected (accepted (returned (arranged a))) o).card = 6 ∧
    (rejected (accepted (returned (arranged b))) o).card = 8 ∧
    Predicts (accepted (returned (arranged a))) o ∧
    ¬ Predicts (accepted (returned (arranged b))) o := by
  obtain ⟨u,n⟩ := dimensions a o
  have v := (dimensions b o).1
  rw [prediction,prediction]
  simp only [Fintype.card_fin] at u n v ⊢
  exact ⟨n.symm,Nat.add_right_cancel u.symm,Nat.add_right_cancel v.symm,
    by decide,by decide⟩

#print axioms responds
#print axioms closed_table
#print axioms dimensions
#print axioms prediction
#print axioms sixteen

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
