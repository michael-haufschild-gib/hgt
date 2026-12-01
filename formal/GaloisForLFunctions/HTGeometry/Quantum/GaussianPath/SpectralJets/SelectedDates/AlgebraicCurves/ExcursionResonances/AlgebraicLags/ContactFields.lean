import GaloisForLFunctions.HTGeometry.TranscendenceSubfamilyExtraction
import GaloisForLFunctions.HTGeometry.FiniteFieldGeneratorIndependence
import GaloisForLFunctions.HTGeometry.BigradedCorank

/-! # Prescribed constants in fields of contact phases -/

open Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

private theorem independent_of_algebraic_family {K I J : Type} [Field K] [Algebra K ℂ]
    [Fintype I] [Fintype J] (p : I → ℂ) (y : J → ℂ) (hy : AlgebraicIndependent K y)
    (ha : ∀ j, IsAlgebraic (IntermediateField.adjoin K (range p)) (y j))
    (hcard : Fintype.card I = Fintype.card J) : AlgebraicIndependent K p := by
  let A := IntermediateField.adjoin K (range p)
  let L := (algebraicClosure A ℂ).restrictScalars K
  let u (j : J) : L := ⟨y j,mem_algebraicClosure_iff.mpr (ha j)⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp L.val hy
  have hd := hu.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype,trdeg_algebraicClosure_restrictScalars_eq,←hcard] at hd
  obtain ⟨f,hf⟩ := exists_algebraicIndependent_subfamily p hd
  exact algebraicIndependent_of_independent_family_mem_adjoin p (fun i => p (f i)) hf
    (fun _ => IntermediateField.subset_adjoin K _ (mem_range_self _)) (by simp)

/-- If precisely one independent coordinate is lost at a contact and all
remaining coordinates survive adjoining a prescribed transcendental constant,
that constant stays transcendental over the whole contact field. -/
theorem contact_field_constant {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (x : X → ℂ) (p : I → ℂ) (y : J → ℂ) (c : ℂ) (hc : Transcendental ℚ c)
    (hx : AlgebraicIndependent (IntermediateField.adjoin ℚ (range fun _ : Unit => c)) x)
    (hy : AlgebraicIndependent (IntermediateField.adjoin
      (IntermediateField.adjoin ℚ (range fun _ : Unit => c)) (range x)) y)
    (hp : ¬AlgebraicIndependent (IntermediateField.adjoin ℚ (range x)) p)
    (hcard : Fintype.card I = Fintype.card J + 1)
    (hm : ∀ j, y j ∈ IntermediateField.adjoin ℚ (range (Sum.elim p x))) :
    Transcendental (IntermediateField.adjoin ℚ (range (Sum.elim p x))) c := by
  let z := fun _ : Unit => c
  let F := IntermediateField.adjoin ℚ (range z)
  have hz : AlgebraicIndependent ℚ z := algebraicIndependent_unique_type_iff.mpr hc
  have hxy : AlgebraicIndependent F (Sum.elim y x) :=
    (algebraicIndependent_sumElim_intermediateField_iff x y).mpr ⟨hx,hy⟩
  have hall := (algebraicIndependent_sumElim_intermediateField_iff z (Sum.elim y x)).mpr ⟨hz,hxy⟩
  intro hca
  let A := IntermediateField.adjoin ℚ (range (Sum.elim p x))
  have ha (j : (J ⊕ X) ⊕ Unit) : IsAlgebraic A (Sum.elim (Sum.elim y x) z j) := by
    rcases j with (j|j)
    · rcases j with (j|i)
      · exact isAlgebraic_algebraMap (⟨_,hm j⟩ : A)
      · have h : x i ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr i,rfl⟩
        exact isAlgebraic_algebraMap (⟨_,h⟩ : A)
    · exact hca
  have hi := independent_of_algebraic_family (Sum.elim p x) _ hall ha (by
    simp only [Fintype.card_sum,Fintype.card_unit,hcard]; omega)
  exact hp ((algebraicIndependent_sumElim_intermediateField_iff x p).mp hi).2

#print axioms contact_field_constant
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
