import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Grid

/-! # A fixed large class with all charge differences below resolution -/

open Finset
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- One class of the joint charge grid contains at least the average
number of subsets. It depends only on the charge array and the resolution. -/
theorem large_charge_class (x : J → I → ℝ) (hx : ∀ j i, |x j i|≤1) (q w : ℕ) :
    let F := (univ : Finset I).powersetCard q
    ∃ U : Finset (Finset I), U⊆F ∧ F.card≤U.card*(2*w*q+1)^Fintype.card J ∧
      ∀ S∈U, ∀ T∈U, ∀ j, |(w:ℝ)*((∑ i ∈ S, x j i)-(∑ i ∈ T, x j i))|≤1 := by
  classical
  intro F
  let M := (2*w*q+1)^Fintype.card J
  have hM : 0<M := pow_pos (Nat.succ_pos _) _
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  obtain ⟨label,hl⟩ := MatchedCharges.LocalResponses.common_grid x hx q w
  let G (j : Fin M) := F.filter fun S => label S=j
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (G i).card) univ_nonempty
  refine ⟨G j,filter_subset ..,?_,?_⟩
  · have hc := card_le_mul_card_image_of_maps_to (f:=label) (s:=F) (t:=univ)
      (fun _ _ => mem_univ _) (G j).card hj
    simpa only [card_univ,Fintype.card_fin] using hc
  intro S hS T hT
  obtain ⟨hSF,hSj⟩ := mem_filter.mp hS
  obtain ⟨hTF,hTj⟩ := mem_filter.mp hT
  exact hl S hSF T hTF (hSj.trans hTj.symm)

/-- A largest charge class fixed before the circuit, origin and weight threshold. -/
def responseFamily (x : J → I → ℝ) (hx : ∀ j i, |x j i|≤1) (q w : ℕ) : Finset (Finset I) :=
  (large_charge_class x hx q w).choose

#print axioms large_charge_class
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
