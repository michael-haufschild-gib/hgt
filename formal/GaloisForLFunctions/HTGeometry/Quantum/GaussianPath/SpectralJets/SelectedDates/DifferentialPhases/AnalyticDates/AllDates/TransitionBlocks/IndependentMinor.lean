import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PrincipalMinor

/-! # Spectral weights in a transition determinant -/

open Matrix Finset MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section

variable {I J S F L : Type*} [Fintype I] [Fintype S] [DecidableEq S]
  [Field F] [Field L] [Algebra F L]

/-- A square block assembled from its spectral-projector entries. -/
def reading {A : Type*} [CommRing A] (φ : F →+* A)
    (W : I → Matrix S S F) (x : I → A) : Matrix S S A :=
  fun i j => ∑ k, φ (W k i j) * x k

open scoped Classical in
/-- Use the new readings on the selected coordinates and keep the witness elsewhere. -/
def fillWeights {A : Type*} (σ : J ↪ I) (x : J → A) (w : I → A) (k : I) : A :=
  if h : k ∈ Set.range σ then x h.choose else w k

theorem fillWeights_image {A : Type*} (σ : J ↪ I) (x : J → A) (w : I → A) (j : J) :
    fillWeights σ x w (σ j) = x j := by
  classical
  have h : σ j ∈ Set.range σ := ⟨j,rfl⟩
  simp only [fillWeights,dif_pos h,σ.injective h.choose_spec]

private theorem eval_reading {A : Type*} [Field A] [Algebra F A] (σ : J ↪ I)
    (W : I → Matrix S S F) (w : I → F) (x : J → A) :
    aeval x (reading C W (fillWeights σ X (fun k => C (w k)))).det =
      (reading (algebraMap F A) W (fillWeights σ x (fun k => algebraMap F A (w k)))).det := by
  classical
  let φ := (aeval (R:=F) x).toRingHom
  change φ _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change φ (∑ k, _ * _) = ∑ k, _ * _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : k ∈ Set.range σ
  · simp [φ,fillWeights,h]
  · simp [φ,fillWeights,h]

/-- Replacing any group of witness weights by independent readings preserves
a nonzero determinant. The other weights can be held at their witness values. -/
theorem independent_minor (σ : J ↪ I) (W : I → Matrix S S F) (w : I → F)
    (hw : (reading (RingHom.id F) W w).det ≠ 0)
    (x : J → L) (hx : AlgebraicIndependent F x) :
    (reading (algebraMap F L) W (fillWeights σ x (fun k => algebraMap F L (w k)))).det ≠ 0 := by
  classical
  let f := (reading C W (fillWeights σ X (fun k => C (w k)))).det
  have hf : f ≠ 0 := by
    intro hz
    apply hw
    have he := eval_reading σ W w (fun j => w (σ j))
    have hfill : fillWeights σ (fun j => w (σ j)) (fun k => algebraMap F F (w k)) = w := by
      funext k
      by_cases h : k ∈ Set.range σ
      · obtain ⟨j,rfl⟩ := h
        exact fillWeights_image ..
      · simp [fillWeights,h]
    change aeval _ f = _ at he
    rw [hz,map_zero,hfill] at he
    exact he.symm
  rw [←eval_reading σ W w x]
  exact fun he => hf (algebraicIndependent_iff.mp hx _ he)

end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
