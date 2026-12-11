import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignWeights.Observable
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignTrace

/-! # Negative eigenvalue multiplicity halfway to scalar entries -/

open Filter MeasureTheory Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnExcursions.OriginalWait
noncomputable section

/-- The negative positions identify a sign of weight r with an r-element subset. -/
theorem card_negative_sign_layer (d r : ℕ) :
    (Finset.univ.filter (fun x : Fin d → Bool => negativeSignCount x=r)).card = d.choose r := by
  classical
  let f (x : Fin d → Bool) := Finset.univ.filter fun i => x i=true
  let B := Finset.univ.filter (fun x : Fin d → Bool => negativeSignCount x=r)
  have hinj : Function.Injective f := by
    intro x y h
    funext i
    have he : x i=true ↔ y i=true := by
      simpa only [f,Finset.mem_filter,Finset.mem_univ,true_and] using
        (show i∈f x ↔ i∈f y by rw [h])
    cases hx : x i <;> cases hy : y i <;> simp_all
  have heq : B.image f = Finset.univ.powersetCard r := by
    ext S
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hx).2⟩
    · intro h
      let x (i : Fin d) := decide (i∈S)
      have hx : f x=S := by ext i; simp [f,x]
      have hc : negativeSignCount x=r := by
        change (f x).card=r
        rw [hx]
        exact (Finset.mem_powersetCard.mp h).2
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,hx⟩
  change B.card=d.choose r
  rw [←Finset.card_image_of_injOn (s:=B) hinj.injOn,heq,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin]

/-- Counting distinct entries once, the observable spectral reflection at the
half-date has binomial negative multiplicity with D−1 independent fair bits. -/
theorem gaussian_scalar_entry_sign_weights :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∀ e : (Fin K → Bool) ≃ Fin (d+1), ∀ r : ℕ,
        Tendsto (fun T : ℝ => midpointSignShare H e
          (Finset.univ.filter (fun x => negativeSignCount x=r)) (entryDates E (physicalArc (1/10)) T))
          atTop (𝓝 ((d.choose r:ℝ)/(2:ℝ)^d)) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K d H E e r
  simpa only [card_negative_sign_layer] using midpoint_sign_share H (hspec k) e
    (Finset.univ.filter fun x => negativeSignCount x=r)

#print axioms gaussian_scalar_entry_sign_weights
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
