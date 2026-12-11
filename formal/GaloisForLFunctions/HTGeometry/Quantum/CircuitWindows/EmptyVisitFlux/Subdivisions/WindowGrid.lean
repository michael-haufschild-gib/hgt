import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.TypicalCrossing

/-! # Detecting a short return excursion on a finite time grid -/

open Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open ReturnExcursions
noncomputable section

/-- Grid shifts covering the symmetric interval about a common offset. -/
def midpointGrid (a R mesh : ℝ) : Finset ℝ :=
  Finset.univ.image (fun j : Fin (plateauGridCount (2*R) mesh) =>
    plateauGridPoint (a-R) mesh j)

theorem midpointGrid_card (a R mesh : ℝ) :
    (midpointGrid a R mesh).card ≤ plateauGridCount (2*R) mesh := by
  simpa only [midpointGrid,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ)
      (f := fun j : Fin (plateauGridCount (2*R) mesh) => plateauGridPoint (a-R) mesh j))

/-- A mesh spanning N−1 steps uses exactly N sample indices. -/
theorem midpointGrid_count {N : ℕ} (hN : 0 < N) {mesh R : ℝ} (hm : 0 < mesh)
    (hR : R = ((N-1 : ℕ):ℝ)*mesh/2) : plateauGridCount (2*R) mesh = N := by
  have h : 2*R/mesh = ((N-1 : ℕ):ℝ) := by rw [hR]; field_simp
  rw [plateauGridCount,h,Nat.ceil_natCast]
  omega

/-- An excursion failure forces a cheap sample on the larger interval's grid.
The same grid of offsets works for every entry date. -/
theorem excursion_failure_grid {K : ℕ}
    (H : selfAdjoint (Matrix (Fin K → Bool) (Fin K → Bool) ℂ)) (P : ℕ)
    {R L mesh G : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) (hm : 0 < mesh)
    (hv : ‖H.val‖*mesh ≤ 1/40)
    (hvisit : ∀ a : ℝ, ∃ t ∈ Icc a (a+G), HasProjectiveCircuitApproximation K
      (1/10) 0 (unitaryEvolution H.val t))
    (t a : ℝ) (hbad : ¬ IsExcursionWindow H P (t/2+a-R) (2*R) G) :
    ∃ b ∈ midpointGrid a L mesh, HasProjectiveCircuitApproximation K (1/5) P
      (unitaryEvolution H.val (t/2+b)) := by
  have hW : 0 ≤ 2*R := by linarith only [hR]
  have hhit : ∃ u ∈ Icc (t/2+a-R) (t/2+a-R+2*R), orbitCircuitDistance H P u ≤ 1/8 := by
    by_contra! h
    exact hbad ⟨h,fun s hs => excursion_of_hard_window H hs hW hvisit h⟩
  obtain ⟨u,hu,hd⟩ := hhit
  obtain ⟨j,hj⟩ := exists_plateauGrid_near hm (a-L)
    (t := u-t/2) (show u-t/2 ∈ Icc (a-L) (a-L+2*L) from
      ⟨by linarith only [hu.1,hRL],by linarith only [hu.2,hRL]⟩)
  let b := plateauGridPoint (a-L) mesh j
  have hb : b ∈ midpointGrid a L mesh := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  refine ⟨b,hb,(hasProjectiveCircuitApproximation_iff_infDist _ _ _).mpr ?_⟩
  have htime : |u-(t/2+b)| ≤ mesh := by
    rwa [show u-(t/2+b) = (u-t/2)-b by ring]
  have hdist := (orbitCircuitDistance_lipschitz H P).dist_le_mul u (t/2+b)
  simp only [Real.dist_eq] at hdist
  have hclose : |orbitCircuitDistance H P u - orbitCircuitDistance H P (t/2+b)| ≤ 1/40 :=
    hdist.trans ((mul_le_mul_of_nonneg_left htime (norm_nonneg _)).trans hv)
  change orbitCircuitDistance H P (t/2+b) ≤ 1/5
  linarith only [(abs_le.mp hclose).1,hd]

#print axioms excursion_failure_grid
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
