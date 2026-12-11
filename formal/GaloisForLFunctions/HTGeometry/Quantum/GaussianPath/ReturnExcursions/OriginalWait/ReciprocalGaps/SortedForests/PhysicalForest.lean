import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests.PhysicalGrid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests.Cell

/-! # A compressed deterministic catalogue of admissible boxes for physical scalar collisions -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open PrescribedTimes EmptyVisitFlux SharpOccupation Real MeasureTheory Finset Filter Set
open PrecisionReturns.LatticeWindows PrecisionReturns.LatticeWindows.CollisionSpacings
open scoped Classical

private theorem dim_bound (k : ℕ) : 4 ≤ 2^(k+2) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+2)

/-- A fixed enumeration of all labels except the deleted pivot. -/
def eraseOrder (k : ℕ) (a : Bits (k+2)) : Fin ((2^(k+2)-2)+1) ≃ {i : Bits (k+2) // i≠a} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun i => i=a),Fintype.card_subtype_eq]
    have hd : Fintype.card (Bits (k+2))=2^(k+2) := by
      change Fintype.card (Fin (k+2) → Bool)=_
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [hd]; have := dim_bound k; omega)

/-- Membership certifies the actual pivot winding and every transverse winding bound.
Only the centre and pivot choose the forest and its box. -/
def certifies {k : ℕ} (z E : Bits (k+2)→ℝ) (a b : Bits (k+2)) (t : ℝ) : Prop :=
  let m : ℕ := 2^(k+2)-2
  let η := 1/(256*((m:ℝ)+2))
  let w := fun i => -E i/(2*π)
  let e := centreOrder Subtype.val (eraseOrder k a) z
  let ρ := fun j => edgeRadius (fun i => residual (z (e i).val)) η j+η
  let q := fun j => ⌊z j+1/2⌋
  (∀ i, 0 < ρ i) ∧ (∑ i, ρ i) ≤ 2*physicalArc (1/10) ∧ AdmissibleBoxScales m ((4:ℝ)^m) ρ ∧
    let N := -q b
    (N:ℝ)=t*(w a-w b) ∧ ∀ j : Fin m,
      |(N:ℝ)*direction w b e j-((q (e j.succ).val-q (e j.castSucc).val:ℤ):ℝ)| < ρ j

/-- Every scalar collision, including the collision in the original scalar return component,
matches a box selected from the same finite family fixed before the Gaussian draw. -/
theorem gaussian_collision_forests :
    ∃ G : (n T : ℕ) → Finset (Bits (n+2)→ℝ),
      (∀ n T, let B := max (n+2) T
        let p := Fintype.card (PrefixIndex n)
        let D := 2^(n+2)
        let L := 1024*D*(p+1)*(B+1)
        (G n T).card ≤ D*(2*B*L+1)^(p+1)) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let u := pathPauliDisorderShell ω (k+1)
        let H : selfAdjoint (SharpOccupation.Register (k+3)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
        let E := H.2.isHermitian.eigenvalues
        let w := fun j => -E j/(2*π)
        ∀ T : ℕ, ∀ t : ℝ, |t/(2*π)| ≤ T → t∈SharpOccupation.visitSet H 0 (1/10) →
          ∀ a, ∃ z∈G (k+1) T, ∀ b, a≠b → flow w t a=flow w t b → certifies z E a b t := by
  obtain ⟨G,hG,hphys⟩ := gaussian_fine_spectra
  refine ⟨G,hG,?_⟩
  filter_upwards [hphys,gaussian_path_all_prefixes_maximally_projective] with ω hω hinj
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hω] with k hk
  intro u H E w T t ht hf a
  obtain ⟨z,hz,hnear⟩ := hk T t ht a
  refine ⟨z,hz,fun b hab hcol => ?_⟩
  let D : ℕ := 2^(k+1+2)
  let m := D-2
  have hD : 4≤D := dim_bound (k+1)
  have hm : 0 < m := by dsimp only [m]; omega
  have hid : (m:ℝ)+2=(D:ℝ) := by exact_mod_cast (show m+2=D by dsimp only [m]; omega)
  have hp := (physical_visit H (by norm_num : (0:ℝ) < 1/10)
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num) : (1/10:ℝ) < sqrt 2) t).mpr hf
  have hn (j) : |t/(2*π)*(E a-E j)-z j| ≤ 1/(256*((m:ℝ)+2)) := by
    rw [hid]; exact hnear j
  exact cell_collision hm a b (eraseOrder (k+1) a) E z ((hinj k).injective.ne hab) hn hp hcol

#print axioms gaussian_collision_forests
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
