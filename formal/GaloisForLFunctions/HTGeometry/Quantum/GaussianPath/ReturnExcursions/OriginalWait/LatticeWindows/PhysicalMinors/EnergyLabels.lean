import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.PhysicalMinors.Supremum

/-! # Physical subgroup tests in the original spectral labels -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
open KleinbockMargulis CollisionSpacings SpectralJets.OrderedCrossings
open private common_order from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.MovingParameters
noncomputable section

/-- The same ordering permutation works for every Hermitian matrix.
Consequently a selection made at one disorder sample specifies a fixed
family of normalized gaps on all physical prefixes of this size. -/
theorem physical_labels (n : ℕ) {m k : ℕ} (hm : m+2=2^(n+2)) (hk : k ≤ m)
    {a b : Fin (n+2)→Bool} (hab : a ≠ b) (e : Fin (m+1) ≃ {i : Fin (n+2)→Bool // i ≠ a})
    (f : Fin k ↪ Fin m) (W : Submodule ℚ (Fin (k+1)→ℚ)) :
    let ρ := 1/((k:ℝ)+1)
    let s := 4*(m:ℝ)/((k:ℝ)+1)
    ∃ u : PathShell n, let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
      (∀ l, |u l| ≤ 1/2) ∧ Function.Injective E ∧
      ρ ≤ latticeWedgeNorm (windingLattice (ρ/s^k) (fun _=>s) (direction E b e ∘ f)) W := by
  intro ρ s
  obtain ⟨q,hq⟩ := common_order (qubitConfigFin (n+2))
  let d := q.symm
  let e' := e.trans (Equiv.subtypeEquiv d (fun i => not_congr d.apply_eq_iff_eq.symm) :
    {i // i ≠ a}  ≃  {i // i ≠ d a})
  obtain ⟨u,hu,hord,hscale⟩ := all_selected_ranks n hm hk (d.injective.ne hab) e' f W
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  have he (i) : orderedLevels u (d i)=E i := by
    rw [orderedLevels,hq]
    exact congrArg E (q.apply_symm_apply i)
  have hinj : Function.Injective E := by
    intro i j hij
    exact d.injective (hord.injective ((he i).trans (hij.trans (he j).symm)))
  have hy : direction (orderedLevels u) (d b) e'=direction E b e := by
    funext i
    change (orderedLevels u (d (e i.succ).val)-orderedLevels u (d (e i.castSucc).val))/
      (orderedLevels u (d a)-orderedLevels u (d b))=_
    rw [he,he,he,he]
    rfl
  rw [hy] at hscale
  exact ⟨u,hu,hinj,hscale⟩

#print axioms physical_labels
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
