import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Rank.NecessaryOrder.Physical

/-! # Bounds on the least order of a full projective minor -/

open Matrix MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
open NecessaryOrder
noncomputable section

theorem full_order {K : ℕ} {w : Rows K} (hw : short w)
    {θ : Coordinates K → ℝ} (hd : (matrix w θ).det ≠ 0) : HasFullOrder K θ (K/2+1) := by
  obtain ⟨k,hk,hu⟩ := hw.1
  let v (i) := (w i).getD []
  refine ⟨k,v,?_,?_⟩
  · intro i
    cases h : w i with
    | none => simp [v,h]
    | some t => exact (by simpa only [v,h,Option.getD_some] using hw.bound i t h)
  · have he : (Matrix.of fun i j => if i=k then (1:ℝ)
        else realMixed (v i) (fun y => levels K y j) θ) = matrix w θ := by
      ext i j
      by_cases hi : i=k
      · subst i
        simp [matrix,hk]
      · cases h : w i with
        | none => exact (hi (hu i h)).elim
        | some t => simp [matrix,v,h,hi]
    exact he.symm ▸ hd

/-- The least order is strictly above K/9 for K≥54 and at most ⌊K/2⌋+1
for K≥3, simultaneously on one draw. -/
theorem gaussian_least_full_order :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let θ := sample k ω
      ∃ L, HasFullOrder K θ L ∧ (∀ r, HasFullOrder K θ r → L ≤ r) ∧
        L ≤ K/2+1 ∧ (54 ≤ K → K < 9*L) := by
  obtain ⟨w,hw,hm⟩ := gaussian_sorted_rank
  filter_upwards [hm,NecessaryOrder.gaussian_least_order] with ω hdet hmin
  intro k K θ
  obtain ⟨L,hL,hl,_,hb⟩ := hmin k
  exact ⟨L,hL,hl,hl _ (full_order (hw k) (hdet k)),fun h => hb (by dsimp [K] at h; omega)⟩

#print axioms gaussian_least_full_order
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
