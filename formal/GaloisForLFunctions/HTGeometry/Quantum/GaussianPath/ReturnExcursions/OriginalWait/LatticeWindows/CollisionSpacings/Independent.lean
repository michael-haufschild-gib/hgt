import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PathBasis
import GaloisForLFunctions.HTGeometry.ArbitraryGraphLocalHamiltonianGenericityLaw
import GaloisForLFunctions.HTGeometry.FiniteAndersonProjectiveGenericityLaw

/-! # Rational independence of all normalized spacing directions -/

open Set
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
noncomputable section

/-- Normalization by the colliding edge converts that edge to the unit winding.
The unit and all remaining path coordinates are rationally independent. -/
theorem independent_directions {I : Type*} [Fintype I] {m : ℕ} {a b : I}
    (w : I → ℝ) (hw : MaximallyProjectiveEnergy w) (hgap : w b < w a)
    (e : Fin (m+1) ≃ {i : I // i≠a}) :
    LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b e)) := by
  classical
  let g := w a-w b
  let v (i : I) := g⁻¹*w i
  have hg : g≠0 := (sub_pos.mpr hgap).ne'
  have hv : MaximallyProjectiveEnergy v := hw.const_mul (inv_ne_zero hg)
  have hba : b≠a := fun h => hgap.ne (congrArg w h)
  have hroot : v a-v b=1 := by
    dsimp only [v]
    rw [←mul_sub,inv_mul_cancel₀ hg]
  have hside : edgeGap v e=direction w b e := by
    funext j
    dsimp only [edgeGap,v,direction]
    rw [←mul_sub, div_eq_inv_mul]
  have hc : Fintype.card I-1=m+1 := by
    simpa only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin] using (Fintype.card_congr e).symm
  have hs : Submodule.span ℚ (range (fun p : I×I => v p.1-v p.2))=anchoredGapSubspace v a := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      have one (k : I) : v k-v a ∈ anchoredGapSubspace v a := Submodule.subset_span ⟨k,rfl⟩
      change v i-v j ∈ anchoredGapSubspace v a
      simpa only [sub_sub_sub_cancel_right] using (anchoredGapSubspace v a).sub_mem (one i) (one j)
    · exact Submodule.span_mono fun _ ⟨i,hi⟩ => ⟨(i,a),hi⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin (m+1))=Module.finrank ℚ (Submodule.span ℚ _)
  rw [←hroot,←hside,path_span ℚ v hba e,hs,Fintype.card_fin]
  exact ((anchoredTemporalRank_eq_card_sub_one_of_maximallyProjective v hv a).trans hc).symm

#print axioms independent_directions
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
