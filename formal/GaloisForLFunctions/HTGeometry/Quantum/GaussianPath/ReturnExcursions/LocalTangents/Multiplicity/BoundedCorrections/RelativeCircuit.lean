import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.TenthArc
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.ShortWord

/-! # Quantitative improvement of an arbitrary physical circuit fit at one tenth -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open SpectralApproximation.DensityWitnesses.Polar
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Bits (N : ℕ) := Fin N → Bool
private abbrev Reg (N : ℕ) := Matrix (Bits N) (Bits N) ℂ
local instance relativeRegisterAlgebra (N : ℕ) : CStarAlgebra (Reg N) where

/-- Diagonalize the relative error of an actual circuit. Every choice of
edge width then gives a better physical fit, with the number of additional
gates determined by eigenvalue counts for that same error operator. -/
theorem relative_cluster_gain {N : ℕ} (hN : 2≤N) (U : unitary (Reg N))
    (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1) (hfit : ‖U.val-z • C.eval.val‖≤1/10) :
    ∃ (V : unitary (Reg N)) (u : Bits N → ℂ), (∀ i, ‖u i‖=1) ∧
      star V.val*(U.val*star (z • C.eval.val))*V.val=diagonal u ∧
      ∀ γ : ℝ, 0≤γ → γ≤1/400 → let b := (16*(2:ℝ)^N)⁻¹
        HasProjectiveCircuitApproximation N (Real.sqrt ((1/10:ℝ)^2-(γ*b/64)*b))
          (C.gateCount+((edgeLevels u γ).card^2+1)*(2*N+1)) U.val := by
  let Q := phased C z hz
  let R := U*Q⁻¹
  obtain ⟨V,u,hu,hV⟩ := unitary_phase_basis R
  let φ := Unitary.conjStarAlgAut ℂ (Reg N) V
  have hd : φ.symm R.val=diagonal u := hV
  have hr : φ (diagonal u)=R.val := by rw [←hd,StarAlgEquiv.apply_symm_apply]
  have he : ‖R.val-1‖≤1/10 := by
    have h : R.val-1=(U.val-Q.val)*star Q.val := by
      rw [sub_mul,(Unitary.mem_iff.mp Q.2).2]
      rfl
    rw [h]
    have hQ : star Q.val∈unitary (Reg N) := (Q⁻¹).2
    rw [CStarRing.norm_mul_mem_unitary _ hQ]
    exact hfit
  have hg : ‖diagonal u-1‖≤1/10 := by
    rw [←hd,←map_one φ.symm,←map_sub,NonUnitalStarAlgHom.norm_map φ.symm φ.symm.injective]
    exact he
  have hbase (i : Bits N) : 199/200≤(u i).re := by
    have h := (norm_entry_le_l2_opNorm (diagonal u-1) i i).trans hg
    simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.one_apply_eq] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,hu,Complex.normSq_one] at hs
    simp only [map_one,mul_one,one_pow] at hs
    linarith only [hs]
  refine ⟨V,u,hu,hV,fun γ hγ hγ' => ?_⟩
  have h := tenth_arc_gain hN V u hu hbase γ hγ hγ'
  change HasProjectiveCircuitApproximation _ _ _ (φ (diagonal u)) at h
  rw [hr] at h
  have hQ : HasProjectiveCircuitApproximation N 0 C.gateCount Q.val := ⟨z,hz,C,le_rfl,by simp [Q,phased]⟩
  have hip := LocalPatches.approx_product Q.2 h hQ
  have hprod : R.val*Q.val=U.val := congrArg Subtype.val (show R*Q=U by dsimp [R]; group)
  simpa only [add_zero,hprod,Nat.add_comm C.gateCount] using hip

#print axioms relative_cluster_gain
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
