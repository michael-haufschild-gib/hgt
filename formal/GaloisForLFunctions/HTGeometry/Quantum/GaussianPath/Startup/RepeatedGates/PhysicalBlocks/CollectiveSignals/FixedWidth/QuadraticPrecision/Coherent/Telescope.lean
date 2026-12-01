import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.LocalStates

/-! # Summing coherent increments over disjoint blocks -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- A positive increment for every state supported on previous blocks
charges the number of blocks against twice the operator norm. -/
theorem sum_state_increments {N : ℕ} {J : Type*} [Fintype J] (F : Reg N) (S : J → Finset (Fin N))
    (hd : ∀ i j, i≠j → Disjoint (S i) (S j)) (a : ℝ)
    (hstep : ∀ (i : J) (s : Finset (Fin N)), Disjoint s (S i) → ∀ ρ : Reg N,
      IsSiteSupported s ρ → ρ.PosSemidef → ρ.trace=1 →
      ∃ R : Reg N, R.PosSemidef ∧ R.trace=1 ∧ IsSiteSupported (s∪S i) R ∧
        (ρ*F).trace.im+a≤(R*F).trace.im) :
    (Fintype.card J:ℝ)*a≤2*‖F‖ := by
  classical
  let D := Fintype.card (Fin N → Bool)
  have hD : 0<(D:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Ω := (D:ℝ)⁻¹ • (1:Reg N)
  have hΩ : Ω.PosSemidef := Matrix.PosSemidef.one.smul (inv_nonneg.mpr hD.le)
  have htr : Ω.trace=1 := by
    simp only [Ω,←Complex.coe_smul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,D]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hInd (s : Finset J) : ∃ R : Reg N, R.PosSemidef ∧ R.trace=1 ∧ IsSiteSupported (s.biUnion S) R ∧
      (Ω*F).trace.im+(s.card:ℝ)*a≤(R*F).trace.im := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Ω,hΩ,htr,?_,?_⟩
      · rw [biUnion_empty]
        change IsSiteSupported ∅ ((D:ℝ)⁻¹ • (1:Reg N))
        rw [←Complex.coe_smul]
        exact IsSiteSupported.complex_smul _ isSiteSupported_one
      · simp
    | @insert j s hj ih =>
      obtain ⟨ρ,hρ,ht,hs,ha⟩ := ih
      have hdis : Disjoint (s.biUnion S) (S j) := by
        apply Finset.disjoint_left.mpr
        intro x hx hxj
        obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hd i j (fun he => hj (he ▸ hi))) hxi hxj
      obtain ⟨R,hR,htR,hRS,hinc⟩ := hstep j _ hdis ρ hs hρ ht
      refine ⟨R,hR,htR,?_,?_⟩
      · rw [biUnion_insert,union_comm]
        exact hRS
      · rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith only [ha,hinc]
  obtain ⟨R,hR,ht,_,hh⟩ := hInd univ
  rw [card_univ] at hh
  have hlow := (neg_abs_le (Ω*F).trace.im).trans' (neg_le_neg
    ((Complex.abs_im_le_norm _).trans (norm_trace_densityMatrix_mul_le hΩ htr F)))
  have hhi := (Complex.im_le_norm _).trans (norm_trace_densityMatrix_mul_le hR ht F)
  linarith only [hh,hlow,hhi]

#print axioms sum_state_increments
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
