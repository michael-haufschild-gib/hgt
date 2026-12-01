import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.RootScale.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.MovingDates.Passages.Terminal

/-! # The final descent and rebound at the first low return from the near-Hilbert crossing -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
open RepeatedGates.PhysicalBlocks PrecisionReturns
noncomputable section
private abbrev Reg (k : ℕ) := Matrix (Fin k→Bool) (Fin k→Bool) ℂ

/-- At the selected first low return, the surrounding open interval
below the one-sweep crossing level has both half-widths of order
K⁻¹⁄². Its left endpoint still selects that very first return. -/
theorem gaussian_root_scale_terminal_descent :
    ∃ b>(0:ℝ), ∃ L>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let N : ℝ := (k+2:ℕ)
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ w∈Ico 0 σ, orbitCircuitDistance H P w<9/80) ∧
        ∀ r q : ℕ, ((2*r+q:ℕ):ℝ)≤b*N → let v := firstVisit H σ r (1/10)
          let f := orbitCircuitDistance H (k+2+(r+q))
          ∃ a z : ℝ, σ≤a ∧ a<v ∧ v<z ∧ f a=9/80 ∧ f z=9/80 ∧
            (∀ w∈Ioo a z, f w<9/80) ∧ firstVisit H a r (1/10)=v ∧
            ∀ u∈({v-a,z-v} : Set ℝ), L≤(K:ℝ)*u^2 ∧ u^2≤A/N := by
  obtain ⟨b,hb,L,hL,A,hA,hpass⟩ := gaussian_one_sweep_first_passage (by norm_num : (0:ℝ)<1)
  refine ⟨b,hb,L,hL,A,hA,terminal_descent_of_passages (p:=2) (fun n _ => A/((n+1:ℕ):ℝ)) hL ?_⟩
  filter_upwards [hpass] with ω hω
  filter_upwards [hω,eventually_ge_atTop ⌈A⌉₊] with n hn hk
  intro N H v r q m hbudget hv τ f
  let j := n+1+(r+q)
  have hr : r≤j := by dsimp only [j]; omega
  have hd : n+1-(j-r)=0 := by dsimp only [j]; omega
  have hcount : ((r+j:ℕ):ℝ)≤(1+b)*N := by
    have he : ((r+j:ℕ):ℝ)=N+m := by dsimp only [j,N,m]; push_cast; ring
    rw [he]
    linarith only [hbudget]
  obtain ⟨u,hmin,he,hl,hu⟩ := hn v r j hr (by rw [hd,Nat.cast_zero,zero_pow (by decide : 20≠0)]; positivity)
    hcount hv (9/80) (by constructor <;> norm_num)
  have hτ : τ=u := hmin.csInf_eq
  rw [hτ]
  have hN : 0<N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsq : u^2≤A/N := (le_div_iff₀ hN).mpr ((mul_comm ..).le.trans hu)
  have hAN : A≤N := (Nat.le_ceil A).trans (Nat.cast_le.mpr (show ⌈A⌉₊≤n+1 by omega))
  have hu₁ : u≤1 := by
    by_contra! h
    exact (hsq.trans ((div_le_one hN).mpr hAN)).not_gt (one_lt_pow₀ h (by decide : 2≠0))
  exact ⟨⟨hmin.1.1,hu₁⟩,hsq,hl.le,he,fun x hx => lt_of_not_ge (fun hh => hx.2.not_ge (hmin.2 ⟨hx.1,hh⟩))⟩

#print axioms gaussian_root_scale_terminal_descent
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
