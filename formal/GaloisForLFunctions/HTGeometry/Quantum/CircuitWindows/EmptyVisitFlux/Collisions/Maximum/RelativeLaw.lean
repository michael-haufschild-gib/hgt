import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.PhysicalLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.Maximum.GeometricHeights

/-! # Vanishing relative deficit of the collision peak at unchanged tolerance -/
open Set Filter MeasureTheory Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
noncomputable section
open SharpOccupation AccuracyScales.MaximumIntervals

private theorem budget_lt_of_ratio {k m n s : ℕ} (hcmp : (m:ℝ) ≤ tierRatio k*((n:ℝ)+1))
    (hs : tierRatio k*((s:ℝ)+1) < m) : s < n := by
  apply lt_of_not_ge
  intro h
  have hc : (n:ℝ)+1 ≤ (s:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ h
  exact hs.not_ge (hcmp.trans (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by norm_num) _)))

/-- At a fixed prefix, the complete exceptional tolerance cover for the
relative collision comparison has length at most (6K(k+1)+1)π/D. -/
theorem gaussian_collision_tolerance_cover :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
      let δ := Real.pi/(2:ℝ)^K
      let h (j : ℕ) := criticalHeight H (tierBudget k j)
      let A := ⋃ j∈tierIndices k, Ico (h j-δ) (h j)
      volume.real A ≤ ((k+1)*(6*K)+1:ℕ)*δ ∧
        ∀ ε>0, ε∉A → ∃ m : ℕ, IsRecurrentOrbitCircuitMaximumAt H ε m ∧
          ∀ (a : ℝ) (s : ℕ), tierRatio k*((s:ℝ)+1) < m →
            ∃ t, max 0 a < t ∧ ¬Function.Injective (flow w t) ∧
              ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t) := by
  filter_upwards [gaussian_collision_recurrent_maxima] with ω hω k
  intro K H w δ h A
  refine ⟨tier_cover_length k h δ (by dsimp only [δ]; positivity),?_⟩
  intro ε hε hx
  obtain ⟨m,n,hm,hn,hcoll,_⟩ := hω k ε hε
  have hcmp : (m:ℝ) ≤ tierRatio k*((n:ℝ)+1) := by
    apply le_of_not_gt
    intro hd
    obtain ⟨j,hj,hl,hr⟩ := height_of_relative_drop k H (by positivity) hm hn hd
    exact hx (mem_iUnion₂.mpr ⟨j,hj,sub_le_iff_le_add.mpr hr,hl⟩)
  exact ⟨m,hm,fun a s hs => hcoll a s (budget_lt_of_ratio hcmp hs)⟩

/-- Except on a zero-dimensional set of tolerances, arbitrarily late
distinct spectral collisions witness all budgets below the same-error
maximum divided by 2^(1/(k+1)), up to rounding by one gate. -/
theorem gaussian_same_error_relative_collision_peak :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ X : Set ℝ, dimH X=0 ∧ ∀ ε>0, ε∉X →
      ∀ᶠ k : ℕ in atTop, let K := k+3
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let w := fun l => -H.2.isHermitian.eigenvalues l/(2*Real.pi)
        ∃ m : ℕ, IsRecurrentOrbitCircuitMaximumAt H ε m ∧
          ∀ (a : ℝ) (s : ℕ), tierRatio k*((s:ℝ)+1) < m →
            ∃ t, max 0 a < t ∧ ¬Function.Injective (flow w t) ∧
              ¬HasProjectiveCircuitApproximation K ε s (unitaryEvolution H.val t) := by
  filter_upwards [gaussian_collision_recurrent_maxima] with ω hω
  let H (k : ℕ) : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
  let h (k j : ℕ) := criticalHeight (H k) (tierBudget k j)
  let X := {ε : ℝ | ∃ᶠ k : ℕ in atTop, ∃ j∈tierIndices k, |ε-h k j| ≤ Real.pi/(2:ℝ)^(k+3)}
  refine ⟨X,dimH_frequent_tier_heights h,?_⟩
  intro ε hε hx
  have hsafe : ∀ᶠ k : ℕ in atTop, ¬∃ j∈tierIndices k, |ε-h k j| ≤ Real.pi/(2:ℝ)^(k+3) := not_frequently.mp hx
  filter_upwards [hsafe] with k hk
  obtain ⟨m,n,hm,hn,hcoll,_⟩ := hω k ε hε
  have hcmp : (m:ℝ) ≤ tierRatio k*((n:ℝ)+1) := by
    apply le_of_not_gt
    intro hd
    obtain ⟨j,hj,hl,hr⟩ := height_of_relative_drop k (H k) (by positivity) hm hn hd
    apply hk
    refine ⟨j,hj,?_⟩
    change |ε-criticalHeight (H k) (tierBudget k j)| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr hl.le)]
    linarith only [hr]
  exact ⟨m,hm,fun a s hs => hcoll a s (budget_lt_of_ratio hcmp hs)⟩

#print axioms gaussian_collision_tolerance_cover
#print axioms gaussian_same_error_relative_collision_peak
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.Maximum
