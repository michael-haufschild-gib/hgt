import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.PhysicalWindow
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.Box
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.IncrementClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.LinearCap.GaussianSector

/-! # A square-root seam tail for the original crossing and first returns -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open Set MeasureTheory Filter Real SeparablePhases PrescribedTimes Dephasing.GappedSpin.CentralCut
open private crossing_least from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin

private theorem cut_window {C : ℝ} (hbox : ∀ n (a : Fin (n+1)) (T : ℝ), 1≤T →
    let K := n+2
    let M := Fintype.card (PathLabel n)
    let ρ := seamFraction/((M:ℝ)*3^K)
    let w := sepCarrier n (1/3^K) 0
    ∃ E : Set (PathLabel n → ℝ), MeasurableSet E ∧
      exp (-C*(K:ℝ)^2)≤(sqrt T)^9*(NearDiagonal.BlockMergers.standardLaw (PathLabel n)).real E ∧
      ∀ x∈E, (∀ i, |x i-w i| ≤ρ) ∧ ∀ j, |x (.inr (a,j))| ≤ρ/sqrt T)
    (l r q : ℕ) (T : ℝ) (hT : 1≤T) (hq : T≤(2:ℝ)^q) :
    let n := l+r+2
    let K := n+2
    ∃ E : Set (PathLabel n → ℝ), MeasurableSet E ∧
      exp (-C*(K:ℝ)^2)≤(sqrt T)^9*(NearDiagonal.BlockMergers.standardLaw (PathLabel n)).real E ∧
      ∀ x∈E, ∀ t : ℝ, |t| ≤T → HasProjectiveCircuitApproximation K (1/100)
        (bondCost (l+2) (r+2) q) (unitaryEvolution (pathHamiltonian (WithLp.toLp 2 x : PathShell n)) t) := by
  intro n K
  obtain ⟨E,hE,hp,hw⟩ := hbox n ⟨l+1,by dsimp only [n]; omega⟩ T hT
  exact ⟨E,hE,hp,fun x hx => physical_window l r q x T hT hq (hw x hx).1 (hw x hx).2⟩

/-- Up to doubly exponential time, a physical Gaussian sector of mass at least
exp(-CK²) T⁻⁹ᐟ² delays both the actual robust crossing and every original
first return at half its circuit budget. -/
theorem square_root_seam_original_wait :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let K := n+2
      let P := nearHilbertContinuousCircuitBudget K
      ∀ T ∈ Icc (1:ℝ) ((2:ℝ)^(2^(6*(K/24)):ℕ)),
        ∃ E : Set PathPauliDisorder, MeasurableSet E ∧
          exp (-C*(K:ℝ)^2)≤(sqrt T)^9*pathPauliDisorderLaw.real E ∧
          ∀ᵐ ω ∂pathPauliDisorderLaw, ω∈E →
            let u := pathPauliDisorderShell ω n
            let x := fun i => u (pathCoeffEquiv n i)
            let σ := crossingOrigin n P (9/80) x
            IsLeast {t : ℝ | 0 ≤ t ∧ 9/80 ≤ pathGateDistance n P x t} σ ∧
              T < σ ∧ ∀ s ≤ P/2, T < crossingWait n P s x := by
  obtain ⟨C,hC,hbox⟩ := gaussian_seam_box ⟨seamFraction_pos,seamFraction_small.trans (by norm_num)⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [delay_of_cheap,eventually_ge_atTop 768] with k hd hk
  intro n K P T hT
  let h := K/24
  let m := 8*h
  let l := m-2
  let r := K-m-2
  have hl : l+2=m := by dsimp only [l,m,h,K,n]; omega
  have hr : r+2=K-m := by dsimp only [r,m,h,K,n]; omega
  have he : l+r+2=n := by dsimp only [l,r,m,h,K,n]; omega
  have hc := cut_window hbox l r (2^(6*h)) T hT.1 hT.2
  rw [he,hl,hr] at hc
  obtain ⟨F,hF,hprob,hwin⟩ := hc
  let Y := fun (ω : PathPauliDisorder) i => pathPauliDisorderShell ω n i
  have hY := AccuracyScales.TenthPlateau.measurePreserving_pathDisorder_labels n
  refine ⟨Y ⁻¹' F,hF.preimage hY.measurable,hprob.trans_eq (congrArg ((sqrt T)^9*·)
    (hY.measureReal_preimage hF.nullMeasurableSet).symm),?_⟩
  filter_upwards [hd] with ω hω
  intro hE
  obtain ⟨ho,hw⟩ := hω T (zero_lt_one.trans_le hT.1) _ (fractional_register_budget K
    (by dsimp only [K,n]; omega)) (hwin (Y ω) hE)
  refine ⟨crossing_least ?_,ho,hw⟩
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  rw [crossingOrigin,he,Real.sInf_empty] at ho
  linarith only [ho,hT.1]

#print axioms square_root_seam_original_wait
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
