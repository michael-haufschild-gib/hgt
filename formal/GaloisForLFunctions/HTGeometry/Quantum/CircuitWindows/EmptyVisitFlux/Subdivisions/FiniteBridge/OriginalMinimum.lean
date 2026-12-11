import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.FirstLabel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint

/-! # The original scalar return is the unique minimum of the marked clocks -/

open Filter MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- After the original robust crossing the first affordable scalar date is
exactly the least of all the first signed entry dates. One label attains it.
The early-label fraction bound holds at this same trajectory-selected origin. -/
theorem gaussian_original_first_entry_minimum :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let G := (2:ℝ)^((2^K:ℕ)^q)
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ s ∈ Ico 0 σ, orbitCircuitDistance H P s<9/80) ∧
        ∃ e : (Fin K → Bool) ≃ Fin (d+1),
          let S := signedEntriesAfter H e σ
          let v := PrecisionReturns.firstVisit H σ 0 (1/10)
          let f (x : Fin d → Bool) := sInf (S x)
          v = Finset.univ.inf' Finset.univ_nonempty f ∧ (∃! x, f x=v) ∧
          (∀ x, IsLeast (S x) (f x) ∧ f x≤σ+1+2*G) ∧
          ∀ j : ℕ, j+1≤d → (firstLabelsBy H e σ ((2:ℝ)^j)).card*2^(d-(j+1)) ≤ 2^d := by
  obtain ⟨q,hwait⟩ := gaussian_first_signed_entry_waits
  refine ⟨q,?_⟩
  filter_upwards [hwait,ReturnExcursions.OriginalWait.gaussian_original_scalar_midpoint_sign]
    with ω hw hc
  filter_upwards [hw,hc] with k hw hc
  intro K d H P G
  obtain ⟨σ,hpos,hlevel,hpre,hmark⟩ := hc
  obtain ⟨e,he⟩ := hw
  refine ⟨σ,hpos,hlevel,hpre,e,?_⟩
  intro S v f
  obtain ⟨hmin,_,hfrac⟩ := he σ
  have hv := PrecisionReturns.firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)
  have hout : σ ∉ visitSet H 0 (1/10) := by
    rintro ⟨z,hz,C,hC,hfit⟩
    have hP : HasProjectiveCircuitApproximation K (1/10) P (unitaryEvolution H.val σ) :=
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    have ht : orbitCircuitDistance H P σ ≤ 1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp hP
    linarith only [hlevel,ht]
  have hafter : σ<v := lt_of_le_of_ne hv.1.1 (fun hh => hout (hh ▸ hv.1.2))
  have hentry : Entry (visitSet H 0 (1/10)) v := by
    refine ⟨hv.1.2,v-σ,sub_pos.mpr hafter,?_⟩
    intro t ht hfit
    exact ht.2.not_ge (hv.2 ⟨by linarith only [ht.1],hfit⟩)
  obtain ⟨x,⟨z,hz,hx⟩,huniq,_⟩ := hmark d e
  have hxmem : v∈S x := ⟨hafter.le,hentry,z,hz,hx.trans (by norm_num)⟩
  have hlow (y : Fin d → Bool) : v≤f y :=
    hv.2 ⟨(hmin y).1.1.1,(hmin y).1.1.2.1.1⟩
  have heq : f x=v := le_antisymm ((hmin x).1.2 hxmem) (hlow x)
  refine ⟨le_antisymm (Finset.le_inf' _ _ fun y _ => hlow y)
    ((Finset.inf'_le f (Finset.mem_univ x)).trans heq.le),⟨x,heq,?_⟩,hmin,hfrac⟩
  intro y hy
  obtain ⟨w,hw,hs⟩ := (hmin y).1.1.2.2
  change ‖unitaryEvolution H.val (f y/2)-_‖ ≤ 1/12 at hs
  rw [hy] at hs
  exact huniq y w hw (hs.trans (by norm_num))

#print axioms gaussian_original_first_entry_minimum
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
