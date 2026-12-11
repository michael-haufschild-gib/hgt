import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.OrderedBox
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Independent
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.AllTolerances
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncrementClocks.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking

/-! # Full winding dimension at the original fixed-error scalar return -/

open Set Filter MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
open EmptyVisitFlux SharpOccupation IncrementClocks ReturnExcursions.OriginalWait.PrecisionResponse
open private positive_width from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking
noncomputable section

/-- The colliding gap supplies an exact integer winding. Every transverse
error is nonnegative, and the total fits an arc of r turns. -/
def HasWindingBox {I : Type*} (w : I→ℝ) (m : ℕ) (r z : ℝ) : Prop :=
  ∃ a b : I, w b < w a ∧ ∃ n : ℤ, 0<n ∧ (n:ℝ)=z*(w a-w b) ∧
    ∃ e : Fin (m+1) ≃ {i : I // i≠a}, LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b e)) ∧
      ∃ q : Fin m → ℤ, let d := fun j => (n:ℝ)*direction w b e j-q j
        (∀ j, 0≤d j) ∧ (∑ j, d j ≤ r) ∧ ∃ rho : Fin m → ℝ,
          (∀ i, |d i|<rho i) ∧ (∑ i, rho i ≤ 2*r) ∧ AdmissibleBoxScales m ((4:ℝ)^m) rho

private theorem winding_box_at_collision {I : Type*} [Fintype I] {m : ℕ} (w : I→ℝ)
    (hw : MaximallyProjectiveEnergy w) (hcard : Fintype.card I=m+2) (hm : 0 < m) {z r : ℝ}
    (hz : 0<z) (hr : 0<r) (hsmall : 16*r≤1) (hf : flow w z∈enclosingUnitArc r)
    (hcol : ¬Function.Injective (flow w z)) : HasWindingBox w m r z := by
  classical
  simp only [Function.Injective,not_forall] at hcol
  obtain ⟨i,j,hij,hne⟩ := hcol
  have make (a b : I) (hg : w b<w a) (hc : flow w z a=flow w z b) : HasWindingBox w m r z := by
    have hcard' : Fintype.card (Fin (m+1))=Fintype.card {i : I // i≠a} := by
      simp only [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_subtype_eq,hcard]; omega
    obtain ⟨n,hn,hz',e,q,hpos,hsum⟩ := sorted_winding w (Fintype.equivOfCardEq hcard') hz hr.le hg hc hf
    exact ⟨a,b,hg,n,hn,hz',e,independent_directions w hw hg e,q,hpos,hsum,
      padded_winding hm hr hsmall _ hpos hsum⟩
  rcases lt_or_gt_of_ne (hw.injective.ne hne) with h|h
  · exact make j i h hij.symm
  · exact make i j h hij

/-- The earliest affordable collision following the original crossing lies within
two arc widths of the first scalar return in bandwidth turns. Its sorted returns
satisfy the full-rank lattice scale restrictions out to winding horizon 4^(D−2). -/
theorem gaussian_original_full_winding_box :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      let r := physicalArc (1/10)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ z, IsLeast {t | σ≤t ∧ orbitCircuitDistance H 0 t≤1/10 ∧ ¬Function.Injective (flow w t)} z ∧
          v≤z ∧ (z-v)*(circuitHamiltonianSpectralWidth H/(2*π))≤2*r ∧ HasWindingBox w (2^K-2) r z := by
  classical
  have he : (1/10:ℝ)<sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨_,hcross⟩ := gaussian_path_first_crossing_near_dimension_wait
  filter_upwards [hcross,gaussian_all_first_collision_clocks,gaussian_path_all_prefixes_maximally_projective]
    with ω hc hclock hmax
  filter_upwards [hc] with k hk
  intro K H w P r
  obtain ⟨σ,hσ,_,hlevel,hpre,_,_⟩ := hk
  have hpos : 0<σ := zero_lt_one.trans ((one_le_pow₀ (by norm_num) : 1≤crossingWidth K).trans_lt hσ)
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! hlo
    obtain ⟨c,hc,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hlo
    have hfitP : HasProjectiveCircuitApproximation K (1/10) P (unitaryEvolution H.val σ) :=
      ⟨c,hc,C,hC.trans (Nat.zero_le _),hfit⟩
    have hh : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hfitP
    linarith only [hh,hlevel]
  refine ⟨σ,hpos,hlevel,hpre,?_⟩
  intro v
  let E := H.2.isHermitian.eigenvalues
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty E
  have hband : circuitHamiltonianSpectralWidth H/(2*π)=w i-w j := by
    change (Finset.univ.sup' Finset.univ_nonempty E-Finset.univ.inf' Finset.univ_nonempty E)/(2*π)= -E i/(2*π)- -E j/(2*π)
    rw [hi,hj,←sub_div,neg_sub_neg]
  have hg : w j<w i := sub_pos.mp (hband ▸ div_pos (positive_width H (hmax k)) two_pi_pos)
  obtain ⟨z,hz,hvz,hdelay⟩ := hclock k (1/10) ⟨by norm_num,he⟩ σ hpos hout i j hg
  refine ⟨z,hz,hvz,hband.symm ▸ hdelay,?_⟩
  have hmaxw : MaximallyProjectiveEnergy w := by
    simpa only [w,div_eq_inv_mul] using (maximallyProjectiveEnergy_neg (hmax k)).const_mul (inv_ne_zero two_pi_pos.ne')
  have hD : 2 < 2^K := by dsimp only [K]; rw [pow_add]; have := Nat.two_pow_pos k; omega
  have hf := (physical_visit H (by norm_num : (0:ℝ)<1/10) he z).mpr
    ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hz.1.2.1)
  apply winding_box_at_collision w hmaxw _ (by omega) (hpos.trans_le hz.1.1)
    (physicalArc_spec (by norm_num : (0:ℝ)<1/10) he).1.1 _ hf hz.1.2.2
  · simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; omega
  · have h := (ShortTimeProducts.physical_arc_bounds (by norm_num : (0:ℝ)<1/10) he).2
    change 16*physicalArc (1/10)≤1
    linarith only [h]

#print axioms gaussian_original_full_winding_box
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
