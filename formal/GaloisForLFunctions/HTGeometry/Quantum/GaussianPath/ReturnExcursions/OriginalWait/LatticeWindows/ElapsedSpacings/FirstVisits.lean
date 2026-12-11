import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.BandwidthChart
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Independent
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncrementClocks.FirstCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking
import GaloisForLFunctions.HTGeometry.TwentiethContinuousCircuitEntropyLaw

/-! # Finite circuit offsets for the elapsed wait from the original crossing -/

open Set Filter MeasureTheory Real Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
open SharpOccupation IncrementClocks CollisionSpacings ReturnExcursions.AngularWindings.PhysicalTubes
open private positive_width from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortTimeProducts.GaussianPacking
noncomputable section

/-- Reduce the phase shift at the origin modulo one before measuring winding.
This keeps the winding index within 1+r of the elapsed bandwidth turns. -/
def originTurns {I : Type*} (w c : I→ℝ) (σ : ℝ) (i : I) : ℝ := Int.fract (c i-σ*w i)

private theorem translate_lift {I : Type*} (w c : I→ℝ) (k : I→ℤ) {σ v p r : ℝ}
    (hk : ∀ i, |v*w i-(c i+k i)-p|≤r/2) : ∃ q : I→ℤ,
      ∀ i, |(v-σ)*w i-(originTurns w c σ i+q i)-p|≤r/2 := by
  refine ⟨fun i => k i+⌊c i-σ*w i⌋,fun i => ?_⟩
  rw [originTurns,Int.fract,Int.cast_add]
  convert hk i using 2
  ring

/-- The bandwidth pair and crossing are common to all gate budgets. For the
actual first return at each budget a circuit-net representative and one of
4m+1 pivot shifts give a full-dimensional affine winding box in elapsed time. -/
theorem gaussian_elapsed_winding_charts :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      let V := H.2.isHermitian.eigenvectorUnitary
      let P := nearHilbertContinuousCircuitBudget K
      let m := 2^K-2
      let r := physicalArc (3/20)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∃ a b, w b<w a ∧ w a-w b=circuitHamiltonianSpectralWidth H/(2*π) ∧ ∀ s : ℕ,
          let Δ := firstVisit H σ s (1/10)-σ
          ∃ W∈atMostTwentiethCircuitNet K s, let c := originTurns w (circuitTurns (V⁻¹*W*V)) σ
            ∃ e : Fin (m+1) ≃ {i : Fin K→Bool // i≠a}, LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b e)) ∧
              ∃ n l rho, WindingChart w c a b Δ r e n l rho := by
  classical
  have he : (3/20:ℝ)∈Ioo (0:ℝ) (sqrt 2) := ⟨by norm_num,by rw [Real.lt_sqrt (by norm_num)]; norm_num⟩
  obtain ⟨_,hcross⟩ := gaussian_path_first_crossing_near_dimension_wait
  filter_upwards [hcross,gaussian_path_all_prefixes_maximally_projective] with ω hc hmax
  filter_upwards [hc] with k hk
  intro K H w V P m r
  obtain ⟨σ,hσ,_,hlevel,hpre,_,_⟩ := hk
  have hpos : 0<σ := zero_lt_one.trans ((one_le_pow₀ (by norm_num) : 1≤crossingWidth K).trans_lt hσ)
  let E := H.2.isHermitian.eigenvalues
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty E
  have hW : circuitHamiltonianSpectralWidth H/(2*π)=w a-w b := by
    change (Finset.univ.sup' Finset.univ_nonempty E-Finset.univ.inf' Finset.univ_nonempty E)/(2*π)= -E a/(2*π)- -E b/(2*π)
    rw [ha,hb,←sub_div,neg_sub_neg]
  have hg : w b<w a := sub_pos.mp (hW ▸ div_pos (positive_width H (hmax k)) two_pi_pos)
  have bounds (i) : E a≤E i ∧ E i≤E b := ⟨ha ▸ Finset.inf'_le E (Finset.mem_univ i),hb ▸ Finset.le_sup' E (Finset.mem_univ i)⟩
  have hband (i j) : |w i-w j| ≤ w a-w b := by
    change |-E i/(2*π)- -E j/(2*π)| ≤ -E a/(2*π)- -E b/(2*π)
    rw [←sub_div,←sub_div,abs_div,abs_of_pos two_pi_pos,neg_sub_neg,neg_sub_neg]
    apply div_le_div_of_nonneg_right _ two_pi_pos.le
    exact abs_le.mpr ⟨by linarith only [(bounds i).2,(bounds j).1],by linarith only [(bounds i).1,(bounds j).2]⟩
  have hmaxw : MaximallyProjectiveEnergy w := by
    simpa only [w,div_eq_inv_mul] using (maximallyProjectiveEnergy_neg (hmax k)).const_mul (inv_ne_zero two_pi_pos.ne')
  have hD : 2 < 2^K := by dsimp only [K]; rw [pow_add]; have := Nat.two_pow_pos k; omega
  have hcard : Fintype.card (Fin (m+1))=Fintype.card {i : Fin K→Bool // i≠a} := by
    simp only [m,Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_bool]; omega
  refine ⟨σ,hpos,hlevel,hpre,a,b,hg,hW.symm,fun s => ?_⟩
  let v := firstVisit H σ s (1/10)
  obtain ⟨z,hz,C,hC,hfit⟩ := (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1.2
  obtain ⟨W,hW,hnear⟩ := atMostTwentiethCircuitNet_cover C hC
  have hf : v∈laboratoryDates H W (3/20) := by
    refine ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub _ (z • C.eval.val) _).trans ?_⟩
    rw [←smul_sub,norm_smul,hz,one_mul]
    rw [dist_eq_norm] at hnear
    change ‖unitaryEvolution H.val v-z • C.eval.val‖ ≤ 1/10 at hfit
    linarith only [hnear,hfit]
  rw [laboratoryDates_eq] at hf
  obtain ⟨q,p,hq,_⟩ := (date_iff_lift (V⁻¹*W*V) w he).mp hf
  let c := originTurns w (circuitTurns (V⁻¹*W*V)) σ
  obtain ⟨q₀,hq₀⟩ := translate_lift (σ:=σ) w _ q hq
  obtain ⟨e,n,l,rho,hchart⟩ := chart_of_lift w c hg hband (fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (Fintype.equivOfCardEq hcard) (by dsimp only [m]; omega) (physicalArc_spec he.1 he.2).1.1
    (by have := (ShortTimeProducts.physical_arc_bounds he.1 he.2).2; linarith only [this]) q₀ hq₀
  exact ⟨W,hW,e,independent_directions w hmaxw hg e,n,l,rho,hchart⟩

#print axioms gaussian_elapsed_winding_charts
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
