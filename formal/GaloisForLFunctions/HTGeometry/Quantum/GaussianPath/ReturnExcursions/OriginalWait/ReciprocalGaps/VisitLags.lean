import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.OriginalReturn
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.VisitField

/-! # Rational independence of offsets from the selected first scalar return -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Set Filter MeasureTheory Real
open EmptyVisitFlux EmptyVisitFlux.PairClocks FirstAscent.ThermodynamicEdges
open SpectralJets.SelectedDates.AlgebraicTimes
open private phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc
open scoped Classical

/-- In full-turn time units the collision of two eigenlines is an integral inverse gap. -/
theorem collision_integer {I : Type*} (E : I → ℝ) (a j : I) {t : ℝ}
    (h : flow (fun i => -E i/(2*π)) t a=flow (fun i => -E i/(2*π)) t j) :
    ∃ m : ℤ, t/(2*π)*(E a-E j)=(m:ℝ) := by
  let w := fun i => -E i/(2*π)
  have hphase : ((t*(w a-w j):ℝ):UnitAddCircle)=0 := (phase w t a j).trans (sub_eq_zero.mpr h)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hphase
  rw [zsmul_eq_mul,mul_one] at hn
  refine ⟨-n,?_⟩
  rw [Int.cast_neg,hn]
  dsimp only [w]
  ring

private theorem independent_offsets {J : Type*} [Fintype J] (L : Submodule ℚ ℝ)
    {z : J → ℝ} (hi : LinearIndependent ℚ z) (hz : ∀ j, z j∈L) {v : ℝ} (hv : v∉L) :
    LinearIndependent ℚ (fun j => z j-v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he : ∑ j, c j • z j=(∑ j, c j) • v := by
    apply sub_eq_zero.mp
    simpa only [smul_sub,sum_sub_distrib,←sum_smul] using hc
  have hsum : (∑ j, c j) • v∈L := he ▸ L.sum_mem (fun j _ => L.smul_mem _ (hz j))
  have hzero : ∑ j, c j=0 := by
    by_contra h
    exact hv (by simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using L.smul_mem (∑ j, c j)⁻¹ hsum)
  apply Fintype.linearIndependent_iff.mp hi c
  simpa only [hzero,zero_smul] using he

/-- The actual entry is outside the rational subspace of all collision dates.
Thus shifting an independent family by this particular origin preserves its rank. -/
theorem gaussian_offset_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (SharpOccupation.Register (k+3)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      let w := fun i => -E i/(2*π)
      ∀ b > (0:ℝ), 1/10<orbitCircuitDistance H 0 b →
        let v := PrecisionReturns.firstVisit H b 0 (1/10)
        ∃ L : Submodule ℚ ℝ, v∉L ∧
          (∀ t : ℝ, ∀ i j, i≠j → flow w t i=flow w t j → t∈L) ∧
          ∀ S : Finset (Bits (k+3)), ∀ z : S → ℝ, LinearIndependent ℚ z →
            (∀ j, ∃ i l, i≠l ∧ flow w (z j) i=flow w (z j) l) →
              LinearIndependent ℚ (fun j => z j-v) := by
  filter_upwards [gaussian_normalized_entries,gaussian_path_all_prefixes_maximally_projective] with ω hv hi k
  intro u H E w b hb hout v
  let F := IntermediateField.adjoin ℚ (range fun i => (u (pathCoeffEquiv (k+1) i):ℂ))
  let A := algebraicClosure F ℂ
  let C := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  let T := ((2*π)⁻¹) • (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
  let L := ((A.restrictScalars ℚ).toSubalgebra.toSubmodule).comap (C.comp T)
  have htest (t : ℝ) : t∈L ↔ ((t/(2*π):ℝ):ℂ)∈A := by
    change ((((2*π)⁻¹*t:ℝ):ℂ)∈A) ↔ _
    rw [div_eq_mul_inv,mul_comm]
  have hv' : v∉L := fun h => hv k b hb hout (mem_algebraicClosure_iff.mp ((htest v).mp h))
  have hE := (frozen_matrix_entries k ω).2.2
  have hcol (t : ℝ) (i j) (hne : i≠j) (hc : flow w t i=flow w t j) : t∈L := by
    obtain ⟨m,hm⟩ := collision_integer E i j hc
    have hr := (eq_div_iff (sub_ne_zero.mpr ((hi k).injective.ne hne))).mpr hm
    apply (htest t).mpr
    rw [hr]
    push_cast
    exact A.div_mem (A.intCast_mem m) (A.sub_mem (hE i) (hE j))
  refine ⟨L,hv',hcol,fun S z hzi hz => independent_offsets L hzi (fun j => ?_) hv'⟩
  obtain ⟨i,l,hne,hc⟩ := hz j
  exact hcol _ _ _ hne hc

/-- At the original physical first return the offsets of the selected collision dates
have the same near-full rank as their calendar dates. -/
theorem gaussian_original_independent_offsets :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (SharpOccupation.Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let w := fun i => -H.2.isHermitian.eigenvalues i/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      let W := physicalWidth ω (k+1)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := PrecisionReturns.firstVisit H σ 0 (1/10)
        let R := (2*π*SharpOccupation.physicalArc (1/10))/(3*W/8)
        ∃ a : Bits K, ∃ S : Finset (Bits K), a∉S ∧
          ((Finset.univ \ S).card:ℝ) ≤ 42*(2:ℝ)^K*exp (-c*K) ∧
          ∃ z : S → ℝ, (∀ j, z j∈neighbours w v R ∧ flow w (z j) a=flow w (z j) j.val) ∧
            LinearIndependent ℚ z ∧ LinearIndependent ℚ (fun j => z j-v) := by
  obtain ⟨c,hc,h⟩ := gaussian_original_independent_collision_dates
  refine ⟨c,hc,?_⟩
  filter_upwards [h,gaussian_offset_rank] with ω hω hr
  filter_upwards [hω] with k hk
  intro K u H w P W
  obtain ⟨σ,hσ,hcross,hpre,a,S,ha,hS,hz⟩ := hk
  have he : (1/10:ℝ)∈Ioo (0:ℝ) (sqrt 2) := ⟨by norm_num,(Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  obtain ⟨z,hdate,hi,_,_⟩ := hz _ he
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! hh
    obtain ⟨x,hx,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hh
    have hp : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨x,hx,C,hC.trans (Nat.zero_le _),hfit⟩
    linarith only [hcross,hp]
  obtain ⟨_,_,_,hrank⟩ := hr k σ hσ hout
  exact ⟨σ,hσ,hcross,hpre,a,S,ha,hS,z,hdate,hi,hrank S z hi fun j =>
    ⟨a,j.val,fun heq => ha (heq.symm ▸ j.property),(hdate j).2⟩⟩

#print axioms gaussian_original_independent_offsets
#print axioms gaussian_offset_rank
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
