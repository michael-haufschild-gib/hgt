import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Convergence
import GaloisForLFunctions.HTGeometry.RamificationSpectralFusion

/-! # Complete-survival effects on the Hilbert space of two labeled samples -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open ModeCapacities ContinuousLinearMap
open GaloisForLFunctions.HTGeometry.LpDiagonal (lpDiag lpDiag_coe LpTwo)

abbrev Preparation := Set.Ici (0:ℝ)

def effect (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) :
    LpTwo (ℕ+ × ℕ+) →L[ℂ] LpTwo (ℕ+ × ℕ+) :=
  lpDiag (fun d => (entry β.val s t how d : ℂ)) 1 zero_le_one fun d => by
    rw [Complex.norm_real,Real.norm_of_nonneg (entry_pos _ _ _ _ _).le]
    exact entry_le_one β.property s t how d

private theorem diagonal (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) (d : ℕ+ × ℕ+) :
    inner ℂ (HilbertSchmidt.lpBasis (ℕ+ × ℕ+) d)
      (effect β s t how (HilbertSchmidt.lpBasis (ℕ+ × ℕ+) d)) = (entry β.val s t how d:ℂ) := by
  simp only [effect,HilbertSchmidt.lpBasis_apply,lp.inner_single_left,RCLike.inner_apply,map_one,
    lpDiag_coe,lp.single_apply,Pi.single_eq_same,mul_one]

private theorem summable_of_trace (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol)
    (cls : (effect β s t how).IsTraceClass) : Summable (entry β.val s t how) := by
  obtain ⟨A,B,hA,hB,eqn⟩ := cls
  let b := HilbertSchmidt.lpBasis (ℕ+ × ℕ+)
  have series := (Complex.hasSum_re (summable_inner_diag_comp hA hB b).hasSum).summable
  refine series.congr fun d => ?_
  change (inner ℂ (b d) ((A ∘L B) (b d))).re = _
  rw [←eqn]
  exact congrArg Complex.re (diagonal β s t how d)

/-- Both protocols have the same sharp trace-class domain at every positive duration. -/
theorem trace_domain (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) :
    (effect β s t how).IsTraceClass ↔ 1 < β.val+t.val*max (2*s.re) 0 := by
  refine ⟨fun h => (pair_domain β.val s t how).mp (summable_of_trace β s t how h),?_⟩
  intro good
  have diag := GaloisForLFunctions.HTGeometry.FormationExcess.diag_traceClass
    (fun d => (entry_pos β.val s t how d).le) (entry_le_one β.property s t how) ((pair_domain _ _ _ how).mpr good)
  exact diag.2.1.one_isTraceClass

theorem record (β : Preparation) (s : ℂ) (t : Duration) (how : Protocol) (h : (effect β s t how).IsTraceClass) :
    (effect β s t how).IsPositive ∧ opTrace (effect β s t how) = ((∑' d, entry β.val s t how d : ℝ):ℂ) := by
  have diag := GaloisForLFunctions.HTGeometry.FormationExcess.diag_traceClass
    (fun d => (entry_pos β.val s t how d).le) (entry_le_one β.property s t how) (summable_of_trace β s t how h)
  exact ⟨diag.1,diag.2.2⟩

#print axioms trace_domain
#print axioms record

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
