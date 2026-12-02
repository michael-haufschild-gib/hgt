import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Schedule
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights
import GaloisForLFunctions.HTGeometry.LpDiagonalMultiplier

/-! # The complete-survival trace of a normalized sequential instrument -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities CoassociativeSplitting PacketReadout NormalizedTrace ContinuousLinearMap

private def halfWeight (β : Set.Ici (0:ℝ)) (n : ℕ+) : ℂ := (boltzmann (β.val/2) n : ℝ)

private theorem half_bound (β : Set.Ici (0:ℝ)) (n : ℕ+) : ‖halfWeight β n‖≤1 := by
  rw [halfWeight,Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ n).le]
  have h := boltzmann_antitone n (show 0≤β.val/2 from div_nonneg β.property (by norm_num))
  simpa only [boltzmann,neg_zero,zero_mul,Real.exp_zero] using h

def population (A : Response) (t : Duration) (n : ℕ+) := stay A (emit t.val) (survive t.val) n

def thermalTerm (A : Response) (β : Set.Ici (0:ℝ)) (t : Duration) (n : ℕ+) :=
  boltzmann β.val n * population A t n

/-- Prepare the input at inverse temperature β, route it, and select the emitted vacuum. -/
def prepared (A : Response) (β : Set.Ici (0:ℝ)) (t : Duration) : Gas →L[ℂ] Gas :=
  (vacuumSlice ∘L (atTime A t).toContinuousLinearMap) ∘L lpDiagonalCLM (halfWeight β) zero_le_one (half_bound β)

def survivalOperator (A : Response) (β : Set.Ici (0:ℝ)) (t : Duration) : Gas →L[ℂ] Gas :=
  (prepared A β t).adjoint ∘L prepared A β t

theorem time_apply (A : Response) (t : Duration) (f : Gas) (d : ℕ+ × ℕ+) :
    atTime A t f d=wave (device A (emit t.val) (survive t.val)) f d :=
  Classical.choose_spec (device_isometry A (emit_pos t.property) (survive_pos t.val)) f d

private theorem vacuum_apply (A : Response) (t : Duration) (f : Gas) (n : ℕ+) :
    (vacuumSlice ∘L (atTime A t).toContinuousLinearMap) f n=device A (emit t.val) (survive t.val) 1 n*f n := by
  change atTime A t f (1,n)=_
  rw [time_apply,wave,one_mul]

private theorem basis_norm (A : Response) (t : Duration) (β : Set.Ici (0:ℝ)) (n : ℕ+) :
    ‖prepared A β t (HilbertSchmidt.lpBasis ℕ+ n)‖^2=thermalTerm A β t n := by
  let coeff := device A (emit t.val) (survive t.val) 1 n
  have basis : prepared A β t (HilbertSchmidt.lpBasis ℕ+ n)=lp.single 2 n (coeff*halfWeight β n) := by
    rw [prepared,comp_apply,HilbertSchmidt.lpBasis_apply,lpDiagonalCLM_single]
    apply lp.ext
    funext j
    rw [vacuum_apply]
    simp only [lp.single_apply,Pi.single_apply]
    split_ifs with h
    · subst j
      rfl
    · rw [mul_zero]
  have weightNorm : ‖halfWeight β n‖=boltzmann (β.val/2) n := by
    rw [halfWeight,Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ n).le]
  have restore : (boltzmann (β.val/2) n)^2=boltzmann β.val n := by rw [sq,←boltzmann_add,add_halves]
  change _=boltzmann β.val n*‖coeff‖^2
  rw [basis,lp.norm_single (by norm_num),norm_mul,mul_pow,weightNorm,restore,mul_comm]

private theorem diagonal (A : Response) (t : Duration) (β : Set.Ici (0:ℝ)) (n : ℕ+) :
    inner ℂ (HilbertSchmidt.lpBasis ℕ+ n) (survivalOperator A β t (HilbertSchmidt.lpBasis ℕ+ n)) =
      (thermalTerm A β t n:ℂ) := by
  rw [survivalOperator,comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ←Complex.ofReal_pow,basis_norm]

theorem trace_domain (A : Response) (t : Duration) (β : Set.Ici (0:ℝ)) :
    (survivalOperator A β t).IsTraceClass ↔ Summable (thermalTerm A β t) := by
  let b := HilbertSchmidt.lpBasis ℕ+
  constructor
  · rintro ⟨L,R,hL,hR,eqn⟩
    have sum := (Complex.hasSum_re (summable_inner_diag_comp hL hR b).hasSum).summable
    refine sum.congr fun n => ?_
    change (inner ℂ (b n) ((L ∘L R) (b n))).re=_
    rw [←eqn]
    exact congrArg Complex.re (diagonal A t β n)
  · intro sum
    have hs : (prepared A β t).IsHilbertSchmidt :=
      (isHilbertSchmidt_iff_summable b).mpr (sum.congr fun n => (basis_norm A t β n).symm)
    exact hs.adjoint.comp_isTraceClass hs

theorem trace_sum (A : Response) (t : Duration) (β : Set.Ici (0:ℝ)) (cls : (survivalOperator A β t).IsTraceClass) :
    opTrace (survivalOperator A β t)=((∑' n, thermalTerm A β t n : ℝ):ℂ) := by
  let b := HilbertSchmidt.lpBasis ℕ+
  obtain ⟨L,R,hL,hR,eqn⟩ := cls
  rw [eqn,opTrace_comp_eq_tsum_basis hL hR b,Complex.ofReal_tsum]
  exact tsum_congr fun n => eqn ▸ diagonal A t β n

/-- Ordinary survival at a single time already determines the whole thermal trace there. -/
theorem trace_of_population (A : Response) (t : Duration) (ordinary : ∀ n, population A t n=boltzmann t.val n)
    (β : Set.Ici (0:ℝ)) :
    ((survivalOperator A β t).IsTraceClass ↔ 1<β.val+t.val) ∧
    (1<β.val+t.val → opTrace (survivalOperator A β t)=riemannZeta ((β.val+t.val:ℝ):ℂ)) := by
  have terms : thermalTerm A β t=boltzmann (β.val+t.val) := by
    funext n
    rw [thermalTerm,ordinary,boltzmann_add]
  have cls := trace_domain A t β
  rw [terms,summable_boltzmann_iff] at cls
  exact ⟨cls,fun temp => (trace_sum A t β (cls.mpr temp)).trans (by rw [terms,tsum_boltzmann temp])⟩

#print axioms trace_domain
#print axioms trace_sum
#print axioms trace_of_population

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
