import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.Cells
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Bounds.ClockGrowth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation
import GaloisForLFunctions.HTGeometry.ArithmeticWindowHardCell

/-! # First affordable times in every closed winding cell -/

open Filter MeasureTheory Set Real
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
open SharpOccupation SpectralJets
noncomputable section

/-- Relative angular frequencies of the physical eigenphases, with one anchor. -/
def frequency {K d : ℕ} (H : selfAdjoint (Register K)) (e : (Fin K → Bool) ≃ Fin (d+1)) :=
  RHTower.zeroProjectiveFrequency (H.2.isHermitian.eigenvalues ∘ e.symm)

/-- Affordable dates in one closed winding cell at or after the prescribed origin. -/
def affordableAfter {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (a : ℝ) (s : ℕ) (x : Fin d → Bool) : Set ℝ :=
  {t | a≤t ∧ t ∈ cell (frequency H e) x ∧ t ∈ visitSet H s (1/10)}

private theorem closed_affordableAfter {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (a : ℝ) (s : ℕ) (x : Fin d → Bool) :
    IsClosed (affordableAfter H e a s x) := by
  change IsClosed (Ici a ∩ (cell (frequency H e) x ∩ visitSet H s (1/10)))
  rw [show visitSet H s (1/10) = {t | orbitCircuitDistance H s t ≤ 1/10} from
    Set.ext fun _ => hasProjectiveCircuitApproximation_iff_infDist _ _ _]
  exact isClosed_Ici.inter ((closed_cell _ _).inter
    (isClosed_le (orbitCircuitDistance_lipschitz H s).continuous continuous_const))

/-- Near either real sign the real part has the prescribed sign. Squaring the
phase costs at most twice the chord error and removes the sign. -/
private theorem sign_box (θ : ℝ) (b : Bool)
    (h : turnDist (θ-(if b then π else 0)) < 1/80) :
    0 ≤ (if b then -1 else 1 : ℝ)*cos θ ∧
      ‖Complex.exp (((2*θ:ℝ):ℂ)*Complex.I)-1‖ ≤ 1/10 := by
  let p := Complex.exp ((θ:ℂ)*Complex.I)
  let z : ℂ := if b then -1 else 1
  have hn : ‖p‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz : ‖z‖=1 := by cases b <;> simp [z]
  have hs : z^2=1 := by cases b <;> simp [z]
  have hnear : ‖p-z‖ ≤ 1/80 := by
    have hh := (norm_exp_ofReal_mul_I_sub_le_turnDist θ (if b then π else 0)).trans h.le
    cases b <;> simpa [p,z,Complex.exp_pi_mul_I] using hh
  have hre := (Complex.abs_re_le_norm (p-z)).trans hnear
  constructor
  · have hparts := abs_le.mp hre
    dsimp only [p,z] at hparts
    cases b <;> norm_num [Complex.sub_re,Complex.exp_ofReal_mul_I_re] at hparts ⊢ <;> linarith only [hparts.1,hparts.2]
  · have hadd : ‖p+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hn,hz]; norm_num)
    have he : Complex.exp (((2*θ:ℝ):ℂ)*Complex.I) = p^2 := by
      rw [pow_two,←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he,show p^2-1=(p-z)*(p+z) by rw [←hs]; ring,norm_mul]
    exact (mul_le_mul hnear hadd (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Doubling a relative-phase visit near prescribed signs gives both its
winding label and a scalar fit at the same physical date. -/
private theorem doubled_box {K d : ℕ} (H : selfAdjoint (Register K)) (e : (Fin K → Bool) ≃ Fin (d+1))
    (x : Fin d → Bool) (u : ℝ) (h : ∀ j, turnDist (u*frequency H e j-(if x j then π else 0)) < 1/80) :
    2*u ∈ cell (frequency H e) x ∧ 2*u ∈ visitSet H 0 (1/10) := by
  have hbox (j) := sign_box (u*frequency H e j) (x j) (h j)
  refine ⟨fun j => ?_,?_⟩
  · change 0 ≤ _*cos (2*u*frequency H e j/2)
    rw [show 2*u*frequency H e j/2 = u*frequency H e j by ring]
    exact (hbox j).1
  · let E := H.2.isHermitian.eigenvalues
    let z := anchorPhase E (e.symm 0) (2*u)
    have hz : ‖z‖=1 := by simp [z,anchorPhase,Complex.norm_exp]
    refine ⟨z,hz,TwoQubitCircuit.one K,by rfl,?_⟩
    rw [TwoQubitCircuit.one_eval]
    change ‖unitaryEvolution H.val (2*u)-anchorPhase H.2.isHermitian.eigenvalues (e.symm 0) (2*u) • (1:Register K)‖ ≤ 1/10
    rw [l2_opNorm_unitaryEvolution_sub_anchorPhase H.2.isHermitian (e.symm 0) (2*u)]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10)).mpr
    intro i
    change ‖Complex.exp (-(Complex.I*(↑(2*u)*(↑(E i)-↑(E (e.symm 0))))))-1‖ ≤ 1/10
    obtain ⟨l,rfl⟩ := e.symm.surjective i
    refine Fin.cases (by norm_num) (fun j => ?_) l
    have harg : -(Complex.I*(↑(2*u:ℝ)*((E (e.symm j.succ):ℂ)-(E (e.symm 0):ℂ)))) =
        ((2*(u*frequency H e j):ℝ):ℂ)*Complex.I := by
      dsimp only [frequency,RHTower.zeroProjectiveFrequency,Function.comp_apply,E]
      push_cast
      ring
    rw [harg]
    exact (hbox j).2

/-- For every origin and every budget each winding label has an attained
first affordable date within twice the phase-filling horizon. The actual
unlabelled first date is precisely the minimum over these marked clocks. -/
theorem gaussian_first_winding_visits :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^((2^K:ℕ)^q)
      ∃ e : (Fin K → Bool) ≃ Fin (d+1), RationallyIndependentFrequency (frequency H e) ∧
        ∀ (a : ℝ) (s : ℕ), let A := affordableAfter H e a s
          (∀ x, IsLeast (A x) (sInf (A x)) ∧ sInf (A x) ≤ a+2*G) ∧
          PrecisionReturns.firstVisit H a s (1/10) =
            Finset.univ.inf' Finset.univ_nonempty (fun x => sInf (A x)) := by
  obtain ⟨q,hG⟩ := derivativePhaseHorizon_double_upper
  refine ⟨q,?_⟩
  filter_upwards [gaussian_path_derivative_phase_filling,gaussian_path_all_prefixes_maximally_projective]
    with ω hf hspec
  filter_upwards [hf] with k hf
  intro K d H G
  obtain ⟨e,he⟩ := hf
  refine ⟨e,RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent _ ((hspec k).comp_equiv e.symm),?_⟩
  intro a s A
  have hmin (x : Fin d → Bool) : IsLeast (A x) (sInf (A x)) ∧ sInf (A x) ≤ a+2*G := by
    obtain ⟨u,hu,hx⟩ := he (a/2) (fun j => if x j then π else 0)
    obtain ⟨hcell,z,hz,C,hC,hfit⟩ := doubled_box H e x u hx
    have hmem : 2*u ∈ A x := ⟨by linarith only [hu.1],hcell,z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    have hb : BddBelow (A x) := ⟨a,fun _ ht => ht.1⟩
    refine ⟨⟨(closed_affordableAfter H e a s x).csInf_mem ⟨_,hmem⟩ hb,fun _ ht => csInf_le hb ht⟩,
      (csInf_le hb hmem).trans ?_⟩
    have hg : derivativePhaseHorizon k ≤ G := hG k
    linarith only [hu.2,hg]
  have hv := PrecisionReturns.firstVisit_isLeast H a s (by norm_num : (0:ℝ)<1/10)
  let v := PrecisionReturns.firstVisit H a s (1/10)
  obtain ⟨x,hx⟩ := exists_cell (frequency H e) v
  refine ⟨hmin,le_antisymm (Finset.le_inf' _ _ fun y _ =>
    hv.2 ⟨(hmin y).1.1.1,(hmin y).1.1.2.2⟩) ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ x)).trans ((hmin x).1.2 ⟨hv.1.1,hx,hv.1.2⟩)

#print axioms gaussian_first_winding_visits
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
