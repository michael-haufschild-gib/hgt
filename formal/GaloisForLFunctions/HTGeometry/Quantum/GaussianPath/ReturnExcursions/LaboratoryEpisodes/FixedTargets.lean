import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.VisitWindows.UnwrappedLags
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Curvature.SquaredError
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions.Replay
import GaloisForLFunctions.HTGeometry.DiagonalCommutatorWidth

/-! # Squared error between physical visits to the same laboratory unitary -/

open Matrix Finset MeasureTheory Filter Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LaboratoryEpisodes
open AngularWindings.PhysicalTubes FirstAscent.ThermodynamicEdges SharpOccupation
open Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

private abbrev Mat (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

private theorem common_target_lag {N : ℕ} (H : selfAdjoint (Mat N)) (W : unitary (Mat N))
    {a b e f : ℝ} (ha : a∈laboratoryDates H W e) (hb : b∈laboratoryDates H W f) :
    HasProjectiveCircuitApproximation N (e+f) 0 (unitaryEvolution H.val (b-a)) := by
  obtain ⟨p,hp,h₀⟩ := ha
  obtain ⟨q,hq,h₁⟩ := hb
  let z := q/p
  have hz : ‖z‖=1 := by simp only [z,norm_div,hp,hq,div_one]
  have heq : z*p=q := div_mul_cancel₀ q (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))
  let U := unitaryEvolution H.val a
  let V := unitaryEvolution H.val b
  have hnear : ‖V-z • U‖≤e+f := by
    apply (norm_sub_le_norm_sub_add_norm_sub V (q • W.val) (z • U)).trans
    have h : ‖q • W.val-z • U‖≤e := by
      rw [←heq,←smul_smul,←smul_sub,norm_smul,hz,one_mul,norm_sub_rev]
      exact h₀
    linarith only [h,(h₁ : ‖V-q • W.val‖≤f)]
  refine ⟨z,hz,TwoQubitCircuit.one N,le_rfl,?_⟩
  simp only [TwoQubitCircuit.one_eval,OneMemClass.coe_one]
  rw [←CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary H.2 a),sub_mul,
    unitaryEvolution_sub_mul,Matrix.smul_mul,one_mul]
  exact hnear

private theorem arcsin_small {y : ℝ} (h₀ : 0≤y) (hy : y<1/2) : arcsin y<π/6 :=
  (arcsin_lt_iff_lt_sin ⟨by linarith only [h₀],by linarith only [hy]⟩
    (show π/6∈Icc (-(π/2)) (π/2) from ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩)).mpr
    (by rwa [sin_pi_div_six])

/-- A sub-third-turn change in all anchored gaps fixes the winding
word up to a single integer, which the common phase absorbs. -/
private theorem align_words {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Y : unitary (Matrix I I ℂ)) (A d : I→ℝ) (m m' : I→ℤ) (j : I) {a b e f : ℝ}
    (hm : a∈wordDates Y A d m (1/3) e) (hm' : b∈wordDates Y A d m' (1/3) f)
    (hangle : ∀ i, |(b-a)*(A i-A j)|<1/3) : b∈wordDates Y A d m (1/3) f := by
  obtain ⟨Q,hq,hqfit⟩ := hm'
  obtain ⟨P,hp,_⟩ := (show a∈wordDates Y A d m (1/3) e from hm)
  let l := m' j-m j
  have hk (i) : (m' i:ℝ)-(m i:ℝ)=(l:ℝ) := by
    let k := (m' i-m i)-l
    have hl : (-1:ℝ)<(k:ℝ) ∧ (k:ℝ)<1 := by
      dsimp only [k,l]; push_cast
      constructor <;> linarith only [(abs_le.mp (hp i)).1,(abs_le.mp (hp i)).2,
        (abs_le.mp (hp j)).1,(abs_le.mp (hp j)).2,(abs_le.mp (hq i)).1,(abs_le.mp (hq i)).2,
        (abs_le.mp (hq j)).1,(abs_le.mp (hq j)).2,(abs_lt.mp (hangle i)).1,(abs_lt.mp (hangle i)).2]
    have hi : (-1:ℤ)<k ∧ k<1 := by exact_mod_cast hl
    exact_mod_cast (sub_eq_zero.mp (show k=0 by omega) : m' i-m i=l)
  refine ⟨Q+(l:ℝ),fun i => ?_,?_⟩
  · rw [show b*A i-(d i+(m i:ℝ))-(Q+(l:ℝ))=b*A i-(d i+(m' i:ℝ))-Q by linarith only [hk i]]
    exact hq i
  · have hh : (fun i => 2*π*(b*A i-(m i:ℝ)-(Q+(l:ℝ))))=(fun i => 2*π*(b*A i-(m' i:ℝ)-Q)) := by
        funext i
        rw [←hk i]
        ring
    rwa [hh]

/-- For every laboratory target and all pairs of visits within δ K^(65/64)
whose errors total at most one quarter, the squared physical error stays
below the secant joining the two squared endpoint errors. -/
theorem gaussian_same_target_secant :
    ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ (W : unitary (Mat (n+2))) (a b e f : ℝ), a≤b → b-a≤δ*K^(65/64:ℝ) →
        0<e → 0<f → e+f≤1/4 → a∈laboratoryDates H W e → b∈laboratoryDates H W f →
        ∀ r∈Icc (0:ℝ) 1, ∃ z : ℂ, ‖z‖=1 ∧
          ‖unitaryEvolution H.val (a+r*(b-a))-z • W.val‖^2≤(1-r)*e^2+r*f^2 := by
  obtain ⟨δ,hδ,hh⟩ := gaussian_unwrapped_scalar_lags
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with ω hw
  filter_upwards [hw] with n hn
  intro K H W a b e f hab htime he hf hef ha hb
  obtain ⟨z,hz,C,hC,herr⟩ := common_target_lag H W ha hb
  have hs := hn (b-a) ⟨sub_nonneg.mpr hab,htime⟩ ⟨z,hz,C,hC,herr.trans hef⟩
  let V := H.2.isHermitian.eigenvectorUnitary
  let Y := V⁻¹*W*V
  let A (i) := -H.2.isHermitian.eigenvalues i/(2*π)
  let d := circuitTurns Y
  have words (τ g : ℝ) (hg : 0<g) (hsmall : g≤1/4) (hτ : τ∈laboratoryDates H W g) :
      ∃ m, τ∈wordDates Y A d m (1/3) g := by
    have hroot : g<sqrt 2 := hsmall.trans_lt ((by norm_num : (1/4:ℝ)<1).trans_le (one_le_sqrt.mpr (by norm_num)))
    rw [laboratoryDates_eq] at hτ
    obtain ⟨m,P,hP,hfit⟩ := (date_iff_lift Y A ⟨hg,hroot⟩).mp hτ
    have hx : physicalArc g<1/3 := by
      unfold physicalArc
      rw [div_lt_iff₀ pi_pos]
      linarith only [arcsin_small (half_pos hg).le (by linarith only [hsmall])]
    exact ⟨m,P,fun i => (hP i).trans (by linarith only [hx]),hfit⟩
  have he₁ : e≤1/4 := by linarith only [hef,hf]
  have hf₁ : f≤1/4 := by linarith only [hef,he]
  obtain ⟨m,hm⟩ := words a e he he₁ ha
  obtain ⟨m',hm'⟩ := words b f hf hf₁ hb
  let j : Fin (n+2)→Bool := fun _ => false
  have hangle (i) : |(b-a)*(A i-A j)|<1/3 := by
    rw [show (b-a)*(A i-A j)= -((b-a)*(H.2.isHermitian.eigenvalues i-H.2.isHermitian.eigenvalues j))/(2*π) by dsimp only [A]; ring,
      abs_div,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab),abs_of_pos two_pi_pos,div_lt_iff₀ two_pi_pos]
    have hm := mul_le_mul_of_nonneg_left (abs_sub_le_width univ_nonempty H.2.isHermitian.eigenvalues i j) (sub_nonneg.mpr hab)
    change (b-a)*|H.2.isHermitian.eigenvalues i-H.2.isHermitian.eigenvalues j|≤(b-a)*circuitHamiltonianSpectralWidth H at hm
    linarith only [hm,hs,arcsin_small (by norm_num : (0:ℝ)≤1/8) (by norm_num)]
  have hsame := align_words Y A d m m' j hm hm' hangle
  apply laboratory_winding_secant H W m (by norm_num : (1/3:ℝ)≤1/2) _ _ hm hsame
  · nlinarith only [sq_nonneg (e-1/4),mul_le_mul_of_nonneg_left he₁ he.le,he₁]
  · nlinarith only [mul_le_mul_of_nonneg_left hf₁ hf.le,hf₁]

#print axioms gaussian_same_target_secant
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LaboratoryEpisodes
