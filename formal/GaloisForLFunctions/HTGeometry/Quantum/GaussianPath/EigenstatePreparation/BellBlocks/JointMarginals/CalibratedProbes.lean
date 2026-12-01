import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.PairSignals

/-! # Transport of a local commutator inverse to the physical Hamiltonian -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
def bracket (A B : Mat I) := A*B-B*A

/-- At scale s a spin has an approximate inverse to the Hamiltonian
commutator and a controlled rate of change. -/
def probeAt (H A : Mat I) (s δ : ℝ) : Prop :=
  (∃ L, ‖L‖ ≤ 1/(2*s) ∧ ‖A-bracket H L‖ ≤ δ) ∧ ‖bracket H A‖ ≤ s*(6+2*δ)

omit [DecidableEq I] in
private theorem scale_left (z : ℂ) (A B : Mat I) :
    bracket (z • A) B=z • bracket A B := by
  simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

omit [DecidableEq I] in
private theorem scale_right (z : ℂ) (A B : Mat I) :
    bracket A (z • B)=z • bracket A B := by
  simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

private theorem spectator (R J B : Mat I) (h : Commute R B) : bracket (R+J) B=bracket J B := by
  simp only [bracket,add_mul,mul_add,h.eq,add_sub_add_left_eq_sub]

/-- A normalized dimer with gap two retains its commutator certificate
after rescaling and perturbing by relative operator error δ. -/
theorem calibrate_probe (H R J A L : Mat I) {s δ : ℝ} (hs : 0<s)
    (q : ℕ) (hq : 0<q) (hnL : 2*‖L‖≤q) (hnA : ‖A‖≤1) (hnJ : ‖J‖≤3)
    (hRA : Commute R A) (hRL : Commute R L) (hL : bracket J L=q • A)
    (he : ‖R+J-H‖≤δ) : probeAt ((s:ℂ) • H) A s δ := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hδ : 0≤δ := (norm_nonneg _).trans he
  let c : ℂ := ((q:ℂ)*(s:ℂ))⁻¹
  let U := c • L
  have hnorm : ‖U‖=‖L‖/((q:ℝ)*s) := by
    simp only [U,c,norm_smul,norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs,div_eq_inv_mul]
  have hU : ‖U‖≤1/(2*s) := by
    rw [hnorm,div_le_div_iff₀ (mul_pos hq' hs) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hnL hs.le]
  have hex : bracket ((s:ℂ) • (R+J)) U=A := by
    change bracket ((s:ℂ) • (R+J)) (c • L)=A
    rw [scale_right,scale_left,spectator R J L hRL,hL,←Nat.cast_smul_eq_nsmul ℂ q A,smul_smul,smul_smul]
    have hqc : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
    have hsc : (s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hcoeff : c*(s:ℂ)*(q:ℂ)=1 := by dsimp only [c]; field_simp [hqc,hsc]
    rw [hcoeff,one_smul]
  have hdiff : ‖(s:ℂ) • (R+J)-(s:ℂ) • H‖ ≤ s*δ := by
    rw [←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left he hs.le
  refine ⟨⟨U,hU,?_⟩,?_⟩
  · nth_rw 1 [←hex]
    apply (commutator_change _ _ _).trans
    calc _ ≤ 2*(s*δ)*(1/(2*s)) := mul_le_mul
           (mul_le_mul_of_nonneg_left hdiff (by norm_num)) hU (norm_nonneg _) (by positivity)
         _ = δ := by field_simp
  · have hm : ‖bracket J A‖≤6 := (norm_sub_le _ _).trans (by
      have h := (norm_mul_le J A).trans (mul_le_of_le_one_right (norm_nonneg _) hnA)
      have h' := (norm_mul_le A J).trans (mul_le_of_le_one_left (norm_nonneg _) hnA)
      linarith only [h,h',hnJ])
    have hb := norm_sub_rev (bracket H A) (bracket (R+J) A)
    have hd : ‖bracket H A-bracket (R+J) A‖≤2*δ := by
      rw [hb]
      exact (commutator_change _ _ _).trans ((mul_le_of_le_one_right (by positivity) hnA).trans
        (mul_le_mul_of_nonneg_left he (by norm_num)))
    have htriangle := norm_le_norm_sub_add (bracket H A) (bracket (R+J) A)
    rw [spectator R J A hRA] at htriangle hd
    rw [scale_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith only [htriangle,hd,hm]

/-- Pair decorrelation depends on the ratio of the slow frequency to the fast one. -/
theorem calibrated_pair (H : selfAdjoint (Mat I)) (A B : Mat I) (i : I) {s t δ : ℝ}
    (hs : 0<s) (hA : probeAt H.val A s δ) (hB : probeAt H.val B t δ) (nB : ‖B‖≤1) :
    ‖energyDiagonal H (A*B) i‖≤δ+(1/(2*s))*(t*(6+2*δ)) := by
  obtain ⟨L,hn,he⟩ := hA.1
  apply (pair_signal H A L B i).trans
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) nB).trans he)
    (mul_le_mul hn hB.2 (norm_nonneg _) (by positivity))

#print axioms calibrate_probe
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
