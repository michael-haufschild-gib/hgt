import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Choi
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw
import GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum
import GaloisForLFunctions.HTGeometry.PathShellPatchTransport
import GaloisForLFunctions.HTGeometry.RealAffineHermitianFamilyProjectiveGenericity
import GaloisForLFunctions.HTGeometry.PathCarrierSeparatingDirection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.ThreeBlocks
import Mathlib.LinearAlgebra.Vandermonde

/-! # A nonlinear spectral surrogate for local evolutions

The closure of the set of evolutions, allowing all static path
coefficients, contains the evolution under the square of every path
Hamiltonian up to phase. First use the phase torus, then perturb
a possibly degenerate generator along one real line. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open MeasureTheory Set
open AccuracyScales.TenthPlateau

theorem reading_phase (r : ℕ) (S : Finset (Fin n)) (U : Reg n) {z : ℂ} (hz : ‖z‖=1) :
    reading r S (z • U)=reading r S U := by
  have hp : state r (z • U)=z^r • state r U := by
    apply PiLp.ext
    intro x
    simp only [state_apply,matrixNormalizedChoi,Matrix.smul_apply,smul_eq_mul,
      mul_div_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      PiLp.smul_apply]
  have ha : alt S (z^r • state r U)=z^r • alt S (state r U) := by
    apply PiLp.ext
    intro x
    simp only [alt_apply,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have h : conj (z^r) * z^r=1 := by
    rw [Complex.conj_mul',norm_pow,hz,one_pow,Complex.ofReal_one,one_pow]
  rw [reading,signal,hp,ha,inner_smul_left,inner_smul_right,←mul_assoc,h,one_mul]
  rfl

private theorem squared (H : Reg n) (h : H.IsHermitian) :
    H*H = (h.eigenvectorUnitary : Reg n) * diagonal (fun i => ((h.eigenvalues i^2:ℝ):ℂ)) *
      star (h.eigenvectorUnitary : Reg n) := by
  let V := (h.eigenvectorUnitary : Reg n)
  let B := diagonal fun i => (h.eigenvalues i:ℂ)
  have he : H=V*B*star V := isHermitian_eq_conj_diagonal h
  have hv : star V*V=1 := (Unitary.mem_iff.mp h.eigenvectorUnitary.2).1
  calc
    H*H = V*B*(star V*V)*B*star V := by rw [he]; simp only [mul_assoc]
    _ = V*(B*B)*star V := by rw [hv,mul_one,mul_assoc V B B]
    _ = _ := by simp only [B,V,diagonal_mul_diagonal,sq,Complex.ofReal_mul]

private theorem spectral_zero {H : Reg n} (h : H.IsHermitian)
    (hg : MaximallyProjectiveEnergy h.eigenvalues) (test : Reg n → ℝ)
    (hc : Continuous test) (hp : ∀ U : Reg n, ∀ z : ℂ, ‖z‖=1 → test (z • U)=test U)
    (ha : ∀ t : ℝ, test (unitaryEvolution H t)=0) (t : ℝ) :
    test (unitaryEvolution (H*H) t)=0 := by
  let d := 2^n-1
  let e : Bits n ≃ Fin (d+1) := (Fintype.equivFin _).trans
    (finCongr (by simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,d]
                  have : 0 < (2:ℕ)^n := by positivity
                  omega))
  let E := fun i => h.eigenvalues (e.symm i)
  let V := hermitianEigenbasisUnitary h
  have hd := RHTower.denseRange_projectivePhysicalPhaseFlowHom E (hg.comp_equiv e.symm)
  have hall (θ : Fin d → UnitAddCircle) : test (projectiveSpectralMatrix e V θ)=0 := by
    refine hd.induction_on (p:=fun u => test (projectiveSpectralMatrix e V u)=0)
      θ (isClosed_eq (hc.comp (continuous_projectiveSpectralMatrix e V))
        continuous_const) ?_
    intro s
    have hs := ha s
    rw [unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix e h,
      hp _ _ (by simp [Complex.norm_exp])] at hs
    exact hs
  let z (i : Fin (d+1)) := Complex.exp (-(Complex.I*(t*(E i^2:ℝ))))
  have hz (i) : ‖z i‖=1 := by
    have hnorm (u : ℝ) : ‖Complex.exp (-(Complex.I*((t:ℂ)*(u:ℂ))))‖=1 := by
      simp [Complex.norm_exp]
    exact hnorm _
  have hm : unitaryEvolution (H*H) t = (spectralPhaseUnitary e V z hz).val := by
    rw [squared H h,unitaryEvolution_conj_diagonal _ h.eigenvectorUnitary.2]
    have he : z ∘ e = fun i => Complex.exp (-(Complex.I*(t*(h.eigenvalues i^2:ℝ)))) := by
      funext i; simp only [Function.comp_apply,z,E,Equiv.symm_apply_apply]
    change _ = V.val * diagonal (z ∘ e) * star V.val
    rw [he]
    rfl
  rw [hm,spectralPhaseUnitary_eq_phase_zero_smul_projectiveSpectralMatrix,
    hp _ _ (hz 0)]
  exact hall _

private theorem same_energy {H X : Reg n} (hH : H.IsHermitian) (hX : X.IsHermitian) (h : H=X) :
    hH.eigenvalues=hX.eigenvalues := by subst X; rfl

/-- A witness on any path of at least three sites can be approached by
ordinary path evolutions even when the witness has spectral collisions. -/
theorem detected_of_square (hn : 0 < n) (test : Reg (n+2) → ℝ)
    (hc : Continuous test) (hp : ∀ U : Reg (n+2), ∀ z : ℂ, ‖z‖=1 → test (z • U)=test U)
    (u : PathShell n) (t : ℝ)
    (hu : 0 ≠ test (unitaryEvolution (pathHamiltonian u * pathHamiltonian u) t)) :
    ∃ v : PathShell n, ∃ s : ℝ, 0 ≠ test (unitaryEvolution (pathHamiltonian v) s) := by
  by_contra! h
  obtain ⟨w,hw⟩ : ∃ w : PathShell n, MaximallyProjectiveEnergy
      (isSelfAdjoint_pathHamiltonian w).isHermitian.eigenvalues := by
    letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
    obtain ⟨ω,hω⟩ := gaussian_path_all_prefixes_maximally_projective.exists
    cases n with
    | zero => omega
    | succ k => exact ⟨_,hω k⟩
  let L := pathHamiltonianLM n
  let f (x : Fin 1 → ℝ) := u+x 0 • (w-u)
  let g (x : Fin 1 → ℝ) := L (f x)
  let M := realAffineMatrixPolynomial (L u) (fun _ : Fin 1 => L (w-u))
  have he (x) : M.map (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i => (x i:ℂ)))=g x := by
    unfold M g f
    rw [eval_realAffineMatrixPolynomial,map_add,map_smul]
    ext a b
    simp [realAffineMatrix,Matrix.smul_apply,Complex.real_smul]
  have hf (x : Fin 1 → ℝ) : (M.map (MvPolynomial.eval₂Hom (RingHom.id ℂ)
      (fun i => (x i:ℂ)))).IsHermitian := by
    rw [he]; exact (isSelfAdjoint_pathHamiltonian _).isHermitian
  have he' (x) := same_energy (hf x) (isSelfAdjoint_pathHamiltonian (f x)).isHermitian (he x)
  have hd := (polynomialHermitianMatrixMaximalSet_dense_residual_fullMeasure M hf
    (fun _ => 1) (by
      rw [he',show f (fun _ => 1)=w by dsimp only [f];rw [one_smul];abel]
      exact hw)).1
  letI : CStarAlgebra (Reg (n+2)) := {}
  letI : NormedAlgebra ℚ (Reg (n+2)) := .restrictScalars ℚ ℂ _
  have hg : Continuous g := L.continuous_of_finiteDimensional.comp
    (continuous_const.add ((continuous_apply 0).smul continuous_const))
  have hc' : Continuous (fun x => test (unitaryEvolution (g x*g x) t)) :=
    (hc).comp (NormedSpace.exp_continuous.comp
      (((hg.mul hg).const_smul (-Complex.I)).const_smul t))
  have hz : polynomialHermitianMatrixMaximalSet M hf ⊆
      {x | test (unitaryEvolution (g x*g x) t) = 0} := by
    intro x hx
    have hj : MaximallyProjectiveEnergy (hf x).eigenvalues := hx
    rw [he'] at hj
    exact spectral_zero (isSelfAdjoint_pathHamiltonian (f x)).isHermitian hj test hc hp
      (fun s => (h (f x) s).symm) t
  have h₀ := closure_minimal hz (isClosed_eq hc' continuous_const) (hd 0)
  have hf₀ : g 0=pathHamiltonian u := by simp only [g,f,Pi.zero_apply,zero_smul,add_zero]; rfl
  change test (unitaryEvolution (g 0*g 0) t)=0 at h₀
  rw [hf₀] at h₀
  exact hu h₀.symm

theorem witness_of_square (hn : 0 < n) {S : Finset (Fin (n+2))} (u : PathShell n) (t : ℝ)
    (hu : 0 < reading r S (unitaryEvolution (pathHamiltonian u * pathHamiltonian u) t)) :
    ∃ v : PathShell n, ∃ s : ℝ, 0 < reading r S (unitaryEvolution (pathHamiltonian v) s) := by
  obtain ⟨v,s,h⟩ := detected_of_square hn (reading r S) (continuous_reading r S)
    (fun U _ hz => reading_phase _ _ U hz) u t hu.ne
  exact ⟨v,s,lt_of_le_of_ne (signal_nonneg _ _) h⟩

#print axioms detected_of_square
#print axioms witness_of_square

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Full left-right minors from the square of a Z field

Flipping one site on each side gives energies A−2(i+j). After
squaring, the mixed term produces a Vandermonde matrix. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open WeakBonds
open AccuracyScales.TenthPlateau

private def θ (r : ℕ) := Real.pi/((r:ℝ)+1)

private theorem θ_pos : 0 < θ r := div_pos Real.pi_pos (by positivity)

private def roots (i : Fin r) :=
  Complex.exp (Complex.I*(((θ r*i.val:ℝ)):ℂ))

private theorem unique_roots : Function.Injective (roots (r:=r)) := by
  have hi (i : Fin r) :
      -Real.pi < (Complex.I*(((θ r*i.val:ℝ)):ℂ)).im ∧
        (Complex.I*(((θ r*i.val:ℝ)):ℂ)).im ≤ Real.pi := by
    rw [Complex.I_mul_im,Complex.ofReal_re]
    refine ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le
      (mul_nonneg θ_pos.le (Nat.cast_nonneg _)),?_⟩
    rw [θ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr i.isLt.le).trans (le_add_of_nonneg_right zero_le_one)) Real.pi_pos.le
  intro i j h
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hi i).1 (hi i).2 (hi j).1 (hi j).2 h
  have h' := congrArg Complex.im he
  rw [Complex.I_mul_im,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_re] at h'
  exact Fin.ext (Nat.cast_injective (R:=ℝ) (mul_left_cancel₀ θ_pos.ne' h'))

private def freq (r : ℕ) := -θ r/8

private def tag (w x : ℝ) := Complex.exp (-(Complex.I*(w*x)))

private theorem tag_ne (w x : ℝ) : tag w x ≠ 0 := Complex.exp_ne_zero _

/-- Row and column phases leave just the monomials in the roots. -/
private theorem split_tag (A : ℝ) (i j : Fin r) :
    tag (freq r) ((A-2*(i.val+j.val:ℝ))^2) =
      tag (freq r) ((A-2*i.val)^2) *
        (tag (freq r) ((A-2*j.val)^2-A^2) * roots i ^ j.val) := by
  unfold tag roots freq
  rw [←Complex.exp_nat_mul,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem nonzero (A : ℝ) {c : ℂ} (hc : c ≠ 0) :
    (Matrix.of fun i j : Fin r => tag (freq r) ((A-2*(i.val+j.val:ℝ))^2)/c).det ≠ 0 := by
  let X (i : Fin r) := tag (freq r) ((A-2*i.val)^2)/c
  let Y (j : Fin r) := tag (freq r) ((A-2*j.val)^2-A^2)
  let B := Matrix.of fun i j : Fin r => Y j * vandermonde roots i j
  have he (i j : Fin r) : tag (freq r) ((A-2*(i.val+j.val:ℝ))^2)/c = X i * B i j := by
    rw [split_tag]
    dsimp only [B,X,Y,Matrix.of_apply,vandermonde_apply]
    ring
  have hb : B.det ≠ 0 := by
    rw [show B = Matrix.of (fun i j => Y j * vandermonde roots i j) from rfl,
      Matrix.det_mul_row]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => tag_ne _ _)
      (Matrix.det_vandermonde_ne_zero_iff.mpr unique_roots)
  simp only [he,Matrix.det_mul_column]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => div_ne_zero (tag_ne _ _) hc) hb

def middle (r : ℕ) : Fin (2*r+1) := ⟨r,by omega⟩

private def lattice (r : ℕ) : PathShell (2*r) := WithLp.toLp 2 fun l =>
  match l with
  | Sum.inl sq => if sq.2=2 then (sq.1.val:ℝ) else 0
  | Sum.inr _ => 0

private def low (i : Fin r) : Fin (2*r+2) := ⟨i.val,by omega⟩
private def high (i : Fin r) : Fin (2*r+2) := ⟨r+1+i.val,by omega⟩

private def spin (i : Fin r) : Bits (2*r+2) :=
  fun s => if s=low i ∨ s=high i then true else false

private def samples (r : ℕ) : Sample (2*r+2) r := fun i => (spin i,spin i)

private def baseline (r : ℕ) := (∑ s : Fin (2*r+2), (s.val:ℝ))-2*((r:ℝ)+1)

private theorem lattice_energy (i j : Fin r) :
    pathDiagEnergy (lattice r) (pick (leftBlock (middle r)) (spin i) (spin j)) =
      baseline r - 2*(i.val+j.val:ℝ) := by
  let S := leftBlock (middle r)
  let x := pick S (spin i) (spin j)
  have hem (p : Fin r) : low p ∈ S := mem_Iic.mpr (by
    simp only [low,middle,Fin.le_def,Fin.val_castSucc]; omega)
  have hen (p : Fin r) : high p ∉ S := fun h => by
    have hh := mem_Iic.mp h
    simp only [high,middle,Fin.le_def,Fin.val_castSucc] at hh
    omega
  have hs (s : Fin (2*r+2)) : s.val * siteSign x s =
      (s.val:ℝ) - (if s=low i then 2*((low i).val:ℝ) else 0) -
        (if s=high j then 2*((high j).val:ℝ) else 0) := by
    by_cases h : s ∈ S
    · have he (p : Fin r) : s ≠ high p := fun he => hen p (he ▸ h)
      by_cases hl : s=low i
      · subst s
        simp [x,siteSign,pick,h,spin,he]; ring
      simp [x,siteSign,pick,h,spin,he,hl]
    have he (p : Fin r) : s ≠ low p := fun he => h (he.symm ▸ hem p)
    by_cases hh : s=high j
    · subst s
      simp [x,siteSign,pick,h,spin,he]; ring
    simp [x,siteSign,pick,h,spin,he,hh]
  have hl (s : Fin (2*r+2)) : lattice r (.inl (s,2)) = s.val := by simp [lattice]
  have hr (e : Fin (2*r+1)) : lattice r (.inr (e,(2,2)))=0 := by rfl
  change pathDiagEnergy (lattice r) x=_
  simp only [pathDiagEnergy,hl,hr,zero_mul,sum_const_zero,add_zero,zSetSign_singleton_eq,
    hs,sum_sub_distrib,Fintype.sum_ite_eq',baseline,low,high,Nat.cast_add,Nat.cast_one]
  ring

private theorem sample_det (r : ℕ) :
    alt (leftBlock (middle r)) (state r (unitaryEvolution
      (pathHamiltonian (lattice r)*pathHamiltonian (lattice r)) (freq r))) (samples r) ≠ 0 := by
  have h (l : PathLabel (2*r)) (hl : ¬IsDiagLabel l) : lattice r l=0 := by
    cases l with
    | inl s => simp [IsDiagLabel] at hl; simp [lattice,hl]
    | inr a => rfl
  let E := pathDiagEnergy (lattice r)
  have ha : pathHamiltonian (lattice r)*pathHamiltonian (lattice r)=
      diagonal (fun i => ((E i^2:ℝ):ℂ)) := by
    rw [pathHamiltonian_eq_diagonal _ h,diagonal_mul_diagonal]
    simp only [E,sq,Complex.ofReal_mul]
  rw [alternating_sample,ha,unitaryEvolution_diagonal]
  simp only [samples,joint,matrixNormalizedChoi,diagonal_apply_eq,E,lattice_energy]
  exact nonzero (baseline r) (by exact_mod_cast
    (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos (α:=Bits (2*r+2))))).ne')

/-- One fixed chain of 2r+2 sites has a nonzero r-copy test at
some time. All entries of its coefficients and its date are finite. -/
theorem calibration (hr : 0 < r) :
    ∃ u : PathShell (2*r), ∃ t : ℝ,
      0 < reading r (leftBlock (middle r)) (unitaryEvolution (pathHamiltonian u) t) :=
  witness_of_square (by omega) (lattice r) (freq r)
    (reading_positive _ _ _ (sample_det r))

#print axioms calibration

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
