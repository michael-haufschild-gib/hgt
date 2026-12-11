import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.GaussianJet
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliNoncontextualCircuit

/-! # Every nonidentity Pauli has a full-rank commutator on a frozen Gaussian path -/
open Matrix MeasureTheory MvPolynomial
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
noncomputable section
private abbrev Mat (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ

/-- The determinant of the energy commutator is a polynomial in the
real coupling coordinates. One invertible specialization suffices. -/
private theorem det_generic {n : ℕ} (A : Mat (n+2)) (w : PathShell n)
    (hw : (pathHamiltonian w*A-A*pathHamiltonian w).det≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      let H := pathHamiltonian (pathPauliDisorderShell ω n)
      (H*A-A*H).det≠0 := by
  classical
  let d := Fintype.card (ChainLabel (n+2))
  let e := pathCoeffEquiv n
  let M (i : Fin d) := finitePauliMatrix (pathWord (e i))
  let B (i : Fin d) := M i*A-A*M i
  let Y : Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) (MvPolynomial (Fin d) ℂ) :=
    fun a b => ∑ i, X i*C (B i a b)
  have ev (u : PathShell n) : eval₂Hom (RingHom.id ℂ) (fun i => (u (e i):ℂ)) Y.det=
      (pathHamiltonian u*A-A*pathHamiltonian u).det := by
    let φ := eval₂Hom (RingHom.id ℂ) (fun i => (u (e i):ℂ))
    have hh : pathHamiltonian u=∑ i : Fin d, (u (e i):ℂ) • M i := by
      rw [pathHamiltonian_eq_sum]; exact (e.sum_comp _).symm
    change φ Y.det=_
    rw [RingHom.map_det,hh,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply congrArg Matrix.det
    ext a b
    change φ (Y a b)=_
    simp only [Y,φ,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C,RingHom.id_apply,
      Matrix.sum_apply,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,B,mul_sub]
  have ha := (gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae
    (SpectralJets.gaussian_ae_of_real_witness (RingHom.id ℂ) Y.det (v:=1) one_ne_zero
      ⟨fun i => w (e i),(ev w).symm ▸ hw⟩)
  filter_upwards [ha] with ω hω
  intro H
  change (pathHamiltonian (pathPauliDisorderShell ω n)*A-A*pathHamiltonian (pathPauliDisorderShell ω n)).det≠0
  rw [←ev]
  exact hω

private theorem pauli_det_ne_zero {n : ℕ} (P : Fin n→Option (Fin 3)) :
    (finitePauliMatrix P).det≠0 := by
  intro h
  have hh := congrArg Matrix.det (finitePauliMatrix_mul_self P)
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hh
  exact zero_ne_one hh

/-- A transverse onsite Pauli gives an invertible specialization for
every nonidentity word, including words supported on the entire chain. -/
theorem gaussian_pauli_commutators : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ n : ℕ,
    let H := pathHamiltonian (pathPauliDisorderShell ω n)
    ∀ P : Fin (n+2)→Option (Fin 3), P ≠ (fun _ => none) →
      (H*finitePauliMatrix P-finitePauliMatrix P*H).rank=2^(n+2) := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro P
  by_cases hP : P=fun _ => none
  · exact Filter.Eventually.of_forall fun _ h => (h hP).elim
  obtain ⟨i,b,hi⟩ : ∃ i b, P i=some b := by
    by_contra! h
    apply hP
    funext i
    cases he : P i with
    | none => rfl
    | some b => exact (h i b he).elim
  obtain ⟨a,ha⟩ := exists_ne b
  let Q := onsiteWord (n:=n) i a
  have hcomm : ¬Commute (finitePauliMatrix Q) (finitePauliMatrix P) := by
    rw [finitePauli_commute_iff_sign]
    change finitePauliConjugationSign (singlePauliAxisLabel i a) P≠1
    rw [finitePauliConjugationSign_singlePauliAxisLabel,hi]
    simp [boolPauliConjugationSign,ha,neg_ne_self.mpr (one_ne_zero : (1:ℂ)≠0)]
  let l : PathLabel n := .inl (i,a)
  let w : PathShell n := WithLp.toLp 2 (fun j => if j=l then 1 else 0)
  have hw : pathHamiltonian w=finitePauliMatrix Q := by
    rw [pathHamiltonian_eq_sum,Finset.sum_eq_single l]
    · simp [w,l,Q,pathWord]
    · intro j _ hj
      rw [show w j=0 from if_neg hj,Complex.ofReal_zero,zero_smul]
    · simp
  let A := finitePauliMatrix P
  have hab : A*finitePauliMatrix Q= -(finitePauliMatrix Q*A) := by
    rw [finitePauliMatrix_anticommute_of_not_commute Q P hcomm,neg_neg]
  have hbr : pathHamiltonian w*A-A*pathHamiltonian w=(2:ℂ) • (finitePauliMatrix Q*A) := by
    rw [hw,hab,sub_neg_eq_add,two_smul]
  have hdet : (pathHamiltonian w*A-A*pathHamiltonian w).det≠0 := by
    rw [hbr,Matrix.det_smul,Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pauli_det_ne_zero Q) (pauli_det_ne_zero P))
  filter_upwards [det_generic A w hdet] with ω hω _
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hω))

#print axioms gaussian_pauli_commutators
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
