import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.CosineSums
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-! # Overlap of an evolved observable as a cosine sum over level pairs

In the eigenbasis of H an observable P has entries X_ij, and the overlap of
P with its conjugate by exp(-itH) is ∑ |X_ij|² cos((E_i - E_j) t) divided by
the dimension. For a Hermitian involution the weights |X_ij|²/dim form a
probability on level pairs; its second and fourth moments in the frequency
E_i - E_j are the normalized squared sizes of [H,P] and [H,[H,P]]. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A matrix written in the eigenbasis of H. -/
def eigenMatrix {H : Matrix d d ℂ} (hH : H.IsHermitian) (M : Matrix d d ℂ) : Matrix d d ℂ :=
  star (hH.eigenvectorUnitary : Matrix d d ℂ)*M*(hH.eigenvectorUnitary : Matrix d d ℂ)

/-- Weight of a pair of levels in the spectral measure of P. -/
def pairWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (P : Matrix d d ℂ) (k : d × d) : ℝ :=
  ‖eigenMatrix hH P k.1 k.2‖^2/Fintype.card d

/-- Frequency of a pair of levels. -/
def pairFrequency {H : Matrix d d ℂ} (hH : H.IsHermitian) (k : d × d) : ℝ :=
  hH.eigenvalues k.1-hH.eigenvalues k.2

theorem pairWeight_nonneg {H : Matrix d d ℂ} (hH : H.IsHermitian) (P : Matrix d d ℂ) (k : d × d) :
    0 ≤ pairWeight hH P k := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem unitary_left {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Matrix d d ℂ)*(hH.eigenvectorUnitary : Matrix d d ℂ)=1 :=
  (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).1

private theorem unitary_right {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix d d ℂ)*star (hH.eigenvectorUnitary : Matrix d d ℂ)=1 :=
  (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2

/-- The Hilbert–Schmidt size does not depend on the basis. -/
theorem frobSq_eigenMatrix {H : Matrix d d ℂ} (hH : H.IsHermitian) (M : Matrix d d ℂ) :
    frobSq (eigenMatrix hH M)=frobSq M := by
  apply Complex.ofReal_injective
  rw [ofReal_frobSq_eq_trace,ofReal_frobSq_eq_trace]
  unfold eigenMatrix
  set V := (hH.eigenvectorUnitary : Matrix d d ℂ)
  have he : star (star V*M*V)*(star V*M*V)=star V*(star M*M)*V := by
    rw [star_mul,star_mul,star_star]
    calc
      star V*(star M*V)*(star V*M*V)=star V*star M*(V*star V)*M*V := by noncomm_ring
      _ = _ := by
        rw [unitary_right hH,mul_one]
        noncomm_ring
  rw [he,trace_mul_cycle,unitary_right hH,one_mul]

/-- H is diagonal in its eigenbasis. -/
private theorem eigenMatrix_self {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    eigenMatrix hH H=diagonal fun i => (hH.eigenvalues i:ℂ) := by
  unfold eigenMatrix
  set V := (hH.eigenvectorUnitary : Matrix d d ℂ)
  have h1 : star V*H*V=star V*(V*diagonal (fun i => (hH.eigenvalues i:ℂ))*star V)*V :=
    congrArg (fun X => star V*X*V) (isHermitian_eq_conj_diagonal hH)
  rw [h1]
  calc
    star V*(V*diagonal (fun i => (hH.eigenvalues i:ℂ))*star V)*V =
        (star V*V)*diagonal (fun i => (hH.eigenvalues i:ℂ))*(star V*V) := by noncomm_ring
    _ = _ := by rw [unitary_left hH,one_mul,mul_one]

/-- A commutator with H multiplies the entry of a level pair by its frequency. -/
theorem eigenMatrix_commutator {H : Matrix d d ℂ} (hH : H.IsHermitian) (M : Matrix d d ℂ)
    (i j : d) :
    eigenMatrix hH (H*M-M*H) i j=((pairFrequency hH (i,j):ℝ):ℂ)*eigenMatrix hH M i j := by
  have he : eigenMatrix hH (H*M-M*H) =
      eigenMatrix hH H*eigenMatrix hH M-eigenMatrix hH M*eigenMatrix hH H := by
    unfold eigenMatrix
    set V := (hH.eigenvectorUnitary : Matrix d d ℂ)
    calc
      star V*(H*M-M*H)*V=star V*H*1*M*V-star V*M*1*H*V := by noncomm_ring
      _ = star V*H*(V*star V)*M*V-star V*M*(V*star V)*H*V := by rw [unitary_right hH]
      _ = _ := by noncomm_ring
  rw [he,eigenMatrix_self,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  unfold pairFrequency
  push_cast
  ring

/-- The overlap of P with its conjugate by exp(-itH), before normalization. -/
theorem trace_evolution_overlap {H : Matrix d d ℂ} (hH : H.IsHermitian) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (t : ℝ) :
    (trace (star (unitaryEvolution H t)*P*unitaryEvolution H t*P)).re =
      ∑ i, ∑ j, ‖eigenMatrix hH P i j‖^2*Real.cos (pairFrequency hH (i,j)*t) := by
  set V := (hH.eigenvectorUnitary : Matrix d d ℂ) with hV
  set X := eigenMatrix hH P with hXdef
  let lam : d → ℂ := fun i => Complex.exp (-(Complex.I*(t*hH.eigenvalues i)))
  have hX : X.IsHermitian := isHermitian_conjTranspose_mul_mul V hP
  have hU : unitaryEvolution H t=V*diagonal lam*star V := unitaryEvolution_spectral hH t
  have hstar : star (V*diagonal lam*star V)=V*diagonal (star lam)*star V := by
    rw [star_mul,star_mul,star_star,star_eq_conjTranspose (diagonal lam),diagonal_conjTranspose,
      mul_assoc]
  have hcyc : trace (star (unitaryEvolution H t)*P*unitaryEvolution H t*P) =
      trace (diagonal (star lam)*X*diagonal lam*X) := by
    rw [hU,hstar]
    have h1 : V*diagonal (star lam)*star V*P*(V*diagonal lam*star V)*P =
        V*(diagonal (star lam)*(star V*P*V)*diagonal lam*(star V*P)) := by noncomm_ring
    have h2 : diagonal (star lam)*(star V*P*V)*diagonal lam*(star V*P)*V =
        diagonal (star lam)*(star V*P*V)*diagonal lam*(star V*P*V) := by noncomm_ring
    rw [h1,trace_mul_comm,h2]
    rfl
  have hterm (i j : d) : (star (lam i)*X i j*lam j*X j i).re =
      ‖X i j‖^2*Real.cos (pairFrequency hH (i,j)*t) := by
    have hji : X j i=star (X i j) := by rw [←hX.apply i j,star_star]
    have hphase : star (lam i)*lam j =
        Complex.exp ((((pairFrequency hH (i,j)*t:ℝ)):ℂ)*Complex.I) := by
      dsimp only [lam]
      rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_add]
      congr 1
      unfold pairFrequency
      simp only [map_neg,map_mul,Complex.conj_I,Complex.conj_ofReal]
      push_cast
      ring
    have hnorm : X i j*star (X i j)=((‖X i j‖^2:ℝ):ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have he : star (lam i)*X i j*lam j*X j i =
        Complex.exp ((((pairFrequency hH (i,j)*t:ℝ)):ℂ)*Complex.I)*((‖X i j‖^2:ℝ):ℂ) := by
      rw [hji,←hphase,←hnorm]
      ring
    rw [he,Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re,mul_comm]
  rw [hcyc,trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal,diagonal_mul]
  exact hterm i j

/-- Spectral form of the overlap. -/
theorem returnOverlap_unitaryEvolution {H : Matrix d d ℂ} (hH : H.IsHermitian) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (t : ℝ) :
    returnOverlap (unitaryEvolution H t) P =
      ∑ k : d × d, pairWeight hH P k*Real.cos (pairFrequency hH k*t) := by
  unfold returnOverlap
  rw [trace_evolution_overlap hH hP,Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  unfold pairWeight
  ring

/-- The pair weights of a Hermitian involution sum to one. -/
theorem sum_pairWeight [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hsq : P*P=1) : ∑ k : d × d, pairWeight hH P k=1 := by
  have hc : (0:ℝ)<Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hf : frobSq P=Fintype.card d := by
    apply Complex.ofReal_injective
    have hPs : star P=P := hP
    rw [ofReal_frobSq_eq_trace,hPs,hsq,trace_one]
    push_cast
    rfl
  have hs : ∑ k : d × d, ‖eigenMatrix hH P k.1 k.2‖^2=frobSq P := by
    rw [←frobSq_eigenMatrix hH P,Fintype.sum_prod_type]
    rfl
  unfold pairWeight
  rw [←sum_div,hs,hf,div_self hc.ne']

/-- Second moment of the pair weights: the squared size of [H,P]. -/
theorem sum_pairWeight_sq {H : Matrix d d ℂ} (hH : H.IsHermitian) (P : Matrix d d ℂ) :
    ∑ k : d × d, pairWeight hH P k*pairFrequency hH k^2=frobSq (H*P-P*H)/Fintype.card d := by
  rw [←frobSq_eigenMatrix hH (H*P-P*H),frobSq,Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [eigenMatrix_commutator,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold pairWeight
  ring

/-- Fourth moment of the pair weights: the squared size of [H,[H,P]]. -/
theorem sum_pairWeight_fourth {H : Matrix d d ℂ} (hH : H.IsHermitian) (P : Matrix d d ℂ) :
    ∑ k : d × d, pairWeight hH P k*pairFrequency hH k^4 =
      frobSq (H*(H*P-P*H)-(H*P-P*H)*H)/Fintype.card d := by
  rw [←frobSq_eigenMatrix hH (H*(H*P-P*H)-(H*P-P*H)*H),frobSq,Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  rw [eigenMatrix_commutator,eigenMatrix_commutator,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  unfold pairWeight
  ring

#print axioms returnOverlap_unitaryEvolution
#print axioms sum_pairWeight_fourth
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns