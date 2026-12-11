import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.ScalarTail
import GaloisForLFunctions.HTGeometry.SiteFactorInteractionCoordinates
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Spectator multiplicity for a nearby involution

Rounding the active Hermitian block gives a reflection with the same trace
as the target. Their sum intertwines them and stays invertible under any
operator perturbation of norm less than one.
-/
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexStarModule
namespace GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem round_active {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (h : A.IsHermitian) :
    ∃ S L : Matrix I I ℂ, S*S=1 ∧ (A+S)*L=1 ∧ L*(A+S)=1 ∧ ‖L‖ ≤ 1 ∧
      ∃ k : ℕ, S.trace=(Fintype.card I:ℂ)-2*k := by
  classical
  let F := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) h.eigenvectorUnitary
  let a (i : I) : ℂ := h.eigenvalues i
  let b (i : I) : ℂ := if h.eigenvalues i < 0 then -1 else 1
  let c (i : I) := (a i+b i)⁻¹
  have hn (i : I) : 1 ≤ ‖a i+b i‖ := by
    by_cases ht : h.eigenvalues i<0
    · change 1 ≤ ‖(h.eigenvalues i:ℂ)+(if h.eigenvalues i<0 then -1 else 1)‖
      rw [if_pos ht,←sub_eq_add_neg,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_neg (by linarith only [ht])]
      linarith only [ht]
    · change 1 ≤ ‖(h.eigenvalues i:ℂ)+(if h.eigenvalues i<0 then -1 else 1)‖
      rw [if_neg ht,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith only [le_of_not_gt ht])]
      linarith only [le_of_not_gt ht]
  have hne (i : I) : a i+b i ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hn i))
  have h1 (f : I → ℂ) (hf : ∀ i, f i=1) : diagonal f=1 := by
    rw [show f=fun _ => 1 from funext hf,Matrix.diagonal_one]
  have hA : A=F (diagonal a) := h.spectral_theorem
  have hAS : A+F (diagonal b)=F (diagonal (fun i => a i+b i)) := by
    rw [hA,←map_add,Matrix.diagonal_add]
  refine ⟨F (diagonal b),F (diagonal c),?_,?_,?_,?_,?_⟩
  · rw [← map_mul,Matrix.diagonal_mul_diagonal,h1 _ (fun i => by by_cases ht : h.eigenvalues i<0 <;> simp [b,ht]),map_one]
  · rw [hAS,←map_mul,Matrix.diagonal_mul_diagonal,h1 _ (fun i => mul_inv_cancel₀ (hne i)),map_one]
  · rw [hAS,←map_mul,Matrix.diagonal_mul_diagonal,h1 _ (fun i => inv_mul_cancel₀ (hne i)),map_one]
  · dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply,l2_opNorm_unitary_conj_eq h.eigenvectorUnitary.property,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (norm_inv _).le.trans (inv_le_one_of_one_le₀ (hn i))
  · refine ⟨(univ.filter fun i => h.eigenvalues i<0).card,?_⟩
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,h.eigenvectorUnitary.property.1,one_mul,Matrix.trace_diagonal]
    have he (i : I) : b i=1-2*(if h.eigenvalues i<0 then 1 else 0) := by
      by_cases ht : h.eigenvalues i<0 <;> norm_num [b,ht]
    simp_rw [he]
    rw [sum_sub_distrib,←mul_sum,Finset.sum_boole]
    simp

private theorem equal_trace_of_perturbation {I : Type*} [Fintype I] [DecidableEq I]
    {R A S L : Matrix I I ℂ} (hR : R*R=1) (hS : S*S=1)
    (hL : (A+S)*L=1) (hL' : L*(A+S)=1) (hn : ‖L‖ ≤ 1) (he : ‖R-A‖ < 1) :
    R.trace=S.trace := by
  have hu : IsUnit (A+S) := ⟨⟨A+S,L,hL,hL'⟩,rfl⟩
  have hsmall : ‖L*(A-R)‖ < 1 := (norm_mul_le ..).trans_lt <| (mul_le_mul_of_nonneg_right hn
    (norm_nonneg _)).trans_lt (by rwa [one_mul,norm_sub_rev])
  have hsum : (A+S)*(1-L*(A-R))=R+S := by rw [mul_sub,mul_one,←mul_assoc,hL,one_mul]; abel
  obtain ⟨v,hv⟩ := hsum ▸ hu.mul (isUnit_one_sub_of_norm_lt_one hsmall)
  have hconj : (v:Matrix I I ℂ)*S*(↑(v⁻¹):Matrix I I ℂ)=R := by
    have hi : (v:Matrix I I ℂ)*S=R*(v:Matrix I I ℂ) := by rw [hv,add_mul,mul_add,hS,hR,add_comm]
    rw [hi,mul_assoc,Units.mul_inv, mul_one]
  rw [←hconj,Matrix.trace_mul_cycle,Units.inv_mul,one_mul]

/-- A Hermitian active block within unit operator distance of an involution
forces the target trace to be a spectator multiple of an integer sign sum. -/
theorem trace_tensor_spectators {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (R : Matrix (I×J) (I×J) ℂ) (hR : R*R=1)
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (he : ‖R-A ⊗ₖ (1 : Matrix J J ℂ)‖<1) :
    ∃ k : ℕ, R.trace=((Fintype.card I:ℂ)-2*k)*(Fintype.card J:ℂ) := by
  obtain ⟨S,L,hS,hL,hL',hn,k,htr⟩ := round_active hA
  let U : Matrix J J ℂ := 1
  have hmul (C D : Matrix I I ℂ) : (C ⊗ₖ U)*(D ⊗ₖ U)=(C*D) ⊗ₖ U := by rw [←Matrix.mul_kronecker_mul]; simp [U]
  have h1 : (1 : Matrix I I ℂ) ⊗ₖ U = 1 := Matrix.one_kronecker_one
  have htrace := equal_trace_of_perturbation (A:=A ⊗ₖ U) (S:=S ⊗ₖ U) (L:=L ⊗ₖ U) hR
    (by rw [hmul,hS,h1]) (by rw [←Matrix.add_kronecker,hmul,hL,h1])
    (by rw [←Matrix.add_kronecker,hmul,hL',h1]) (by rwa [l2_opNorm_kronecker_one]) he
  exact ⟨k,by simpa only [Matrix.trace_kronecker,htr,U,Matrix.trace_one] using htrace⟩

/-- Relative phases of a physical circuit preserve site support. Taking the
Hermitian part before rounding shows that each spectator copy contributes
the same active integer trace, even if the circuit is non-Hermitian. -/
theorem trace_site_spectators {K : ℕ} {S : Finset (Fin K)} (R : Reg K)
    (hR : R*R=1) (hH : R.IsHermitian) {Q : Reg K} (hQ : IsSiteSupported S Q)
    (he : ‖R-Q‖<1) :
    ∃ k : ℕ, R.trace=(((2^S.card:ℕ):ℂ)-2*k)*((2^(K-S.card):ℕ):ℂ) := by
  classical
  let e := configurationSplitEquiv (fun _ : Fin K => Bool) S
  let F := Matrix.reindexAlgEquiv ℂ ℂ e
  obtain ⟨B,hB⟩ := exists_liftLocalMatrix_of_isSiteSupported hQ
  have hreal : (ℜ Q : Reg K)=liftLocalMatrix S (ℜ B : _) := by
    rw [realPart_apply_coe Q,realPart_apply_coe B,hB,liftLocalMatrix_smul,liftLocalMatrix_add]
    rw [show star (liftLocalMatrix S B)=liftLocalMatrix S (star B) from conjTranspose_liftLocalMatrix S B]
  have hRH : (ℜ R : Reg K)=R := by
    rw [realPart_apply_coe,show star R=R from hH,←two_smul ℝ,smul_smul]
    norm_num
  have hle : ‖R-(ℜ Q : Reg K)‖ ≤ ‖R-Q‖ := by
    conv_lhs => rw [←hRH]
    change ‖((ℜ R-ℜ Q : selfAdjoint (Reg K)) : Reg K)‖ ≤ ‖R-Q‖
    rw [←map_sub,realPart_apply_coe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹)]
    have hn := norm_add_le (R-Q) (star (R-Q))
    rw [norm_star] at hn
    linarith only [hn]
  have hF : F (ℜ Q : Reg K)=(ℜ B : _) ⊗ₖ 1 := by
    rw [hreal]
    exact reindex_liftLocalMatrix_eq_kronecker_one S _
  obtain ⟨k,hk⟩ := trace_tensor_spectators (F R) (by rw [←map_mul,hR,map_one])
    (ℜ B : _) (IsSelfAdjoint.isHermitian selfAdjoint.isSelfAdjoint)
    (by rw [←hF,←map_sub]; simpa only [F,l2_opNorm_reindexAlgEquiv_eq] using hle.trans_lt he)
  have htr : (F R).trace=R.trace := e.symm.sum_comp fun i => R i i
  rw [htr] at hk
  exact ⟨k,by simpa [LocalConfiguration,OutsideConfiguration,Fintype.card_subtype_compl] using hk⟩

#print axioms trace_tensor_spectators
#print axioms trace_site_spectators
end
end GaloisForLFunctions.HTGeometry.SpectralApproximation.Multiplicity
