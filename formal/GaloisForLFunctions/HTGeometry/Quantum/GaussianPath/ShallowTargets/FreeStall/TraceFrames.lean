import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Trace coefficients along a Majorana frame and its parity partner

For square complex matrices put ⟨A, B⟩ = tr(AB)/N. Let Q be a reflection
anticommuting with f, and g = iQf. Then

  ⟨Q, [f, W]⟩ = -2i ⟨g, W⟩,   ⟨Q, [Z, g]⟩ = -2i ⟨f, Z⟩.

Hence if the f_l are orthonormal and anticommute with Q, and
X = ∑ τ_l f_l + Z and Y = ∑ τ'_l g_l + W commute, the linear parts of X and
Y in the two frames are orthogonal up to the product of the remainders:

  |∑_{l ≤ L} ⟨f_l, X⟩ ⟨g_l, Y⟩| ≤ (L+2) ‖Z‖ ‖W‖.

The coefficient of Q in [X, Y] reads off the pairing of the f-part of X with
the g-part of Y; the cross terms with the remainders are linear in the
remainders and cancel against the same terms in the product of coefficients.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The normalized trace pairing ⟨A, B⟩ = tr(AB)/N. -/
def coef (A B : Matrix ι ι ℂ) : ℂ := (Fintype.card ι : ℂ)⁻¹*(A*B).trace

section Linear
variable (A B C : Matrix ι ι ℂ)

theorem coef_add : coef A (B+C)=coef A B+coef A C := by
  rw [coef,coef,coef,mul_add,trace_add,mul_add]

theorem coef_sub : coef A (B-C)=coef A B-coef A C := by
  rw [coef,coef,coef,mul_sub,trace_sub,mul_sub]

theorem coef_smul (c : ℂ) : coef A (c • B)=c*coef A B := by
  rw [coef,coef,mul_smul_comm,trace_smul,smul_eq_mul]
  ring

theorem coef_rsmul (c : ℝ) : coef A (c • B)=c*coef A B := by
  rw [← coef_smul, Complex.coe_smul]

theorem coef_sum (s : Finset ℕ) (F : ℕ → Matrix ι ι ℂ) :
    coef A (∑ k ∈ s, F k)=∑ k ∈ s, coef A (F k) := by
  rw [coef,mul_sum,trace_sum,mul_sum]
  rfl

theorem coef_zero : coef A 0=0 := by
  rw [coef,mul_zero,trace_zero,mul_zero]

theorem coef_comm : coef A B=coef B A := by
  rw [coef,coef,trace_mul_comm]

end Linear

/-- Anticommuting matrices are orthogonal. -/
theorem coef_eq_zero_of_anti {A B : Matrix ι ι ℂ} (h : A*B= -(B*A)) : coef A B=0 := by
  have e : (A*B).trace=(B*A).trace := trace_mul_comm A B
  rw [h,trace_neg] at e
  have e2 : (B*A).trace=0 := by linear_combination -e/2
  rw [coef,← trace_mul_comm,e2,mul_zero]

variable [DecidableEq ι]

/-- A matrix entry is bounded by the operator norm. -/
private theorem norm_entry_le (Y : Matrix ι ι ℂ) (i j : ι) : ‖Y i j‖ ≤ ‖Y‖ := by
  have hsingle : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ ι)‖=1 := by simp
  have h := Matrix.l2_opNorm_mulVec Y (EuclideanSpace.single j (1 : ℂ))
  rw [hsingle,mul_one] at h
  have hcol : Y *ᵥ (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ ι).ofLp=fun i => Y i j := by
    funext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_ite_eq']
  have hcoord := PiLp.norm_apply_le
    ((EuclideanSpace.equiv ι ℂ).symm (Y *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)) i
  rw [hcol] at h hcoord
  exact le_trans hcoord h

/-- The pairing is bounded by the operator norms. -/
theorem norm_coef_le [Nonempty ι] (A B : Matrix ι ι ℂ) : ‖coef A B‖ ≤ ‖A‖*‖B‖ := by
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have htr : ‖(A*B).trace‖ ≤ Fintype.card ι*‖A*B‖ := by
    rw [Matrix.trace]
    calc ‖∑ i, (A*B) i i‖ ≤ ∑ i, ‖(A*B) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖A*B‖ := Finset.sum_le_sum fun i _ => norm_entry_le _ i i
      _ = _ := by simp
  rw [coef,norm_mul,norm_inv,Complex.norm_natCast]
  calc (Fintype.card ι:ℝ)⁻¹*‖(A*B).trace‖ ≤ (Fintype.card ι:ℝ)⁻¹*(Fintype.card ι*‖A*B‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ‖A*B‖ := by field_simp
    _ ≤ _ := norm_mul_le A B

/-- A reflection has unit pairing with itself. -/
theorem coef_self_of_sq [Nonempty ι] {A : Matrix ι ι ℂ} (h : A*A=1) : coef A A=1 := by
  have hN : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coef,h,trace_one]
  exact inv_mul_cancel₀ hN

/-- A flip that commutes with B and anticommutes with A makes them orthogonal. -/
theorem coef_eq_zero_of_flip {A B q : Matrix ι ι ℂ} (hq : q*q=1) (hc : Commute B q)
    (ha : q*A= -(A*q)) : coef A B=0 := by
  have hf : q*(A*B)*q= -(A*B) := calc
    q*(A*B)*q=q*A*(B*q) := by simp only [mul_assoc]
    _ = q*A*(q*B) := by rw [hc.eq]
    _ = -(A*(q*q)*B) := by rw [ha]; simp only [neg_mul,mul_assoc]
    _ = -(A*B) := by rw [hq,mul_one]
  have hh : (q*(A*B)*q).trace=(A*B).trace := by
    rw [trace_mul_comm (q*(A*B)) q,← mul_assoc,hq,one_mul]
  rw [hf,trace_neg] at hh
  have e : (A*B).trace=0 := by linear_combination -hh/2
  rw [coef,e,mul_zero]

omit [DecidableEq ι] in
/-- The pairing of Hermitian matrices is real. -/
theorem coef_im_eq_zero {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (coef A B).im=0 := by
  have hs : star (A*B).trace=(A*B).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hA.eq,hB.eq,trace_mul_comm]
  have hr : ((A*B).trace).im=0 := by
    have := congrArg Complex.im hs
    rw [Complex.star_def,Complex.conj_im] at this
    linarith only [this]
  rw [coef,Complex.mul_im,hr,mul_zero,zero_add]
  have : ((Fintype.card ι : ℂ)⁻¹).im=0 := by
    rw [Complex.inv_im,Complex.natCast_im,neg_zero,zero_div]
  rw [this,zero_mul]

section Parity
variable {Q f : Matrix ι ι ℂ} (hQ : Q*Q=1) (hf : Q*f= -(f*Q))
include hQ hf

omit hQ in
/-- ⟨Q, [f, W]⟩ = -2i ⟨g, W⟩ for g = iQf. -/
theorem coef_parity_left (W : Matrix ι ι ℂ) :
    coef Q (f*W-W*f)=(-2*Complex.I)*coef (Complex.I • (Q*f)) W := by
  have e1 : (Q*(W*f)).trace=(f*Q*W).trace := by
    rw [← mul_assoc,trace_mul_comm,mul_assoc]
  have e2 : (f*Q*W).trace= -(Q*f*W).trace := by
    rw [show f*Q= -(Q*f) by rw [hf,neg_neg],neg_mul,trace_neg]
  have e3 : (Complex.I • (Q*f)*W).trace=Complex.I*(Q*f*W).trace := by
    rw [smul_mul_assoc,trace_smul,smul_eq_mul]
  rw [coef,coef,mul_sub,trace_sub,← mul_assoc Q f W,e1,e2,e3]
  have hI : Complex.I*Complex.I= -1 := Complex.I_mul_I
  linear_combination ((2:ℂ)*(Fintype.card ι:ℂ)⁻¹*(Q*f*W).trace)*hI

/-- ⟨Q, [Z, g]⟩ = -2i ⟨f, Z⟩ for g = iQf. -/
theorem coef_parity_right (Z : Matrix ι ι ℂ) :
    coef Q (Z*(Complex.I • (Q*f))-(Complex.I • (Q*f))*Z)=(-2*Complex.I)*coef f Z := by
  have hQfQ : Q*f*Q= -f := by rw [hf,neg_mul,mul_assoc,hQ,mul_one]
  have e0 : (Q*(Z*(Q*f))).trace= -(f*Z).trace := by
    rw [trace_mul_comm,show Z*(Q*f)*Q=Z*(Q*f*Q) by simp only [mul_assoc],hQfQ,mul_neg,trace_neg,
      trace_mul_comm]
  have e1 : (Q*(Z*(Complex.I • (Q*f)))).trace= -(Complex.I*(f*Z).trace) := by
    rw [mul_smul_comm,mul_smul_comm,trace_smul,smul_eq_mul,e0,mul_neg]
  have e2 : (Q*(Complex.I • (Q*f)*Z)).trace=Complex.I*(f*Z).trace := by
    rw [smul_mul_assoc,mul_smul_comm,trace_smul,smul_eq_mul,← mul_assoc,← mul_assoc,hQ,one_mul]
  rw [coef,coef,mul_sub,trace_sub,e1,e2]
  ring

/-- The partner of a reflection is a reflection. -/
theorem partner_sq (hff : f*f=1) : (Complex.I • (Q*f))*(Complex.I • (Q*f))=1 := by
  have hQfQ : Q*f*Q= -f := by rw [hf,neg_mul,mul_assoc,hQ,mul_one]
  rw [smul_mul_smul_comm,Complex.I_mul_I,show Q*f*(Q*f)=Q*f*Q*f by simp only [mul_assoc],hQfQ,
    neg_mul,hff,neg_smul,one_smul,neg_neg]

end Parity

/-- The partners of two frame vectors pair like the vectors. -/
theorem coef_partner {Q f f' : Matrix ι ι ℂ} (hQ : Q*Q=1) (hf : Q*f= -(f*Q)) :
    coef (Complex.I • (Q*f)) (Complex.I • (Q*f'))=coef f f' := by
  have hQfQ : Q*f*Q= -f := by rw [hf,neg_mul,mul_assoc,hQ,mul_one]
  rw [coef,coef,smul_mul_smul_comm,Complex.I_mul_I,trace_smul,
    show Q*f*(Q*f')=Q*f*Q*f' by simp only [mul_assoc],hQfQ,neg_mul,trace_neg,smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The partner of a Hermitian reflection anticommuting with Q is Hermitian. -/
theorem partner_isHermitian {Q f : Matrix ι ι ℂ} (hQh : Q.IsHermitian) (hfh : f.IsHermitian)
    (hf : Q*f= -(f*Q)) : (Complex.I • (Q*f)).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,conjTranspose_mul,hQh.eq,hfh.eq,show f*Q= -(Q*f) by
    rw [hf,neg_neg],smul_neg,← neg_smul]
  congr 1
  rw [Complex.star_def,Complex.conj_I,neg_neg]

section Pairing
variable {L : ℕ} {f : ℕ → Matrix ι ι ℂ} {Q : Matrix ι ι ℂ}

omit [DecidableEq ι] in
private theorem coef_combo (τ : ℕ → ℂ) (F : ℕ → Matrix ι ι ℂ) {l : ℕ} (hl : l ≤ L)
    (hF : ∀ m, m ≤ L → coef (F l) (F m)=if l=m then 1 else 0) :
    coef (F l) (∑ m ∈ range (L+1), τ m • F m)=τ l := by
  rw [coef_sum]
  rw [sum_congr rfl fun m hm => by
    rw [coef_smul,hF m (Nat.lt_succ_iff.mp (mem_range.mp hm))]]
  simp only [mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq]
  rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hl))]

private theorem coef_bracket_left (hQf : ∀ l, l ≤ L → Q*f l= -(f l*Q)) (τ : ℕ → ℂ)
    (V : Matrix ι ι ℂ) :
    coef Q ((∑ l ∈ range (L+1), τ l • f l)*V-V*(∑ l ∈ range (L+1), τ l • f l))=
      ∑ l ∈ range (L+1), τ l*((-2*Complex.I)*coef (Complex.I • (Q*f l)) V) := by
  have e : (∑ l ∈ range (L+1), τ l • f l)*V-V*(∑ l ∈ range (L+1), τ l • f l)=
      ∑ l ∈ range (L+1), τ l • (f l*V-V*f l) := by
    rw [sum_mul,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [e,coef_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [coef_smul,coef_parity_left (hQf l (Nat.lt_succ_iff.mp (mem_range.mp hl)))]

private theorem coef_bracket_right (hQ : Q*Q=1) (hQf : ∀ l, l ≤ L → Q*f l= -(f l*Q))
    (τ : ℕ → ℂ) (V : Matrix ι ι ℂ) :
    coef Q (V*(∑ l ∈ range (L+1), τ l • (Complex.I • (Q*f l)))-
        (∑ l ∈ range (L+1), τ l • (Complex.I • (Q*f l)))*V)=
      ∑ l ∈ range (L+1), τ l*((-2*Complex.I)*coef (f l) V) := by
  have e : V*(∑ l ∈ range (L+1), τ l • (Complex.I • (Q*f l)))-
      (∑ l ∈ range (L+1), τ l • (Complex.I • (Q*f l)))*V=
      ∑ l ∈ range (L+1), τ l • (V*(Complex.I • (Q*f l))-(Complex.I • (Q*f l))*V) := by
    rw [sum_mul,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [e,coef_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [coef_smul,coef_parity_right hQ (hQf l (Nat.lt_succ_iff.mp (mem_range.mp hl)))]

/-- **Pairing of the two frames.** If X = ∑ τ_l f_l + Z and Y = ∑ τ'_l g_l + W
commute, g_l = i Q f_l, then |∑_{l ≤ L} ⟨f_l, X⟩ ⟨g_l, Y⟩| ≤ (L+2) ‖Z‖ ‖W‖. -/
theorem pairing_bound [Nonempty ι] (hQ : Q*Q=1) (hQn : ‖Q‖ ≤ 1)
    (hQf : ∀ l, l ≤ L → Q*f l= -(f l*Q)) (hfn : ∀ l, l ≤ L → ‖f l‖ ≤ 1)
    (hff : ∀ l m, l ≤ L → m ≤ L → coef (f l) (f m)=if l=m then 1 else 0)
    (τ τ' : ℕ → ℂ) {X Y Z W : Matrix ι ι ℂ}
    (hX : X=∑ l ∈ range (L+1), τ l • f l+Z)
    (hY : Y=∑ l ∈ range (L+1), τ' l • (Complex.I • (Q*f l))+W) (hXY : X*Y=Y*X) :
    ‖∑ l ∈ range (L+1), coef (f l) X*coef (Complex.I • (Q*f l)) Y‖ ≤ ((L:ℝ)+2)*(‖Z‖*‖W‖) := by
  obtain ⟨T,hT⟩ : ∃ T : Matrix ι ι ℂ, T=∑ l ∈ range (L+1), τ l • f l := ⟨_,rfl⟩
  obtain ⟨T',hT'⟩ : ∃ T' : Matrix ι ι ℂ,
      T'=∑ l ∈ range (L+1), τ' l • (Complex.I • (Q*f l)) := ⟨_,rfl⟩
  rw [← hT] at hX
  rw [← hT'] at hY
  have hgg : ∀ l m, l ≤ L → m ≤ L →
      coef (Complex.I • (Q*f l)) (Complex.I • (Q*f m))=if l=m then 1 else 0 :=
    fun l m hl hm => by rw [coef_partner hQ (hQf l hl),hff l m hl hm]
  have hcX (l : ℕ) (hl : l ≤ L) : coef (f l) X=τ l+coef (f l) Z := by
    rw [hX,coef_add,hT,coef_combo τ f hl fun m hm => hff l m hl hm]
  have hcY (l : ℕ) (hl : l ≤ L) :
      coef (Complex.I • (Q*f l)) Y=τ' l+coef (Complex.I • (Q*f l)) W := by
    rw [hY,coef_add,hT',coef_combo τ' (fun m => Complex.I • (Q*f m)) hl
      fun m hm => hgg l m hl hm]
  -- the coefficient of Q in [X, Y] = 0
  have hsplit : X*Y-Y*X=(T*T'-T'*T)+(T*W-W*T)+(Z*T'-T'*Z)+(Z*W-W*Z) := by
    rw [hX,hY]
    noncomm_ring
  have h0 : coef Q (X*Y-Y*X)=0 := by rw [hXY,sub_self,coef_zero]
  rw [hsplit,coef_add,coef_add,coef_add,hT,coef_bracket_left hQf,coef_bracket_left hQf,hT',
    coef_bracket_right hQ hQf,← hT'] at h0
  have hTT : ∑ l ∈ range (L+1), τ l*((-2*Complex.I)*coef (Complex.I • (Q*f l)) T')=
      ∑ l ∈ range (L+1), τ l*((-2*Complex.I)*τ' l) := sum_congr rfl fun l hl => by
    rw [hT',coef_combo τ' (fun m => Complex.I • (Q*f m))
      (Nat.lt_succ_iff.mp (mem_range.mp hl)) fun m hm =>
        hgg l m (Nat.lt_succ_iff.mp (mem_range.mp hl)) hm]
  rw [hTT] at h0
  obtain ⟨A,hA⟩ : ∃ A : ℂ, A=∑ l ∈ range (L+1),
      (τ l*τ' l+τ l*coef (Complex.I • (Q*f l)) W+coef (f l) Z*τ' l) := ⟨_,rfl⟩
  have hA2 : (-2*Complex.I)*A+coef Q (Z*W-W*Z)=0 := by
    rw [hA,mul_sum,← h0,← sum_add_distrib,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    ring
  have hprod : ∑ l ∈ range (L+1), coef (f l) X*coef (Complex.I • (Q*f l)) Y=
      A+∑ l ∈ range (L+1), coef (f l) Z*coef (Complex.I • (Q*f l)) W := by
    rw [hA,← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [hcX l hl',hcY l hl']
    ring
  -- bounds
  have hgn (l : ℕ) (hl : l ≤ L) : ‖Complex.I • (Q*f l)‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_I,one_mul]
    exact (norm_mul_le _ _).trans (mul_le_one₀ hQn (norm_nonneg _) (hfn l hl))
  have hAn : ‖A‖ ≤ ‖Z‖*‖W‖ := by
    have e : A=-(coef Q (Z*W-W*Z))/(-2*Complex.I) := by
      have h2 : (-2*Complex.I) ≠ 0 := by
        simp [Complex.I_ne_zero]
      field_simp
      linear_combination -hA2
    have hc : ‖coef Q (Z*W-W*Z)‖ ≤ 2*(‖Z‖*‖W‖) := by
      refine (norm_coef_le _ _).trans ?_
      have h1 := (norm_sub_le (Z*W) (W*Z)).trans (add_le_add (norm_mul_le Z W) (norm_mul_le W Z))
      have h2 := mul_le_mul_of_nonneg_right hQn (norm_nonneg (Z*W-W*Z))
      nlinarith only [h1,h2,norm_nonneg (Z*W-W*Z),norm_nonneg Z,norm_nonneg W]
    rw [e,norm_div,norm_neg]
    have hn : ‖(-2*Complex.I)‖=2 := by
      rw [norm_mul,norm_neg,Complex.norm_I,mul_one]
      norm_num
    rw [hn]
    linarith only [hc]
  have hZW : ‖∑ l ∈ range (L+1), coef (f l) Z*coef (Complex.I • (Q*f l)) W‖ ≤
      ((L:ℝ)+1)*(‖Z‖*‖W‖) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ l ∈ range (L+1), ‖coef (f l) Z*coef (Complex.I • (Q*f l)) W‖ ≤ ‖Z‖*‖W‖ :=
      fun l hl => by
        have hl' := Nat.lt_succ_iff.mp (mem_range.mp hl)
        rw [norm_mul]
        have h1 := (norm_coef_le (f l) Z).trans
          (mul_le_of_le_one_left (norm_nonneg Z) (hfn l hl'))
        have h2 := (norm_coef_le (Complex.I • (Q*f l)) W).trans
          (mul_le_of_le_one_left (norm_nonneg W) (hgn l hl'))
        exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    refine (sum_le_sum hb).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [hprod]
  refine (norm_add_le _ _).trans ?_
  linarith only [hAn,hZW]

end Pairing

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
