import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SparseProbes

/-! # Letter symmetry of the error law

For two Pauli letters a ≠ b the one-qubit gate (σ_a + σ_b)/√2 is a
Hermitian unitary that exchanges σ_a and σ_b and reverses the third letter.
A product of such gates over the sites conjugates every Pauli word to a
signed word with permuted letters, so it maps the chain Hamiltonian to the
chain Hamiltonian of signed, permuted couplings. The Gaussian law of the
couplings is invariant, hence the error law of the averaged evolution
depends only on the support of the word:

  π_t(W) = π_t(W') whenever W and W' have the same support,
  π_t(W) ≤ 3^{-|supp W|}.

At every date, a prescribed unitary V is fitted with probability at most
(1 - ε²/2)^{-2} ∑_W 3^{-|supp W|} |c_W(V)|², uniformly in time. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Ring
variable {R : Type*} [Ring R] {A B C : R}

/-- Two anticommuting involutions: (A + B)² = 2. -/
theorem add_mul_self_of_anticommute (hA : A*A=1) (hB : B*B=1) (hAB : A*B= -(B*A)) :
    (A+B)*(A+B)=1+1 := by
  rw [add_mul,mul_add,mul_add,hA,hB,hAB]
  abel

/-- (A + B) A (A + B) = 2B. -/
theorem add_conj_left (hA : A*A=1) (hB : B*B=1) (hAB : A*B= -(B*A)) :
    (A+B)*A*(A+B)=B+B := by
  have h : (A+B)*A*(A+B)=A*A*A+A*A*B+B*(A*A)+B*(A*B) := by noncomm_ring
  rw [h,hA,hAB,mul_neg,←mul_assoc,hB]
  simp only [one_mul,mul_one]
  abel

/-- (A + B) C (A + B) = -2C when C anticommutes with both. -/
theorem add_conj_of_anticommute (hA : A*A=1) (hB : B*B=1) (hAB : A*B= -(B*A))
    (hCA : C*A= -(A*C)) (hCB : C*B= -(B*C)) : (A+B)*C*(A+B)= -(C+C) := by
  have h : (A+B)*C= -(C*(A+B)) := by
    rw [add_mul,mul_add,hCA,hCB]
    abel
  rw [h,neg_mul,mul_assoc,add_mul_self_of_anticommute hA hB hAB,mul_add,mul_one]
end Ring

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹:ℝ):ℂ)*(((Real.sqrt 2)⁻¹:ℝ):ℂ)=2⁻¹ := by
  rw [←Complex.ofReal_mul,←mul_inv,Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- One-qubit gate exchanging the Pauli letters a and b (identity if a = b). -/
def swapGate (a b : Fin 3) : Matrix Bool Bool ℂ :=
  if a=b then 1 else (((Real.sqrt 2)⁻¹:ℝ):ℂ) • (finiteQubitPauli a+finiteQubitPauli b)

/-- Sign of a letter under the exchange of a and b: the third letter is reversed. -/
def swapSign (a b : Fin 3) (p : Option (Fin 3)) : ℝ :=
  if a=b ∨ p=none ∨ p=some a ∨ p=some b then 1 else -1

theorem swapSign_mul_self (a b : Fin 3) (p : Option (Fin 3)) :
    swapSign a b p*swapSign a b p=1 := by
  unfold swapSign
  split_ifs <;> norm_num

/-- The exchange gate permutes the Pauli letters up to sign. -/
theorem swapGate_conj (a b : Fin 3) (p : Option (Fin 3)) :
    swapGate a b*boolPauliOption p*swapGate a b =
      ((swapSign a b p:ℝ):ℂ) • boolPauliOption (p.map (Equiv.swap a b)) := by
  by_cases hab : a=b
  · subst hab
    have hs : swapSign a a p=1 := if_pos (Or.inl rfl)
    have hm : p.map (Equiv.swap a a)=p := by
      rw [Equiv.swap_self]
      cases p <;> rfl
    rw [swapGate,if_pos rfl,hs,hm,Complex.ofReal_one,one_smul,one_mul,mul_one]
  · have hA := finiteQubitPauli_mul_self a
    have hB := finiteQubitPauli_mul_self b
    have hAB := finiteQubitPauli_mul_eq_neg_mul_of_ne hab
    have hBA := finiteQubitPauli_mul_eq_neg_mul_of_ne (Ne.symm hab)
    have hconj (X : Matrix Bool Bool ℂ) : swapGate a b*X*swapGate a b =
        (2⁻¹:ℂ) • ((finiteQubitPauli a+finiteQubitPauli b)*X*
          (finiteQubitPauli a+finiteQubitPauli b)) := by
      rw [swapGate,if_neg hab]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      rw [inv_sqrt_two_mul_self]
    have hhalf (X : Matrix Bool Bool ℂ) : (2⁻¹:ℂ) • (X+X)=X := by
      rw [←two_smul ℂ X,smul_smul]
      norm_num
    rw [hconj]
    rcases p with _|c
    · have hs : swapSign a b none=1 := if_pos (Or.inr (Or.inl rfl))
      rw [hs,show boolPauliOption none=1 from rfl,mul_one,
        add_mul_self_of_anticommute hA hB hAB,hhalf,Complex.ofReal_one,one_smul]
      rfl
    · change (2⁻¹:ℂ) • ((finiteQubitPauli a+finiteQubitPauli b)*finiteQubitPauli c*
          (finiteQubitPauli a+finiteQubitPauli b)) =
        ((swapSign a b (some c):ℝ):ℂ) • finiteQubitPauli (Equiv.swap a b c)
      by_cases hca : c=a
      · subst hca
        have hs : swapSign c b (some c)=1 := if_pos (Or.inr (Or.inr (Or.inl rfl)))
        rw [hs,add_conj_left hA hB hAB,hhalf,Equiv.swap_apply_left,Complex.ofReal_one,one_smul]
      · by_cases hcb : c=b
        · subst hcb
          have hs : swapSign a c (some c)=1 := if_pos (Or.inr (Or.inr (Or.inr rfl)))
          rw [hs,add_comm (finiteQubitPauli a),add_conj_left hB hA hBA,hhalf,
            Equiv.swap_apply_right,Complex.ofReal_one,one_smul]
        · have hs : swapSign a b (some c)= -1 := by
            refine if_neg ?_
            rintro (h|h|h|h)
            · exact hab h
            · exact Option.some_ne_none c h
            · exact hca (Option.some_injective _ h)
            · exact hcb (Option.some_injective _ h)
          rw [hs,add_conj_of_anticommute hA hB hAB
            (finiteQubitPauli_mul_eq_neg_mul_of_ne hca) (finiteQubitPauli_mul_eq_neg_mul_of_ne hcb),
            smul_neg,hhalf,Equiv.swap_apply_of_ne_of_ne hca hcb,Complex.ofReal_neg,
            Complex.ofReal_one,neg_smul,one_smul]

theorem swapGate_mul_self (a b : Fin 3) : swapGate a b*swapGate a b=1 := by
  have h := swapGate_conj a b none
  rw [show boolPauliOption none=1 from rfl,mul_one,
    show swapSign a b none=1 from if_pos (Or.inr (Or.inl rfl)),Complex.ofReal_one,one_smul] at h
  exact h

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem finiteLocalMatrix_const_one :
    finiteLocalMatrix (fun _ : S => (1:Matrix Bool Bool ℂ))=1 := by
  have h := finitePauliMatrix_mul_self (fun _ : S => (none:Option (Fin 3)))
  rw [finitePauliMatrix_eq_finiteLocalMatrix,finiteLocalMatrix_mul] at h
  have hfun : (fun _ : S => boolPauliOption none*boolPauliOption none) =
      fun _ : S => (1:Matrix Bool Bool ℂ) := funext fun _ => boolPauliOption_mul_self none
  rw [hfun] at h
  exact h

/-- Product over the sites of letter-exchanging gates. -/
def swapProduct (α β : S → Fin 3) : SpinMatrix S :=
  finiteLocalMatrix fun v => swapGate (α v) (β v)

/-- Letterwise exchange of α v and β v in a Pauli word. -/
def swapWord (α β : S → Fin 3) (W : S → Option (Fin 3)) : S → Option (Fin 3) :=
  fun v => (W v).map (Equiv.swap (α v) (β v))

/-- Sign picked up by a Pauli word under the product of exchange gates. -/
def swapWordSign (α β : S → Fin 3) (W : S → Option (Fin 3)) : ℝ :=
  ∏ v, swapSign (α v) (β v) (W v)

omit [DecidableEq S] in
theorem swapWordSign_mul_self (α β : S → Fin 3) (W : S → Option (Fin 3)) :
    swapWordSign α β W*swapWordSign α β W=1 := by
  unfold swapWordSign
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => swapSign_mul_self _ _ _

omit [DecidableEq S] in
theorem swapWordSign_eq (α β : S → Fin 3) (W : S → Option (Fin 3)) :
    swapWordSign α β W=1 ∨ swapWordSign α β W= -1 :=
  mul_self_eq_one_iff.mp (swapWordSign_mul_self α β W)

omit [DecidableEq S] in
theorem abs_swapWordSign (α β : S → Fin 3) (W : S → Option (Fin 3)) :
    |swapWordSign α β W|=1 := by
  rcases swapWordSign_eq α β W with h|h <;> rw [h] <;> norm_num

theorem swapProduct_mul_self (α β : S → Fin 3) : swapProduct α β*swapProduct α β=1 := by
  unfold swapProduct
  rw [finiteLocalMatrix_mul]
  have hfun : (fun v => swapGate (α v) (β v)*swapGate (α v) (β v)) =
      fun _ : S => (1:Matrix Bool Bool ℂ) := funext fun v => swapGate_mul_self _ _
  rw [hfun]
  exact finiteLocalMatrix_const_one

/-- The product gate maps a Pauli word to the signed word with exchanged letters. -/
theorem swapProduct_conj (α β : S → Fin 3) (W : S → Option (Fin 3)) :
    swapProduct α β*finitePauliMatrix W*swapProduct α β =
      ((swapWordSign α β W:ℝ):ℂ) • finitePauliMatrix (swapWord α β W) := by
  unfold swapProduct swapWordSign
  rw [finitePauliMatrix_eq_finiteLocalMatrix,finiteLocalMatrix_mul,finiteLocalMatrix_mul]
  have hfun : (fun v => swapGate (α v) (β v)*boolPauliOption (W v)*swapGate (α v) (β v)) =
      fun v => ((swapSign (α v) (β v) (W v):ℝ):ℂ) •
        boolPauliOption ((W v).map (Equiv.swap (α v) (β v))) :=
    funext fun v => swapGate_conj _ _ _
  rw [hfun,finiteLocalMatrix_pointwise_smul,Complex.ofReal_prod]
  rfl

/-- Pauli coefficients under conjugation by the product gate. -/
theorem pauliCoeff_swap (α β : S → Fin 3) (W : S → Option (Fin 3)) (A : SpinMatrix S) :
    pauliCoeff (swapProduct α β*A*swapProduct α β) (swapWord α β W) =
      ((swapWordSign α β W:ℝ):ℂ)*pauliCoeff A W := by
  have hG := swapProduct_mul_self α β
  have hP : finitePauliMatrix (swapWord α β W) =
      ((swapWordSign α β W:ℝ):ℂ) • (swapProduct α β*finitePauliMatrix W*swapProduct α β) := by
    rw [swapProduct_conj,smul_smul,←Complex.ofReal_mul,swapWordSign_mul_self,Complex.ofReal_one,
      one_smul]
  have hmul : swapProduct α β*finitePauliMatrix W*swapProduct α β*
      (swapProduct α β*A*swapProduct α β) =
        swapProduct α β*(finitePauliMatrix W*A)*swapProduct α β := by
    calc
      _ = swapProduct α β*finitePauliMatrix W*(swapProduct α β*swapProduct α β)*A*
          swapProduct α β := by simp only [mul_assoc]
      _ = _ := by
        rw [hG,mul_one]
        simp only [mul_assoc]
  rw [pauliCoeff_eq_trace,pauliCoeff_eq_trace,hP,Matrix.smul_mul,Matrix.trace_smul,hmul,
    Matrix.trace_mul_comm (swapProduct α β*(finitePauliMatrix W*A)) (swapProduct α β),
    ←mul_assoc,hG,one_mul,smul_eq_mul]
  ring

/-- Words with the same support as a given word. -/
def supportClass (W : S → Option (Fin 3)) : Finset (S → Option (Fin 3)) :=
  Fintype.piFinset fun v =>
    if W v=none then {none} else Finset.univ.map ⟨some,Option.some_injective _⟩

theorem mem_supportClass {W W' : S → Option (Fin 3)} :
    W' ∈ supportClass W ↔ ∀ v, W v=none ↔ W' v=none := by
  rw [supportClass,Fintype.mem_piFinset]
  refine forall_congr' fun v => ?_
  by_cases h : W v=none
  · rw [if_pos h,Finset.mem_singleton]
    exact ⟨fun h' => ⟨fun _ => h',fun _ => h⟩,fun h' => h'.mp h⟩
  · rw [if_neg h,Finset.mem_map]
    constructor
    · rintro ⟨a,-,ha⟩
      refine ⟨fun h0 => absurd h0 h,fun h0 => ?_⟩
      rw [←ha] at h0
      exact absurd h0 (Option.some_ne_none a)
    · intro hiff
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists.mp fun h0 => h (hiff.mpr h0)
      exact ⟨a,Finset.mem_univ a,ha⟩

/-- A support of k sites carries 3^k words. -/
theorem card_supportClass (W : S → Option (Fin 3)) :
    (supportClass W).card=3^(labelSupport W).card := by
  have hcard : (univ.filter fun v : S => ¬W v=none)=labelSupport W := by
    ext v
    rw [Finset.mem_filter,mem_labelSupport]
    exact ⟨fun h => h.2,fun h => ⟨Finset.mem_univ v,h⟩⟩
  have h (v : S) : (if W v=none then ({none}:Finset (Option (Fin 3))) else
      Finset.univ.map ⟨some,Option.some_injective _⟩).card=if W v=none then 1 else 3 := by
    split_ifs
    · exact Finset.card_singleton _
    · rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  rw [supportClass,Fintype.card_piFinset,Finset.prod_congr rfl fun v _ => h v,Finset.prod_ite,
    Finset.prod_const_one,one_mul,Finset.prod_const,hcard]

omit [Fintype S] [DecidableEq S] in
/-- Two words with the same support differ by a letterwise exchange. -/
theorem exists_swapWord_eq {W W' : S → Option (Fin 3)} (h : ∀ v, W v=none ↔ W' v=none) :
    ∃ α β : S → Fin 3, swapWord α β W=W' := by
  refine ⟨fun v => (W v).getD 0,fun v => (W' v).getD 0,funext fun v => ?_⟩
  change (W v).map (Equiv.swap ((W v).getD 0) ((W' v).getD 0))=W' v
  rcases hW : W v with _|a
  · rw [(h v).mp hW]
    rfl
  · rcases hW' : W' v with _|b
    · have h0 := (h v).mpr hW'
      rw [hW] at h0
      exact absurd h0 (Option.some_ne_none a)
    · change some (Equiv.swap a b a)=some b
      rw [Equiv.swap_apply_left]
end Words

variable {n : ℕ}

/-- Action of the letter exchanges on the labels of the chain terms. -/
def swapPathLabel (α β : Fin (n+2) → Fin 3) : PathLabel n → PathLabel n
  | Sum.inl sq => Sum.inl (sq.1,Equiv.swap (α sq.1) (β sq.1) sq.2)
  | Sum.inr eab => Sum.inr (eab.1,
      (Equiv.swap (α eab.1.castSucc) (β eab.1.castSucc) eab.2.1,
        Equiv.swap (α eab.1.succ) (β eab.1.succ) eab.2.2))

theorem swapPathLabel_involutive (α β : Fin (n+2) → Fin 3) :
    Function.Involutive (swapPathLabel (n:=n) α β) := by
  rintro (sq|eab)
  · simp only [swapPathLabel,Equiv.swap_apply_self]
  · simp only [swapPathLabel,Equiv.swap_apply_self]

/-- The chain terms are permuted among themselves by the letter exchanges. -/
theorem pathWord_swapPathLabel (α β : Fin (n+2) → Fin 3) (l : PathLabel n) :
    pathWord (swapPathLabel α β l)=swapWord α β (pathWord l) := by
  funext t
  rcases l with sq|eab
  · change onsiteWord sq.1 (Equiv.swap (α sq.1) (β sq.1) sq.2) t =
      (onsiteWord sq.1 sq.2 t).map (Equiv.swap (α t) (β t))
    unfold onsiteWord
    split_ifs with h
    · subst h
      rfl
    · rfl
  · change couplingWord eab.1 (Equiv.swap (α eab.1.castSucc) (β eab.1.castSucc) eab.2.1,
        Equiv.swap (α eab.1.succ) (β eab.1.succ) eab.2.2) t =
      (couplingWord eab.1 eab.2 t).map (Equiv.swap (α t) (β t))
    unfold couplingWord
    split_ifs with h1 h2
    · subst h1
      rfl
    · subst h2
      rfl
    · rfl

/-- The permutation of the chain terms as an equivalence. -/
def swapPathEquiv (α β : Fin (n+2) → Fin 3) : Equiv.Perm (PathLabel n) :=
  Function.Involutive.toPerm _ (swapPathLabel_involutive α β)

/-- Couplings of the chain conjugated by the product of exchange gates. -/
def swapCoupling (α β : Fin (n+2) → Fin 3) (x : PathLabel n → ℝ) : PathLabel n → ℝ :=
  fun l => swapWordSign α β (pathWord (swapPathLabel α β l))*x (swapPathLabel α β l)

/-- Letter exchanges map the chain Hamiltonian to a chain Hamiltonian. -/
theorem swap_pathHamiltonian (α β : Fin (n+2) → Fin 3) (x : PathLabel n → ℝ) :
    swapProduct α β*pathHamiltonian (WithLp.toLp 2 x)*swapProduct α β =
      pathHamiltonian (WithLp.toLp 2 (swapCoupling α β x)) := by
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,Finset.mul_sum,Finset.sum_mul]
  have key (l : PathLabel n) :
      swapProduct α β*(((x l:ℝ):ℂ) • finitePauliMatrix (pathWord l))*swapProduct α β =
        ((swapCoupling α β x (swapPathLabel α β l):ℝ):ℂ) •
          finitePauliMatrix (pathWord (swapPathLabel α β l)) := by
    have hs : swapCoupling α β x (swapPathLabel α β l) =
        swapWordSign α β (pathWord l)*x l := by
      unfold swapCoupling
      rw [swapPathLabel_involutive α β l]
    rw [Matrix.mul_smul,Matrix.smul_mul,swapProduct_conj,smul_smul,pathWord_swapPathLabel,hs,
      Complex.ofReal_mul,mul_comm]
  exact (Finset.sum_congr rfl fun l _ => key l).trans
    (Equiv.sum_comp (swapPathEquiv α β) fun l =>
      ((swapCoupling α β x l:ℝ):ℂ) • finitePauliMatrix (pathWord l))

theorem swap_chainEvolution (α β : Fin (n+2) → Fin 3) (x : PathLabel n → ℝ) (t : ℝ) :
    swapProduct α β*chainEvolution x t*swapProduct α β=chainEvolution (swapCoupling α β x) t := by
  have hsq := swapProduct_mul_self α β
  have hinv : (swapProduct α β)⁻¹=swapProduct α β := Matrix.inv_eq_right_inv hsq
  have hunit : IsUnit (swapProduct α β) := ⟨⟨_,_,hsq,hsq⟩,rfl⟩
  have h := unitaryEvolution_conj (swapProduct α β) (pathHamiltonian (WithLp.toLp 2 x)) hunit t
  rw [hinv,swap_pathHamiltonian] at h
  exact h.symm

/-- Coefficients of the evolution of the conjugated chain. -/
theorem pauliCoeff_swapCoupling (α β : Fin (n+2) → Fin 3) (W : Fin (n+2) → Option (Fin 3))
    (x : PathLabel n → ℝ) (t : ℝ) :
    pauliCoeff (chainEvolution (swapCoupling α β x) t) (swapWord α β W) =
      ((swapWordSign α β W:ℝ):ℂ)*pauliCoeff (chainEvolution x t) W := by
  rw [←swap_chainEvolution,pauliCoeff_swap]

/-- The Gaussian law of the couplings is invariant under the letter exchanges. -/
theorem measurePreserving_swapCoupling (α β : Fin (n+2) → Fin 3) :
    MeasurePreserving (swapCoupling (n:=n) α β) (couplingLaw n) (couplingLaw n) :=
  measurePreserving_signedPerm (swapPathEquiv α β)
    (ε:=fun l => swapWordSign α β (pathWord (swapPathLabel α β l)))
    (fun _ => swapWordSign_eq α β _) 1

theorem integral_swapCoupling (α β : Fin (n+2) → Fin 3) {f : (PathLabel n → ℝ) → ℝ}
    (hf : Continuous f) :
    ∫ x, f (swapCoupling α β x) ∂couplingLaw n=∫ x, f x ∂couplingLaw n := by
  have hmp := measurePreserving_swapCoupling (n:=n) α β
  have h := integral_map (μ:=couplingLaw n) hmp.measurable.aemeasurable (f:=f)
    hf.aestronglyMeasurable
  rw [hmp.map_eq] at h
  exact h.symm

/-- The error law is invariant under letterwise exchanges. -/
theorem errorLaw_swapWord (α β : Fin (n+2) → Fin 3) (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    errorLaw n t (swapWord α β W)=errorLaw n t W := by
  unfold errorLaw
  have hc : Continuous fun x : PathLabel n → ℝ =>
      ‖pauliCoeff (chainEvolution x t) (swapWord α β W)‖^2 :=
    (continuous_pauliCoeff_chain t _).norm.pow 2
  rw [←integral_swapCoupling α β hc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ‖pauliCoeff (chainEvolution (swapCoupling α β x) t) (swapWord α β W)‖^2=_
  rw [pauliCoeff_swapCoupling,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_swapWordSign,one_mul]

/-- **The error law depends only on the support of the word.** -/
theorem errorLaw_eq_of_support (t : ℝ) {W W' : Fin (n+2) → Option (Fin 3)}
    (h : ∀ v, W v=none ↔ W' v=none) : errorLaw n t W=errorLaw n t W' := by
  obtain ⟨α,β,hsw⟩ := exists_swapWord_eq h
  rw [←hsw,errorLaw_swapWord]

/-- A word of k letters has error weight at most 3^{-k}, at every date. -/
theorem three_pow_mul_errorLaw_le (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    (3:ℝ)^(labelSupport W).card*errorLaw n t W ≤ 1 := by
  have hsum : ∑ W' ∈ supportClass W, errorLaw n t W'=(3:ℝ)^(labelSupport W).card*errorLaw n t W := by
    rw [Finset.sum_congr rfl fun W' hW' => (errorLaw_eq_of_support t (mem_supportClass.mp hW')).symm,
      Finset.sum_const,card_supportClass,nsmul_eq_mul]
    push_cast
    rfl
  rw [←hsum,←sum_errorLaw (n:=n) t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W' _ _ =>
    errorLaw_nonneg t W'

theorem errorLaw_le_pow (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    errorLaw n t W ≤ (1/3:ℝ)^(labelSupport W).card :=
  ((le_div_iff₀' (by positivity)).mpr (three_pow_mul_errorLaw_le t W)).trans_eq
    (_root_.one_div_pow _ _).symm

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- Fit probability of a prescribed unitary against its Pauli weights under the error law. -/
theorem gaussian_fit_probability_le_sum (n : ℕ) (t : ℝ) {V : SpinMatrix (Fin (n+2))}
    (hV : V ∈ unitary (SpinMatrix (Fin (n+2)))) {ε : ℝ} (hε : ε^2<2) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ≤
      ∑ W, errorLaw n t W*‖pauliCoeff V W‖^2 := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hc := continuous_coeffOverlap (n:=n) t V
  have hmeas : MeasurableSet
      {x : PathLabel n → ℝ | (1-ε^2/2)^2 ≤ ‖coeffOverlap (chainEvolution x t) V‖^2} :=
    measurableSet_le measurable_const (hc.norm.pow 2).measurable
  have hsub : {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ⊆
      prefixCoupling n ⁻¹'
        {x | (1-ε^2/2)^2 ≤ ‖coeffOverlap (chainEvolution x t) V‖^2} := by
    rintro ω ⟨z,hz,hfit⟩
    have h := le_norm_coeffOverlap (chainEvolution_mem_unitary (prefixCoupling n ω) t) hV hz
      (show ‖chainEvolution (prefixCoupling n ω) t-z • V‖ ≤ ε from hfit)
    exact pow_le_pow_left₀ hκ.le h 2
  have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
  rw [real_preimage_prefixCoupling hmeas] at hmono
  have hint : Integrable (fun x => ‖coeffOverlap (chainEvolution x t) V‖^2) (couplingLaw n) := by
    refine Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable
      ((Fintype.card (Fin (n+2) → Option (Fin 3)):ℝ)^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_coeffOverlap_le (chainEvolution_mem_unitary x t) hV) 2
  refine (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint _).trans ?_
  rw [integral_normSq_coeffOverlap]

/-- **Uniformly in time**, a prescribed unitary is fitted with probability
at most its own sparse-probe return at p = 1/6, i.e. ∑_W 3^{-|W|} |c_W(V)|². -/
theorem gaussian_fit_probability_le_sparseReturn (n : ℕ) (t : ℝ) {V : SpinMatrix (Fin (n+2))}
    (hV : V ∈ unitary (SpinMatrix (Fin (n+2)))) {ε : ℝ} (hε : ε^2<2) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ≤
      sparseReturn (1/6) V := by
  refine (gaussian_fit_probability_le_sum n t hV hε).trans ?_
  rw [sparseReturn_eq]
  refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (1-4*(1/6):ℝ)=1/3 by norm_num]
  exact errorLaw_le_pow t W

/-- A target with Pauli mass δ on words of at most m letters is fitted with
probability at most (δ + 3^{-(m+1)})/(1 - ε²/2)², at every date. -/
theorem gaussian_fit_probability_le_sizeMass (n : ℕ) (t : ℝ) {V : SpinMatrix (Fin (n+2))}
    (hV : V ∈ unitary (SpinMatrix (Fin (n+2)))) {ε : ℝ} (hε : ε^2<2) (m : ℕ) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ≤
      sizeMass m V+(1/3:ℝ)^(m+1) := by
  refine (gaussian_fit_probability_le_sum n t hV hε).trans ?_
  have hterm (W : Fin (n+2) → Option (Fin 3)) : errorLaw n t W*‖pauliCoeff V W‖^2 ≤
      (if (labelSupport W).card ≤ m then ‖pauliCoeff V W‖^2 else 0)+
        (1/3:ℝ)^(m+1)*‖pauliCoeff V W‖^2 := by
    have hsq : 0 ≤ ‖pauliCoeff V W‖^2 := by positivity
    have hpow := errorLaw_le_pow t W
    by_cases h : (labelSupport W).card ≤ m
    · rw [if_pos h]
      have h1 : errorLaw n t W ≤ 1 := hpow.trans (pow_le_one₀ (by norm_num) (by norm_num))
      nlinarith only [mul_le_mul_of_nonneg_right h1 hsq,
        mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) (m+1)) hsq]
    · rw [if_neg h,zero_add]
      refine mul_le_mul_of_nonneg_right (hpow.trans ?_) hsq
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (sum_le_sum fun W _ => hterm W).trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_normSq_pauliCoeff_unitary hV,mul_one,
    ←Finset.sum_filter]
  rfl

#print axioms errorLaw_eq_of_support
#print axioms three_pow_mul_errorLaw_le
#print axioms gaussian_fit_probability_le_sparseReturn
#print axioms gaussian_fit_probability_le_sizeMass
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
