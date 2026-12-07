import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SubsystemParseval

/-! # Arbitrary targets on the whole orbit

For a Hermitian H with eigenvectors v_j and any matrix T,

  sup_t |⟨T, U_t⟩|² ≤ 2^{-N} ∑_j |⟨v_j, T v_j⟩|².

Averaging T over conjugation by all Pauli words removes the cross terms
between different words of T. Averaging over one letter exchange per site
spreads each word uniformly over its support class, where the subsystem
Parseval bound applies. Both conjugations preserve the law of the Gaussian
chain, so

  E sup_{t ∈ ℝ} |⟨T, U_t⟩|² ≤ ∑_W (2/3)^{|W|} |c_W(T)|²,

and a unitary T is met at some time, up to a phase and within ε < √2, with
probability at most this sum over (1 - ε²/2)². -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Spectral
variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem card_config : (Fintype.card (S → Bool):ℝ)=(2:ℝ)^Fintype.card S := by
  rw [Fintype.card_fun,Fintype.card_bool]
  push_cast
  rfl

/-- Diagonal entry of a Pauli word in the eigenbasis of a Hermitian matrix. -/
def diagEntry {H : SpinMatrix S} (hH : H.IsHermitian) (W : S → Option (Fin 3))
    (j : S → Bool) : ℂ :=
  (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
    (hH.eigenvectorUnitary : SpinMatrix S)) j j

/-- Conjugate diagonal entry of a target in the eigenbasis, through its Pauli coefficients. -/
def targetDiag {H : SpinMatrix S} (hH : H.IsHermitian) (T : SpinMatrix S) (j : S → Bool) : ℂ :=
  ∑ W, conj (pauliCoeff T W)*diagEntry hH W j

/-- Diagonal weight of a target in the eigenbasis. -/
def targetWeight {H : SpinMatrix S} (hH : H.IsHermitian) (T : SpinMatrix S) : ℝ :=
  ((2:ℝ)^Fintype.card S)⁻¹*∑ j, ‖targetDiag hH T j‖^2

/-- Overlap of the evolution with a target, in the eigenbasis. -/
theorem coeffOverlap_evolution {H : SpinMatrix S} (hH : H.IsHermitian) (t : ℝ)
    (T : SpinMatrix S) :
    coeffOverlap (unitaryEvolution H t) T=((2:ℂ)^Fintype.card S)⁻¹*
      ∑ j, targetDiag hH T j*Complex.exp (-(Complex.I*(t*hH.eigenvalues j))) := by
  have h (W : S → Option (Fin 3)) : pauliCoeff (unitaryEvolution H t) W =
      ((2:ℂ)^Fintype.card S)⁻¹*
        ∑ j, diagEntry hH W j*Complex.exp (-(Complex.I*(t*hH.eigenvalues j))) :=
    pauliCoeff_evolution hH t W
  unfold coeffOverlap targetDiag
  simp only [h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun W _ => by ring

/-- At every time the squared overlap with a target is at most its diagonal weight. -/
theorem normSq_coeffOverlap_evolution_le {H : SpinMatrix S} (hH : H.IsHermitian) (t : ℝ)
    (T : SpinMatrix S) :
    ‖coeffOverlap (unitaryEvolution H t) T‖^2 ≤ targetWeight hH T := by
  unfold targetWeight
  have hc : ‖((2:ℂ)^Fintype.card S)⁻¹‖=((2:ℝ)^Fintype.card S)⁻¹ := by
    rw [norm_inv,norm_pow,Complex.norm_ofNat]
  have hphase (j : S → Bool) : ‖Complex.exp (-(Complex.I*(t*hH.eigenvalues j)))‖=1 := by
    have h : -(Complex.I*((t:ℂ)*(hH.eigenvalues j:ℂ)))=((-(t*hH.eigenvalues j):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [h,Complex.norm_exp_ofReal_mul_I]
  have hsum : ‖∑ j, targetDiag hH T j*Complex.exp (-(Complex.I*(t*hH.eigenvalues j)))‖ ≤
      ∑ j, ‖targetDiag hH T j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul,hphase,mul_one]
  have hcs : (∑ j, ‖targetDiag hH T j‖)^2 ≤ (2:ℝ)^Fintype.card S*∑ j, ‖targetDiag hH T j‖^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s:=(univ:Finset (S → Bool)))
      (f:=fun j => ‖targetDiag hH T j‖)
    rwa [Finset.card_univ,card_config] at h
  have hpos : (0:ℝ)<(2:ℝ)^Fintype.card S := by positivity
  rw [coeffOverlap_evolution hH t T,norm_mul,mul_pow,hc]
  calc
    _ ≤ (((2:ℝ)^Fintype.card S)⁻¹)^2*(∑ j, ‖targetDiag hH T j‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
    _ ≤ (((2:ℝ)^Fintype.card S)⁻¹)^2*((2:ℝ)^Fintype.card S*∑ j, ‖targetDiag hH T j‖^2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by
      field_simp

/-- The overlap of a unitary with any matrix is bounded by the coefficients of the matrix. -/
theorem norm_coeffOverlap_le_sum {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S))
    (T : SpinMatrix S) : ‖coeffOverlap U T‖ ≤ ∑ W, ‖pauliCoeff T W‖ := by
  unfold coeffOverlap
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun W _ => ?_)
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_right (norm_pauliCoeff_le_one hU W) (norm_nonneg _)).trans_eq
    (one_mul _)

omit [Fintype S] [DecidableEq S] in
theorem swapWord_involutive (α β : S → Fin 3) : Function.Involutive (swapWord α β) := by
  intro W
  funext v
  change ((W v).map (Equiv.swap (α v) (β v))).map (Equiv.swap (α v) (β v))=W v
  cases W v with
  | none => rfl
  | some a => exact congrArg some (Equiv.swap_apply_self _ _ a)

/-- At each site, exchange the two letters other than γ v. -/
def turnWord (γ : S → Fin 3) (W : S → Option (Fin 3)) : S → Option (Fin 3) :=
  swapWord (fun v => γ v+1) (fun v => γ v+2) W

/-- The three exchanges send a given letter to each letter exactly once. -/
theorem turn_card (a b : Fin 3) :
    (univ.filter fun c : Fin 3 => Equiv.swap (c+1) (c+2) a=b).card=1 := by
  revert a b
  decide

/-- Number of letter exchanges carrying a word to a given word of its support class. -/
theorem card_turn_fiber {W W' : S → Option (Fin 3)} (hW' : W' ∈ supportClass W) :
    (univ.filter fun γ : S → Fin 3 => turnWord γ W=W').card =
      3^(univ.filter fun v => W v=none).card := by
  have hset : (univ.filter fun γ : S → Fin 3 => turnWord γ W=W') =
      Fintype.piFinset fun v => univ.filter fun c : Fin 3 =>
        (W v).map (Equiv.swap (c+1) (c+2))=W' v := by
    ext γ
    rw [Finset.mem_filter,Fintype.mem_piFinset]
    simp only [Finset.mem_univ,true_and,Finset.mem_filter]
    exact funext_iff
  have hfac (v : S) : (univ.filter fun c : Fin 3 =>
      (W v).map (Equiv.swap (c+1) (c+2))=W' v).card=if W v=none then 3 else 1 := by
    have hv := mem_supportClass.mp hW' v
    rcases hWv : W v with _|a <;> rcases hW'v : W' v with _|b
    · simp
    · exact absurd (hv.mp hWv) (by rw [hW'v]; exact Option.some_ne_none b)
    · exact absurd (hv.mpr hW'v) (by rw [hWv]; exact Option.some_ne_none a)
    · rw [if_neg (Option.some_ne_none a)]
      convert turn_card a b using 3
      exact Option.some_inj
  rw [hset,Fintype.card_piFinset,Finset.prod_congr rfl fun v _ => hfac v,Finset.prod_ite,
    Finset.prod_const,Finset.prod_const_one,mul_one]

/-- Turning the letters spreads a word uniformly over its support class. -/
theorem sum_turnWord (W : S → Option (Fin 3)) (f : (S → Option (Fin 3)) → ℝ) :
    ∑ γ : S → Fin 3, f (turnWord γ W) =
      (3:ℝ)^(univ.filter fun v => W v=none).card*∑ W' ∈ supportClass W, f W' := by
  have hmaps : ∀ γ ∈ (univ : Finset (S → Fin 3)), turnWord γ W ∈ supportClass W := by
    intro γ _
    refine mem_supportClass.mpr fun v => ?_
    change W v=none ↔ (W v).map (Equiv.swap (γ v+1) (γ v+2))=none
    cases W v <;> simp
  rw [←Finset.sum_fiberwise_of_maps_to hmaps,Finset.mul_sum]
  refine Finset.sum_congr rfl fun W' hW' => ?_
  rw [Finset.sum_congr rfl fun γ hγ => congrArg f (Finset.mem_filter.mp hγ).2,
    Finset.sum_const,nsmul_eq_mul]
  congr 1
  exact_mod_cast card_turn_fiber hW'

/-- A target conjugated by a Pauli word, then by one letter exchange per site. -/
def conjTarget (Q : S → Option (Fin 3)) (γ : S → Fin 3) (T : SpinMatrix S) : SpinMatrix S :=
  swapProduct (fun v => γ v+1) (fun v => γ v+2)*(finitePauliMatrix Q*T*finitePauliMatrix Q)*
    swapProduct (fun v => γ v+1) (fun v => γ v+2)

theorem pauliCoeff_conjTarget (Q : S → Option (Fin 3)) (γ : S → Fin 3) (T : SpinMatrix S)
    (W : S → Option (Fin 3)) :
    pauliCoeff (conjTarget Q γ T) (turnWord γ W) =
      ((swapWordSign (fun v => γ v+1) (fun v => γ v+2) W:ℝ):ℂ)*
        (finitePauliConjugationSign Q W*pauliCoeff T W) := by
  unfold conjTarget turnWord
  rw [pauliCoeff_swap,pauliCoeff_conj]

/-- Diagonal entries of a conjugated target: each word of the target keeps
its coefficient up to signs and is read on the turned word. -/
theorem targetDiag_conjTarget {H : SpinMatrix S} (hH : H.IsHermitian)
    (Q : S → Option (Fin 3)) (γ : S → Fin 3) (T : SpinMatrix S) (j : S → Bool) :
    targetDiag hH (conjTarget Q γ T) j=∑ W, finitePauliConjugationSign Q W*
      (((swapWordSign (fun v => γ v+1) (fun v => γ v+2) W:ℝ):ℂ)*conj (pauliCoeff T W)*
        diagEntry hH (turnWord γ W) j) := by
  unfold targetDiag
  rw [←Equiv.sum_comp (Function.Involutive.toPerm _
    (swapWord_involutive (fun v => γ v+1) (fun v => γ v+2)))
    fun W => conj (pauliCoeff (conjTarget Q γ T) W)*diagEntry hH W j]
  refine Finset.sum_congr rfl fun W _ => ?_
  change conj (pauliCoeff (conjTarget Q γ T) (turnWord γ W))*diagEntry hH (turnWord γ W) j=_
  have hconj : conj (finitePauliConjugationSign Q W)=finitePauliConjugationSign Q W := by
    rcases conjugationSign_eq Q W with h|h <;> rw [h] <;> simp
  rw [pauliCoeff_conjTarget,map_mul,map_mul,Complex.conj_ofReal,hconj]
  ring
end Spectral

variable {n : ℕ}

/-- Orthogonality of the conjugation signs over the Pauli words. -/
theorem sum_normSq_sign_combination (u : (Fin (n+2) → Option (Fin 3)) → ℂ) :
    ∑ Q : Fin (n+2) → Option (Fin 3), ‖∑ W, finitePauliConjugationSign Q W*u W‖^2 =
      (4:ℝ)^(n+2)*∑ W, ‖u W‖^2 := by
  have horth (W W' : Fin (n+2) → Option (Fin 3)) :
      ∑ Q : Fin (n+2) → Option (Fin 3),
        finitePauliConjugationSign Q W*finitePauliConjugationSign Q W' =
        if W=W' then (4:ℂ)^(n+2) else 0 := by
    have h := congrArg (fun r : ℝ => (r:ℂ)) (sum_sign_re_mul W W')
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,conjugationSign_ofReal_re] at h
    rw [h]
    split_ifs <;> simp
  have hconj (Q W : Fin (n+2) → Option (Fin 3)) :
      conj (finitePauliConjugationSign Q W)=finitePauliConjugationSign Q W := by
    rcases conjugationSign_eq Q W with h|h <;> rw [h] <;> simp
  have hpt (z : ℂ) : ((‖z‖^2:ℝ):ℂ)=z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [hpt,map_sum,map_mul,hconj]
  calc
    ∑ Q : Fin (n+2) → Option (Fin 3), (∑ W, finitePauliConjugationSign Q W*u W)*
        (∑ W', finitePauliConjugationSign Q W'*conj (u W')) =
      ∑ W, ∑ W', (u W*conj (u W'))*∑ Q : Fin (n+2) → Option (Fin 3),
        finitePauliConjugationSign Q W*finitePauliConjugationSign Q W' := by
      rw [Finset.sum_congr rfl fun Q _ => Finset.sum_mul_sum _ _ _ _,Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W' _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q _ => by ring
    _ = _ := by
      simp only [horth,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      push_cast
      ring

/-- Averaging over the Pauli conjugations removes the cross terms. -/
theorem sum_normSq_targetDiag_conjTarget {H : SpinMatrix (Fin (n+2))} (hH : H.IsHermitian)
    (γ : Fin (n+2) → Fin 3) (T : SpinMatrix (Fin (n+2))) (j : Fin (n+2) → Bool) :
    ∑ Q : Fin (n+2) → Option (Fin 3), ‖targetDiag hH (conjTarget Q γ T) j‖^2 =
      (4:ℝ)^(n+2)*∑ W, ‖pauliCoeff T W‖^2*‖diagEntry hH (turnWord γ W) j‖^2 := by
  calc
    _ = ∑ Q : Fin (n+2) → Option (Fin 3), ‖∑ W, finitePauliConjugationSign Q W*
        (((swapWordSign (fun v => γ v+1) (fun v => γ v+2) W:ℝ):ℂ)*conj (pauliCoeff T W)*
          diagEntry hH (turnWord γ W) j)‖^2 :=
      Finset.sum_congr rfl fun Q _ => by rw [targetDiag_conjTarget]
    _ = (4:ℝ)^(n+2)*∑ W, ‖((swapWordSign (fun v => γ v+1) (fun v => γ v+2) W:ℝ):ℂ)*
        conj (pauliCoeff T W)*diagEntry hH (turnWord γ W) j‖^2 :=
      sum_normSq_sign_combination _
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_swapWordSign,one_mul,
        RCLike.norm_conj,mul_pow]

/-- **Averaged diagonal weight in one eigenvector.** Over all Pauli
conjugations and letter exchanges, a word of the target of size k carries
at most (2/3)^k of its own weight. -/
theorem sum_sum_normSq_targetDiag_le {H : SpinMatrix (Fin (n+2))} (hH : H.IsHermitian)
    (T : SpinMatrix (Fin (n+2))) (j : Fin (n+2) → Bool) :
    ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
      ‖targetDiag hH (conjTarget Q γ T) j‖^2 ≤
      (4:ℝ)^(n+2)*((3:ℝ)^(n+2)*
        ∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2) := by
  simp only [sum_normSq_targetDiag_conjTarget]
  rw [←Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun W _ => ?_
  rw [←Finset.mul_sum,
    show ∑ γ : Fin (n+2) → Fin 3, ‖diagEntry hH (turnWord γ W) j‖^2=_ from
      sum_turnWord W fun W' => ‖diagEntry hH W' j‖^2]
  have hcls : ∑ W' ∈ supportClass W, ‖diagEntry hH W' j‖^2 ≤ (2:ℝ)^(labelSupport W).card :=
    sum_supportClass_normSq_diag_le hH W j
  have hcard : (univ.filter fun v : Fin (n+2) => W v=none).card+(labelSupport W).card=n+2 := by
    have h := Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin (n+2))))
      (fun v => W v=none)
    rw [Finset.card_univ,Fintype.card_fin] at h
    exact h
  have h3 : (3:ℝ)^(n+2)=(3:ℝ)^(univ.filter fun v : Fin (n+2) => W v=none).card*
      (3:ℝ)^(labelSupport W).card := by
    rw [←pow_add,hcard]
  have h23 : (2/3:ℝ)^(labelSupport W).card*(3:ℝ)^(labelSupport W).card =
      (2:ℝ)^(labelSupport W).card := by
    rw [←mul_pow]
    norm_num
  calc
    _ ≤ ‖pauliCoeff T W‖^2*((3:ℝ)^(univ.filter fun v : Fin (n+2) => W v=none).card*
        (2:ℝ)^(labelSupport W).card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcls (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [h3,←h23]
      ring

/-- Averaged diagonal weight of a target over Pauli conjugations and letter exchanges. -/
theorem sum_sum_targetWeight_le {H : SpinMatrix (Fin (n+2))} (hH : H.IsHermitian)
    (T : SpinMatrix (Fin (n+2))) :
    ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
      targetWeight hH (conjTarget Q γ T) ≤
      (4:ℝ)^(n+2)*((3:ℝ)^(n+2)*
        ∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2) := by
  unfold targetWeight
  have hpos : (0:ℝ)<(2:ℝ)^Fintype.card (Fin (n+2)) := by positivity
  have hswap : ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
      ((2:ℝ)^Fintype.card (Fin (n+2)))⁻¹*∑ j, ‖targetDiag hH (conjTarget Q γ T) j‖^2 =
      ((2:ℝ)^Fintype.card (Fin (n+2)))⁻¹*∑ j, ∑ γ : Fin (n+2) → Fin 3,
        ∑ Q : Fin (n+2) → Option (Fin 3), ‖targetDiag hH (conjTarget Q γ T) j‖^2 := by
    simp only [←Finset.mul_sum]
    congr 1
    calc
      _ = ∑ γ : Fin (n+2) → Fin 3, ∑ j, ∑ Q : Fin (n+2) → Option (Fin 3),
          ‖targetDiag hH (conjTarget Q γ T) j‖^2 :=
        Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  calc
    _ ≤ ((2:ℝ)^Fintype.card (Fin (n+2)))⁻¹*∑ _j : Fin (n+2) → Bool,
        (4:ℝ)^(n+2)*((3:ℝ)^(n+2)*∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => sum_sum_normSq_targetDiag_le hH T j)
        (inv_nonneg.mpr hpos.le)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_config,←mul_assoc,
        inv_mul_cancel₀ hpos.ne',one_mul]

/-- Largest squared overlap of the chain evolution with a target over all times. -/
def allTimeOverlap (n : ℕ) (T : SpinMatrix (Fin (n+2))) (x : PathLabel n → ℝ) : ℝ :=
  ⨆ t : ℝ, ‖coeffOverlap (chainEvolution x t) T‖^2

theorem normSq_coeffOverlap_chain_le (T : SpinMatrix (Fin (n+2))) (x : PathLabel n → ℝ) (t : ℝ) :
    ‖coeffOverlap (chainEvolution x t) T‖^2 ≤ (∑ W, ‖pauliCoeff T W‖)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_coeffOverlap_le_sum (chainEvolution_mem_unitary x t) T) 2

theorem bddAbove_allTimeOverlap (T : SpinMatrix (Fin (n+2))) (x : PathLabel n → ℝ) :
    BddAbove (Set.range fun t : ℝ => ‖coeffOverlap (chainEvolution x t) T‖^2) := by
  refine ⟨(∑ W, ‖pauliCoeff T W‖)^2,?_⟩
  rintro _ ⟨t,rfl⟩
  exact normSq_coeffOverlap_chain_le T x t

theorem le_allTimeOverlap (T : SpinMatrix (Fin (n+2))) (x : PathLabel n → ℝ) (t : ℝ) :
    ‖coeffOverlap (chainEvolution x t) T‖^2 ≤ allTimeOverlap n T x :=
  le_ciSup (bddAbove_allTimeOverlap T x) t

theorem allTimeOverlap_nonneg (T : SpinMatrix (Fin (n+2))) (x : PathLabel n → ℝ) :
    0 ≤ allTimeOverlap n T x :=
  (sq_nonneg _).trans (le_allTimeOverlap T x 0)

theorem measurable_allTimeOverlap (T : SpinMatrix (Fin (n+2))) :
    Measurable (allTimeOverlap n T) :=
  (lowerSemicontinuous_ciSup (bddAbove_allTimeOverlap T) fun t =>
    ((continuous_coeffOverlap t T).norm.pow 2).lowerSemicontinuous).measurable

theorem integrable_allTimeOverlap (T : SpinMatrix (Fin (n+2))) :
    Integrable (allTimeOverlap n T) (couplingLaw n) := by
  refine Integrable.of_bound (measurable_allTimeOverlap T).aestronglyMeasurable
    ((∑ W, ‖pauliCoeff T W‖)^2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (allTimeOverlap_nonneg T x)]
  exact ciSup_le fun t => normSq_coeffOverlap_chain_le T x t

/-- A Pauli conjugation of the chain and of the target leaves the overlap unchanged. -/
theorem coeffOverlap_flip (Q : Fin (n+2) → Option (Fin 3)) (T : SpinMatrix (Fin (n+2)))
    (x : PathLabel n → ℝ) (t : ℝ) :
    coeffOverlap (chainEvolution (flipCoupling Q x) t)
      (finitePauliMatrix Q*T*finitePauliMatrix Q)=coeffOverlap (chainEvolution x t) T := by
  unfold coeffOverlap
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [pauliCoeff_flipCoupling,pauliCoeff_conj,map_mul]
  rcases conjugationSign_eq Q W with h|h <;> rw [h] <;> simp

/-- A letter exchange of the chain and of the target leaves the overlap unchanged. -/
theorem coeffOverlap_swap (α β : Fin (n+2) → Fin 3) (T : SpinMatrix (Fin (n+2)))
    (x : PathLabel n → ℝ) (t : ℝ) :
    coeffOverlap (chainEvolution (swapCoupling α β x) t)
      (swapProduct α β*T*swapProduct α β)=coeffOverlap (chainEvolution x t) T := by
  unfold coeffOverlap
  rw [←Equiv.sum_comp (Function.Involutive.toPerm _ (swapWord_involutive α β))
    fun W => pauliCoeff (chainEvolution (swapCoupling α β x) t) W*
      conj (pauliCoeff (swapProduct α β*T*swapProduct α β) W)]
  refine Finset.sum_congr rfl fun W _ => ?_
  change pauliCoeff (chainEvolution (swapCoupling α β x) t) (swapWord α β W)*
    conj (pauliCoeff (swapProduct α β*T*swapProduct α β) (swapWord α β W))=_
  have hs : ((swapWordSign α β W:ℝ):ℂ)*((swapWordSign α β W:ℝ):ℂ)=1 := by
    rw [←Complex.ofReal_mul,swapWordSign_mul_self,Complex.ofReal_one]
  rw [pauliCoeff_swapCoupling,pauliCoeff_swap,map_mul,Complex.conj_ofReal]
  calc
    _ = ((swapWordSign α β W:ℝ):ℂ)*((swapWordSign α β W:ℝ):ℂ)*
        (pauliCoeff (chainEvolution x t) W*conj (pauliCoeff T W)) := by ring
    _ = _ := by rw [hs,one_mul]

theorem integral_allTimeOverlap_flip (Q : Fin (n+2) → Option (Fin 3))
    (T : SpinMatrix (Fin (n+2))) :
    ∫ x, allTimeOverlap n (finitePauliMatrix Q*T*finitePauliMatrix Q) x ∂couplingLaw n =
      ∫ x, allTimeOverlap n T x ∂couplingLaw n := by
  rw [←integral_flipCoupling Q fun x =>
    allTimeOverlap n (finitePauliMatrix Q*T*finitePauliMatrix Q) x]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change allTimeOverlap n (finitePauliMatrix Q*T*finitePauliMatrix Q) (flipCoupling Q x) =
    allTimeOverlap n T x
  unfold allTimeOverlap
  exact congrArg _ (funext fun t => by rw [coeffOverlap_flip])

theorem integral_allTimeOverlap_swap (α β : Fin (n+2) → Fin 3) (T : SpinMatrix (Fin (n+2))) :
    ∫ x, allTimeOverlap n (swapProduct α β*T*swapProduct α β) x ∂couplingLaw n =
      ∫ x, allTimeOverlap n T x ∂couplingLaw n := by
  have hmp := measurePreserving_swapCoupling (n:=n) α β
  have hmap := integral_map (μ:=couplingLaw n) hmp.measurable.aemeasurable
    (f:=allTimeOverlap n (swapProduct α β*T*swapProduct α β))
    (measurable_allTimeOverlap _).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change allTimeOverlap n (swapProduct α β*T*swapProduct α β) (swapCoupling α β x) =
    allTimeOverlap n T x
  unfold allTimeOverlap
  exact congrArg _ (funext fun t => by rw [coeffOverlap_swap])

/-- The mean all-time overlap is the same for every conjugated target. -/
theorem integral_allTimeOverlap_conjTarget (Q : Fin (n+2) → Option (Fin 3))
    (γ : Fin (n+2) → Fin 3) (T : SpinMatrix (Fin (n+2))) :
    ∫ x, allTimeOverlap n (conjTarget Q γ T) x ∂couplingLaw n =
      ∫ x, allTimeOverlap n T x ∂couplingLaw n :=
  (integral_allTimeOverlap_swap _ _ _).trans (integral_allTimeOverlap_flip Q T)

/-- **Mean all-time overlap with an arbitrary target.**
E sup_t |⟨T, U_t⟩|² ≤ ∑_W (2/3)^{|W|} |c_W(T)|². -/
theorem integral_allTimeOverlap_le (T : SpinMatrix (Fin (n+2))) :
    ∫ x, allTimeOverlap n T x ∂couplingLaw n ≤
      ∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2 := by
  have hint (Q : Fin (n+2) → Option (Fin 3)) (γ : Fin (n+2) → Fin 3) :
      Integrable (allTimeOverlap n (conjTarget Q γ T)) (couplingLaw n) :=
    integrable_allTimeOverlap _
  have hc3 : (Fintype.card (Fin (n+2) → Fin 3):ℝ)=(3:ℝ)^(n+2) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    push_cast
    rfl
  have hc4 : (Fintype.card (Fin (n+2) → Option (Fin 3)):ℝ)=(4:ℝ)^(n+2) := by
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    push_cast
    norm_num
  have hsum : ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
      ∫ x, allTimeOverlap n (conjTarget Q γ T) x ∂couplingLaw n =
      (4:ℝ)^(n+2)*((3:ℝ)^(n+2)*∫ x, allTimeOverlap n T x ∂couplingLaw n) := by
    simp only [integral_allTimeOverlap_conjTarget,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hc3,hc4]
    ring
  have hpt (x : PathLabel n → ℝ) : ∑ γ : Fin (n+2) → Fin 3,
      ∑ Q : Fin (n+2) → Option (Fin 3), allTimeOverlap n (conjTarget Q γ T) x ≤
      (4:ℝ)^(n+2)*((3:ℝ)^(n+2)*
        ∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2) := by
    have hH : (pathHamiltonian (WithLp.toLp 2 x)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_pathHamiltonian _)
    have hstep (γ : Fin (n+2) → Fin 3) (Q : Fin (n+2) → Option (Fin 3)) :
        allTimeOverlap n (conjTarget Q γ T) x ≤ targetWeight hH (conjTarget Q γ T) :=
      ciSup_le fun t => normSq_coeffOverlap_evolution_le hH t (conjTarget Q γ T)
    exact (Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun Q _ => hstep γ Q).trans
      (sum_sum_targetWeight_le hH T)
  have hI : ∫ x, ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
      allTimeOverlap n (conjTarget Q γ T) x ∂couplingLaw n =
      ∑ γ : Fin (n+2) → Fin 3, ∑ Q : Fin (n+2) → Option (Fin 3),
        ∫ x, allTimeOverlap n (conjTarget Q γ T) x ∂couplingLaw n := by
    rw [integral_finsetSum _ fun γ _ => integrable_finsetSum _ fun Q _ => hint Q γ]
    exact Finset.sum_congr rfl fun γ _ => integral_finsetSum _ fun Q _ => hint Q γ
  have hmono := integral_mono (μ:=couplingLaw n)
    (integrable_finsetSum _ fun γ _ => integrable_finsetSum _ fun Q _ => hint Q γ)
    (integrable_const _) hpt
  rw [hI,hsum,integral_const,probReal_univ,one_smul,←mul_assoc,←mul_assoc] at hmono
  exact le_of_mul_le_mul_left hmono (by positivity)

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- **Any target on the whole orbit.** A unitary T is met by the Gaussian
chain at some time, up to a phase and within ε < √2, with probability at
most ∑_W (2/3)^{|W|} |c_W(T)|² / (1 - ε²/2)². -/
theorem gaussian_all_time_fit_probability_le (n : ℕ) {T : SpinMatrix (Fin (n+2))}
    (hT : T ∈ unitary (SpinMatrix (Fin (n+2)))) {ε : ℝ} (hε : ε^2<2) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • T‖ ≤ ε} ≤
      ∑ W, (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2 := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hmeas : MeasurableSet {x : PathLabel n → ℝ | (1-ε^2/2)^2 ≤ allTimeOverlap n T x} :=
    measurableSet_le measurable_const (measurable_allTimeOverlap T)
  have hsub : {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • T‖ ≤ ε} ⊆
      prefixCoupling n ⁻¹' {x | (1-ε^2/2)^2 ≤ allTimeOverlap n T x} := by
    rintro ω ⟨t,z,hz,hfit⟩
    have h := le_norm_coeffOverlap (chainEvolution_mem_unitary (prefixCoupling n ω) t) hT hz
      (show ‖chainEvolution (prefixCoupling n ω) t-z • T‖ ≤ ε from hfit)
    exact (pow_le_pow_left₀ hκ.le h 2).trans (le_allTimeOverlap T _ t)
  have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
  rw [real_preimage_prefixCoupling hmeas] at hmono
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => allTimeOverlap_nonneg T x) (integrable_allTimeOverlap (n:=n) T)
    ((1-ε^2/2)^2)
  exact ((mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans hmarkov).trans
    (integral_allTimeOverlap_le T)

/-- A unitary with Pauli mass δ on words of at most m letters is met at
some time with probability at most (δ + (2/3)^{m+1})/(1 - ε²/2)². -/
theorem gaussian_all_time_fit_probability_le_sizeMass (n : ℕ) {T : SpinMatrix (Fin (n+2))}
    (hT : T ∈ unitary (SpinMatrix (Fin (n+2)))) {ε : ℝ} (hε : ε^2<2) (m : ℕ) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • T‖ ≤ ε} ≤
      sizeMass m T+(2/3:ℝ)^(m+1) := by
  refine (gaussian_all_time_fit_probability_le n hT hε).trans ?_
  have hterm (W : Fin (n+2) → Option (Fin 3)) :
      (2/3:ℝ)^(labelSupport W).card*‖pauliCoeff T W‖^2 ≤
      (if (labelSupport W).card ≤ m then ‖pauliCoeff T W‖^2 else 0)+
        (2/3:ℝ)^(m+1)*‖pauliCoeff T W‖^2 := by
    have hsq : 0 ≤ ‖pauliCoeff T W‖^2 := by positivity
    by_cases h : (labelSupport W).card ≤ m
    · rw [if_pos h]
      have h1 : (2/3:ℝ)^(labelSupport W).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right h1 hsq,
        mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (m+1)) hsq]
    · rw [if_neg h,zero_add]
      refine mul_le_mul_of_nonneg_right ?_ hsq
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (sum_le_sum fun W _ => hterm W).trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_normSq_pauliCoeff_unitary hT,mul_one,
    ←Finset.sum_filter]
  rfl

#print axioms integral_allTimeOverlap_le
#print axioms gaussian_all_time_fit_probability_le
#print axioms gaussian_all_time_fit_probability_le_sizeMass
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
