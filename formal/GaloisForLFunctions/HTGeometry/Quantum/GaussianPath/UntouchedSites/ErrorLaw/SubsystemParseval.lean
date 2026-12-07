import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.AllTimes

/-! # Words on one support: the subsystem Parseval bound

For a vector v on N qubits and a set A of sites, the expectations of the
4^{|A|} Pauli words supported in A are the Pauli coefficients of the reduced
matrix of v on A, so

  ∑_{W ⊆ A} ⟨v, W v⟩² = 2^{|A|} ‖ρ_A‖²_HS ≤ 2^{|A|} ‖v‖⁴.

Applied to the eigenvectors of a Hermitian matrix: the words of one support
A share an all-time weight of at most 2^{|A|}. The orbit of any Hamiltonian
meets at most 2^{|A|}/(1 - ε²/2)² of the 3^{|A|} words with support A, and
on the Gaussian chain

  P(∃ t ∈ ℝ, ‖U_t - zW‖ ≤ ε) ≤ (2/3)^{|supp W|}/(1 - ε²/2)². -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Subsystem
variable {S : Type*} [Fintype S] [DecidableEq S] (A : Finset S)

/-- A word on the sites of A, extended by identities. -/
def extendWord (Q : {s // s ∈ A} → Option (Fin 3)) : S → Option (Fin 3) :=
  fun s => if h : s ∈ A then Q ⟨s,h⟩ else none

/-- Restriction of a word to the sites of A. -/
def restrictWord (W : S → Option (Fin 3)) : {s // s ∈ A} → Option (Fin 3) := fun s => W s

omit [Fintype S] in
theorem extendWord_restrictWord {W : S → Option (Fin 3)} (h : ∀ s, s ∉ A → W s=none) :
    extendWord A (restrictWord A W)=W := by
  funext s
  by_cases hs : s ∈ A
  · exact dif_pos hs
  · exact (dif_neg hs).trans (h s hs).symm

/-- Configurations split into their parts on A and off A. -/
def splitConfig : (S → Bool) ≃ ({s // s ∈ A} → Bool) × ({s // ¬s ∈ A} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun s => s ∈ A) fun _ => Bool

/-- A word inside A acts on the part on A and is diagonal off A. -/
theorem finitePauliMatrix_extendWord (Q : {s // s ∈ A} → Option (Fin 3)) (x y : S → Bool) :
    finitePauliMatrix (extendWord A Q) x y =
      finitePauliMatrix Q (splitConfig A x).1 (splitConfig A y).1*
        (if (splitConfig A x).2=(splitConfig A y).2 then 1 else 0) := by
  have hl : ∏ s : {s // s ∈ A}, boolPauliOptionEntry (extendWord A Q s) (x s,y s) =
      finitePauliMatrix Q (splitConfig A x).1 (splitConfig A y).1 := by
    change _ = ∏ s : {s // s ∈ A},
      boolPauliOptionEntry (Q s) ((splitConfig A x).1 s,(splitConfig A y).1 s)
    refine Finset.prod_congr rfl fun s _ => ?_
    have hw : extendWord A Q s=Q s := dif_pos s.2
    rw [hw]
    rfl
  have hr : ∏ s : {s // ¬s ∈ A}, boolPauliOptionEntry (extendWord A Q s) (x s,y s) =
      if (splitConfig A x).2=(splitConfig A y).2 then 1 else 0 := by
    have hone (s : {s // ¬s ∈ A}) : boolPauliOptionEntry (extendWord A Q s) (x s,y s) =
        if x s=y s then 1 else 0 := by
      have hw : extendWord A Q s=none := dif_neg s.2
      rw [hw]
      change (1:Matrix Bool Bool ℂ) (x s) (y s)=_
      exact Matrix.one_apply
    rw [Finset.prod_congr rfl fun s _ => hone s]
    by_cases h : (splitConfig A x).2=(splitConfig A y).2
    · rw [if_pos h]
      exact Finset.prod_eq_one fun s _ => if_pos (congrFun h s)
    · rw [if_neg h]
      obtain ⟨s,hs⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
  change ∏ s, boolPauliOptionEntry (extendWord A Q s) (x s,y s)=_
  rw [←hl,←hr]
  convert (Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ A)
    fun s => boolPauliOptionEntry (extendWord A Q s) (x s,y s)).symm

/-- Transposed reduced matrix of a vector on the sites of A. -/
def reducedMatrix (v : (S → Bool) → ℂ) : SpinMatrix {s // s ∈ A} :=
  fun η ξ => ∑ r, conj (v ((splitConfig A).symm (ξ,r)))*v ((splitConfig A).symm (η,r))

private theorem sum_split {G : Type*} [AddCommMonoid G] (g : (S → Bool) → G) :
    ∑ x, g x=∑ ξ, ∑ r, g ((splitConfig A).symm (ξ,r)) := by
  rw [←Fintype.sum_prod_type fun p => g ((splitConfig A).symm p)]
  exact (Equiv.sum_comp (splitConfig A).symm g).symm

/-- The expectation of a word inside A is a trace against the reduced matrix. -/
theorem expectation_extendWord (Q : {s // s ∈ A} → Option (Fin 3)) (v : (S → Bool) → ℂ) :
    ∑ x, ∑ y, conj (v x)*finitePauliMatrix (extendWord A Q) x y*v y =
      trace (finitePauliMatrix Q*reducedMatrix A v) := by
  have hP (ξ η : {s // s ∈ A} → Bool) (r r' : {s // ¬s ∈ A} → Bool) :
      finitePauliMatrix (extendWord A Q) ((splitConfig A).symm (ξ,r))
        ((splitConfig A).symm (η,r')) =
        finitePauliMatrix Q ξ η*(if r=r' then 1 else 0) := by
    rw [finitePauliMatrix_extendWord,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hinner (ξ : {s // s ∈ A} → Bool) (r : {s // ¬s ∈ A} → Bool) :
      ∑ y, conj (v ((splitConfig A).symm (ξ,r)))*
        finitePauliMatrix (extendWord A Q) ((splitConfig A).symm (ξ,r)) y*v y =
      ∑ η, conj (v ((splitConfig A).symm (ξ,r)))*finitePauliMatrix Q ξ η*
        v ((splitConfig A).symm (η,r)) := by
    rw [sum_split A]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [hP,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      if_true]
  rw [sum_split A]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,reducedMatrix]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_congr rfl fun r _ => hinner ξ r,Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Subsystem Parseval bound.** The squared expectations of the words
inside A in a vector v sum to at most 2^{|A|} ‖v‖⁴. -/
theorem sum_normSq_expectation_le (v : (S → Bool) → ℂ) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3),
      ‖∑ x, ∑ y, conj (v x)*finitePauliMatrix (extendWord A Q) x y*v y‖^2 ≤
        (2:ℝ)^A.card*(∑ x, ‖v x‖^2)^2 := by
  have hcard : Fintype.card {s // s ∈ A}=A.card := Fintype.card_coe A
  have h2 : ((2:ℂ)^A.card) ≠ 0 := pow_ne_zero _ two_ne_zero
  have htr (Q : {s // s ∈ A} → Option (Fin 3)) :
      trace (finitePauliMatrix Q*reducedMatrix A v) =
        (2:ℂ)^A.card*pauliCoeff (reducedMatrix A v) Q := by
    rw [pauliCoeff_eq_trace,hcard,←mul_assoc,mul_inv_cancel₀ h2,one_mul]
  have hQ (Q : {s // s ∈ A} → Option (Fin 3)) :
      ‖∑ x, ∑ y, conj (v x)*finitePauliMatrix (extendWord A Q) x y*v y‖^2 =
        (2:ℝ)^A.card*((2:ℝ)^A.card*‖pauliCoeff (reducedMatrix A v) Q‖^2) := by
    rw [expectation_extendWord,htr,norm_mul,norm_pow,Complex.norm_ofNat]
    ring
  have hpars := sum_normSq_pauliCoeff (reducedMatrix A v)
  rw [hcard] at hpars
  rw [Finset.sum_congr rfl fun Q _ => hQ Q,←Finset.mul_sum,←Finset.mul_sum,hpars]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Cauchy–Schwarz on each entry of the reduced matrix
  set N : ({s // s ∈ A} → Bool) → ℝ := fun ξ => ∑ r, ‖v ((splitConfig A).symm (ξ,r))‖^2 with hN
  have htot : ∑ x, ‖v x‖^2=∑ ξ, N ξ := sum_split A fun x => ‖v x‖^2
  have hentry (η ξ : {s // s ∈ A} → Bool) : ‖reducedMatrix A v η ξ‖^2 ≤ N ξ*N η := by
    have h1 : ‖reducedMatrix A v η ξ‖ ≤ ∑ r, ‖v ((splitConfig A).symm (ξ,r))‖*
        ‖v ((splitConfig A).symm (η,r))‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      rw [norm_mul,RCLike.norm_conj]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  unfold frobSq
  calc
    ∑ η, ∑ ξ, ‖reducedMatrix A v η ξ‖^2 ≤ ∑ η, ∑ ξ, N ξ*N η :=
      Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun ξ _ => hentry η ξ
    _ = (∑ x, ‖v x‖^2)^2 := by
      rw [htot,sq,Finset.sum_mul_sum]
      exact Finset.sum_comm
end Subsystem

section Spectral
variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem card_config' : (Fintype.card (S → Bool):ℝ)=(2:ℝ)^Fintype.card S := by
  rw [Fintype.card_fun,Fintype.card_bool]
  push_cast
  rfl

/-- In one eigenvector the words of a given support carry at most 2^{|A|}. -/
theorem sum_supportClass_normSq_diag_le {H : SpinMatrix S} (hH : H.IsHermitian)
    (W₀ : S → Option (Fin 3)) (j : S → Bool) :
    ∑ W ∈ supportClass W₀, ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*
      finitePauliMatrix W*(hH.eigenvectorUnitary : SpinMatrix S)) j j‖^2 ≤
        (2:ℝ)^(labelSupport W₀).card := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hV
  set A := labelSupport W₀ with hA
  have hVV : star V*V=1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  -- the eigenvector is a unit vector
  have hunit : ∑ x, ‖V x j‖^2=1 := by
    apply Complex.ofReal_injective
    have h1 := congrFun (congrFun hVV j) j
    rw [Matrix.mul_apply,Matrix.one_apply_eq] at h1
    rw [Complex.ofReal_sum,Complex.ofReal_one,←h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.star_apply,RCLike.star_def,Complex.conj_mul',Complex.ofReal_pow]
  have hexp (W : S → Option (Fin 3)) : (star V*finitePauliMatrix W*V) j j =
      ∑ x, ∑ y, conj (V x j)*finitePauliMatrix W x y*V y j := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.star_apply,RCLike.star_def,Finset.sum_mul]
    exact Finset.sum_comm
  have hoff {W : S → Option (Fin 3)} (hW : W ∈ supportClass W₀) (s : S) (hs : s ∉ A) :
      W s=none := by
    have h0 : W₀ s=none := by
      by_contra h
      exact hs (mem_labelSupport.mpr h)
    exact (mem_supportClass.mp hW s).mp h0
  have hinj : Set.InjOn (restrictWord A) (supportClass W₀ : Set (S → Option (Fin 3))) := by
    intro W hW W' hW' h
    rw [←extendWord_restrictWord A (hoff hW),←extendWord_restrictWord A (hoff hW'),h]
  have hbound := sum_normSq_expectation_le A fun x => V x j
  rw [hunit,one_pow,mul_one] at hbound
  calc
    _ = ∑ Q ∈ (supportClass W₀).image (restrictWord A),
        ‖∑ x, ∑ y, conj (V x j)*finitePauliMatrix (extendWord A Q) x y*V y j‖^2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [hexp,extendWord_restrictWord A (hoff hW)]
    _ ≤ ∑ Q : {s // s ∈ A} → Option (Fin 3),
        ‖∑ x, ∑ y, conj (V x j)*finitePauliMatrix (extendWord A Q) x y*V y j‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Q _ _ => by positivity
    _ ≤ _ := hbound

/-- The diagonal weights of the words of one support sum to at most 2^{|A|}. -/
theorem sum_supportClass_diagWeight_le {H : SpinMatrix S} (hH : H.IsHermitian)
    (W₀ : S → Option (Fin 3)) :
    ∑ W ∈ supportClass W₀, diagWeight hH W ≤ (2:ℝ)^(labelSupport W₀).card := by
  unfold diagWeight
  have hpos : (0:ℝ)<(2:ℝ)^Fintype.card S := by positivity
  rw [←Finset.mul_sum,Finset.sum_comm]
  calc
    _ ≤ ((2:ℝ)^Fintype.card S)⁻¹*∑ _j : S → Bool, (2:ℝ)^(labelSupport W₀).card :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => sum_supportClass_normSq_diag_le hH W₀ j)
        (inv_nonneg.mpr hpos.le)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_config',←mul_assoc,
        inv_mul_cancel₀ hpos.ne',one_mul]

/-- **Dictionary bound on one support.** The orbit of a Hermitian matrix
meets at most 2^{|A|}/(1 - ε²/2)² of the 3^{|A|} Pauli words with support A. -/
theorem card_words_met_on_support_le {H : SpinMatrix S} (hH : H.IsHermitian) {ε : ℝ}
    (hε : ε^2<2) (W₀ : S → Option (Fin 3)) (𝒲 : Finset (S → Option (Fin 3)))
    (hsub : 𝒲 ⊆ supportClass W₀)
    (hfit : ∀ W ∈ 𝒲, ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution H t-z • finitePauliMatrix W‖ ≤ ε) :
    (1-ε^2/2)^2*𝒲.card ≤ (2:ℝ)^(labelSupport W₀).card := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hU (t : ℝ) : unitaryEvolution H t ∈ unitary (SpinMatrix S) :=
    unitaryEvolution_mem_unitary (Matrix.isHermitian_iff_isSelfAdjoint.mp hH) t
  have hW (W : S → Option (Fin 3)) (hWm : W ∈ 𝒲) : (1-ε^2/2)^2 ≤ diagWeight hH W := by
    obtain ⟨t,z,hz,h⟩ := hfit W hWm
    have h1 := le_norm_coeffOverlap (hU t) (finitePauliMatrix_mem_unitary W) hz h
    rw [coeffOverlap_pauli] at h1
    exact (pow_le_pow_left₀ hκ.le h1 2).trans (normSq_pauliCoeff_evolution_le hH t W)
  have hnn (W : S → Option (Fin 3)) : 0 ≤ diagWeight hH W :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun j _ => by positivity)
  calc
    _ = ∑ _W ∈ 𝒲, (1-ε^2/2)^2 := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ W ∈ 𝒲, diagWeight hH W := Finset.sum_le_sum hW
    _ ≤ ∑ W ∈ supportClass W₀, diagWeight hH W :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun W _ _ => hnn W
    _ ≤ _ := sum_supportClass_diagWeight_le hH W₀
end Spectral

variable {n : ℕ}

/-- **Mean all-time weight.** E sup_t |c_W(U_t)|² ≤ (2/3)^{|supp W|}. -/
theorem three_pow_mul_integral_allTimeWeight_le_two_pow (W : Fin (n+2) → Option (Fin 3)) :
    (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n ≤
      (2:ℝ)^(labelSupport W).card := by
  have hsum : ∑ W' ∈ supportClass W, ∫ x, allTimeWeight n W' x ∂couplingLaw n =
      (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n := by
    rw [Finset.sum_congr rfl fun W' hW' =>
      (integral_allTimeWeight_eq_of_support (mem_supportClass.mp hW')).symm,
      Finset.sum_const,card_supportClass,nsmul_eq_mul]
    push_cast
    rfl
  rw [←hsum,←integral_finsetSum _ fun W' _ => integrable_allTimeWeight W']
  have hle (x : PathLabel n → ℝ) :
      ∑ W' ∈ supportClass W, allTimeWeight n W' x ≤ (2:ℝ)^(labelSupport W).card := by
    have hH : (pathHamiltonian (WithLp.toLp 2 x)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_pathHamiltonian _)
    exact (Finset.sum_le_sum fun W' _ =>
      ciSup_le fun t => normSq_pauliCoeff_evolution_le hH t W').trans
        (sum_supportClass_diagWeight_le hH W)
  have hmono := integral_mono (μ:=couplingLaw n)
    (integrable_finsetSum _ fun W' _ => integrable_allTimeWeight W') (integrable_const _) hle
  rwa [integral_const,probReal_univ,one_smul] at hmono

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- **A Pauli word is ever met with probability at most
(2/3)^{|supp W|}/(1 - ε²/2)²**, over all times and phases. -/
theorem gaussian_all_time_word_probability_le_two_thirds (n : ℕ)
    (W : Fin (n+2) → Option (Fin 3)) {ε : ℝ} (hε : ε^2<2) :
    (1-ε^2/2)^2*((3:ℝ)^(labelSupport W).card*pathPauliDisorderLaw.real
      {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
        ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-
          z • finitePauliMatrix W‖ ≤ ε}) ≤ (2:ℝ)^(labelSupport W).card := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hmeas : MeasurableSet {x : PathLabel n → ℝ | (1-ε^2/2)^2 ≤ allTimeWeight n W x} :=
    measurableSet_le measurable_const (measurable_allTimeWeight W)
  have hsub : {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-
        z • finitePauliMatrix W‖ ≤ ε} ⊆
      prefixCoupling n ⁻¹' {x | (1-ε^2/2)^2 ≤ allTimeWeight n W x} := by
    rintro ω ⟨t,z,hz,hfit⟩
    have h := le_norm_coeffOverlap (chainEvolution_mem_unitary (prefixCoupling n ω) t)
      (finitePauliMatrix_mem_unitary W) hz
      (show ‖chainEvolution (prefixCoupling n ω) t-z • finitePauliMatrix W‖ ≤ ε from hfit)
    rw [coeffOverlap_pauli] at h
    exact (pow_le_pow_left₀ hκ.le h 2).trans (le_allTimeWeight W _ t)
  have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
  rw [real_preimage_prefixCoupling hmeas] at hmono
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => allTimeWeight_nonneg W x) (integrable_allTimeWeight (n:=n) W)
    ((1-ε^2/2)^2)
  have h3 : (0:ℝ) ≤ (3:ℝ)^(labelSupport W).card := by positivity
  calc
    _ ≤ (3:ℝ)^(labelSupport W).card*((1-ε^2/2)^2*(couplingLaw n).real
        {x | (1-ε^2/2)^2 ≤ allTimeWeight n W x}) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)) h3
    _ ≤ (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n :=
      mul_le_mul_of_nonneg_left hmarkov h3
    _ ≤ _ := three_pow_mul_integral_allTimeWeight_le_two_pow W

#print axioms sum_normSq_expectation_le
#print axioms card_words_met_on_support_le
#print axioms gaussian_all_time_word_probability_le_two_thirds
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
