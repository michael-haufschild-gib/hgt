import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.ChainMoments
import GaloisForLFunctions.HTGeometry.PauliCommutatorReturnTubeLaw

/-! # Commutation spreads along the bonds of the chain

Let X commute with a nearest-neighbour chain H = ∑ u_l P_l, and write
[X,·] for the commutator. Conjugating H by the Pauli matrices of a site v
selects the terms with a prescribed letter γ at v; stripped of that letter
they are a scalar plus the partners of v on its two bonds,

  σ_v^γ · (H filtered at (v,γ)) = h_{vγ} + ∑_α J_{γα} σ_{v+1}^α + ∑_α J'_{αγ} σ_{v-1}^α.

Since [X,H] = 0, the commutator of X with the left side is at most
3‖H‖ times the commutators of X with the Pauli matrices of v. Hence if X
nearly commutes with two adjacent sites, the combinations ∑_α J_{γα}[X,σ^α]
on the next site are small, and an inverse of the bond matrix J returns
the three commutators themselves: the defect grows by at most the factor

  M = max(1, 4 · ∑|entries of the inverses| · ∑|u_l|)

per bond. After N steps X is within N·M^N·θ of a scalar. For the evolution
exp(-itH): a circuit with fewer than N/4 gates leaves two adjacent qubits
untouched, so a fit within ε is a return within 2N·M^N·ε of a scalar. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.Continuation
open LocalReturns
noncomputable section

section General
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Commutator with a fixed matrix, as a linear map. -/
def ad (X : SpinMatrix S) : SpinMatrix S →ₗ[ℂ] SpinMatrix S :=
  LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem ad_apply (X Y : SpinMatrix S) : ad X Y = X*Y-Y*X := rfl

theorem ad_mul (X Y Z : SpinMatrix S) : ad X (Y*Z) = ad X Y*Z+Y*ad X Z := by
  simp only [ad_apply]
  noncomm_ring

theorem ad_one (X : SpinMatrix S) : ad X 1 = 0 := by
  rw [ad_apply, mul_one, one_mul, sub_self]

theorem norm_ad_mul_le (X Y Z : SpinMatrix S) :
    ‖ad X (Y*Z)‖ ≤ ‖ad X Y‖*‖Z‖+‖Y‖*‖ad X Z‖ := by
  rw [ad_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem opNorm_spin (v : S) (a : Fin 3) : ‖spin v a‖ = 1 := norm_finitePauliMatrix _

/-- Conjugation by a Pauli matrix nearly commuting with X. -/
private theorem norm_ad_conj_le {X : SpinMatrix S} (v : S) (a : Fin 3) {θ : ℝ}
    (hθ : ‖ad X (spin v a)‖ ≤ θ) (Z : SpinMatrix S) :
    ‖ad X (spin v a*Z*spin v a)‖ ≤ 2*θ*‖Z‖+‖ad X Z‖ ∧ ‖spin v a*Z*spin v a‖ ≤ ‖Z‖ := by
  have hn : ‖spin v a*Z‖ ≤ ‖Z‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [opNorm_spin, one_mul]
  constructor
  · have h1 := norm_ad_mul_le X (spin v a*Z) (spin v a)
    have h2 := norm_ad_mul_le X (spin v a) Z
    rw [opNorm_spin] at h1 h2
    have h3 : ‖spin v a*Z‖*‖ad X (spin v a)‖ ≤ ‖Z‖*θ :=
      mul_le_mul hn hθ (norm_nonneg _) (norm_nonneg _)
    have h4 : ‖ad X (spin v a)‖*‖Z‖ ≤ θ*‖Z‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
    linarith only [h1, h2, h3, h4]
  · refine (norm_mul_le _ _).trans ?_
    rw [opNorm_spin, mul_one]
    exact hn

/-- The filter selecting one letter at a site, written out. -/
private theorem selectAxis_eq (v : S) (a : Fin 3) (Y : SpinMatrix S) :
    selectAxis v a Y = (4:ℂ)⁻¹ • ((Y-spin v (a+2)*Y*spin v (a+2))-
      spin v (a+1)*(Y-spin v (a+2)*Y*spin v (a+2))*spin v (a+1)) := rfl

/-- Filtering a matrix that commutes with X, at a site nearly commuting
with X, keeps the commutator small. -/
theorem norm_ad_selectAxis_le {X H : SpinMatrix S} (hH : ad X H = 0) (v : S) (γ : Fin 3) {θ : ℝ}
    (hθ : ∀ a, ‖ad X (spin v a)‖ ≤ θ) :
    ‖ad X (selectAxis v γ H)‖ ≤ 2*θ*‖H‖ ∧ ‖selectAxis v γ H‖ ≤ ‖H‖ := by
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hθ 0)
  obtain ⟨a1, b1⟩ := norm_ad_conj_le v (γ+2) (hθ (γ+2)) H
  rw [hH, norm_zero, add_zero] at a1
  have c1 : ‖ad X (H-spin v (γ+2)*H*spin v (γ+2))‖ ≤ 2*θ*‖H‖ := by
    rw [map_sub, hH, zero_sub, norm_neg]
    exact a1
  have d1 : ‖H-spin v (γ+2)*H*spin v (γ+2)‖ ≤ 2*‖H‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [b1]
  obtain ⟨a2, b2⟩ := norm_ad_conj_le v (γ+1) (hθ (γ+1)) (H-spin v (γ+2)*H*spin v (γ+2))
  have hq : ‖(4:ℂ)⁻¹‖ = 1/4 := by
    rw [norm_inv, Complex.norm_ofNat]
    norm_num
  have hd : θ*‖H-spin v (γ+2)*H*spin v (γ+2)‖ ≤ θ*(2*‖H‖) := mul_le_mul_of_nonneg_left d1 h0
  rw [selectAxis_eq, map_smul, norm_smul, norm_smul, hq]
  constructor
  · have h := norm_sub_le (ad X (H-spin v (γ+2)*H*spin v (γ+2)))
      (ad X (spin v (γ+1)*(H-spin v (γ+2)*H*spin v (γ+2))*spin v (γ+1)))
    rw [map_sub]
    linarith only [h, a2, c1, hd]
  · have h := norm_sub_le (H-spin v (γ+2)*H*spin v (γ+2))
      (spin v (γ+1)*(H-spin v (γ+2)*H*spin v (γ+2))*spin v (γ+1))
    linarith only [h, b2, d1]

private theorem word_none : finitePauliMatrix (fun _ : S => (none : Option (Fin 3))) = 1 := by
  rw [finitePauliMatrix_eq_finiteLocalMatrix]
  exact finiteLocalMatrix_one

/-- A Pauli word cut down to a set of sites. -/
private def wordCut (p : S → Option (Fin 3)) (s : Finset S) : S → Option (Fin 3) :=
  fun v => if v ∈ s then p v else none

private theorem norm_ad_wordCut_le {X : SpinMatrix S} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ v a, ‖ad X (spin v a)‖ ≤ η) (p : S → Option (Fin 3)) (s : Finset S) :
    ‖ad X (finitePauliMatrix (wordCut p s))‖ ≤ s.card*η := by
  induction s using Finset.induction_on with
  | empty =>
    have he : wordCut p ∅ = fun _ => none := by
      funext v
      simp [wordCut]
    rw [he, word_none, ad_one, norm_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
  | @insert v s hv ih =>
    have he : finitePauliMatrix (wordCut p (insert v s)) =
        finitePauliMatrix (fun w => if w = v then p v else none)*
          finitePauliMatrix (wordCut p s) := by
      simp only [finitePauliMatrix_eq_finiteLocalMatrix, finiteLocalMatrix_mul]
      congr 1
      funext w
      by_cases hw : w = v
      · subst hw
        simp [wordCut, hv, boolPauliOption]
      · simp [wordCut, hw, boolPauliOption]
    have hsite : ‖ad X (finitePauliMatrix fun w => if w = v then p v else none)‖ ≤ η := by
      cases p v with
      | none =>
        have hw : (fun w : S => if w = v then (none : Option (Fin 3)) else none) =
            fun _ => none := by
          funext w
          rw [ite_self]
        rw [hw, word_none, ad_one, norm_zero]
        exact hη
      | some a => exact h v a
    rw [he, Finset.card_insert_of_notMem hv]
    refine (norm_ad_mul_le _ _ _).trans ?_
    rw [norm_finitePauliMatrix, norm_finitePauliMatrix]
    push_cast
    linarith only [hsite, ih]

/-- Commutators with single-site Pauli matrices bound the commutator with a word. -/
theorem norm_ad_word_le {X : SpinMatrix S} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ v a, ‖ad X (spin v a)‖ ≤ η) (p : S → Option (Fin 3)) :
    ‖ad X (finitePauliMatrix p)‖ ≤ Fintype.card S*η := by
  have hu : wordCut p Finset.univ = p := by
    funext v
    simp [wordCut]
  have h' := norm_ad_wordCut_le hη h p Finset.univ
  rwa [hu, Finset.card_univ] at h'

/-- A matrix nearly commuting with every single-site Pauli matrix is near a
scalar: it differs from its average over conjugation by all Pauli words. -/
theorem exists_scalar_near {X : SpinMatrix S} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ v a, ‖ad X (spin v a)‖ ≤ η) :
    ∃ w : ℂ, ‖X-w • (1 : SpinMatrix S)‖ ≤ Fintype.card S*η := by
  have hm : (0:ℝ) < (Fintype.card (S → Option (Fin 3)):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmc : ((Fintype.card (S → Option (Fin 3)):ℕ):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨((Fintype.card (S → Option (Fin 3)):ℕ):ℂ)⁻¹*((2:ℂ)^Fintype.card S*X.trace), ?_⟩
  have hterm (p : S → Option (Fin 3)) : X-finitePauliMatrix p*X*finitePauliMatrix p =
      ad X (finitePauliMatrix p)*finitePauliMatrix p := by
    rw [ad_apply, sub_mul, mul_assoc X, finitePauliMatrix_mul_self, mul_one]
  have he : X-(((Fintype.card (S → Option (Fin 3)):ℕ):ℂ)⁻¹*((2:ℂ)^Fintype.card S*X.trace)) •
      (1 : SpinMatrix S) = ((Fintype.card (S → Option (Fin 3)):ℕ):ℂ)⁻¹ •
        ∑ p : S → Option (Fin 3), ad X (finitePauliMatrix p)*finitePauliMatrix p := by
    rw [←Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib,
      sum_finitePauliMatrix_conj, Finset.sum_const, Finset.card_univ, smul_sub,
      ←Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hmc, one_smul, smul_smul]
  rw [he, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : S → Option (Fin 3), ((Fintype.card S:ℝ)*η) := Finset.sum_le_sum fun p _ => by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_finitePauliMatrix, mul_one]
      exact norm_ad_word_le hη h p
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Three matrices are recovered from their combinations by an inverse matrix. -/
theorem norm_le_of_inverse {G J : Matrix (Fin 3) (Fin 3) ℝ} (hGJ : G*J = 1)
    (D : Fin 3 → SpinMatrix S) {κ : ℝ} (h : ∀ γ, ‖∑ α, ((J γ α:ℝ):ℂ) • D α‖ ≤ κ) (α : Fin 3) :
    ‖D α‖ ≤ (∑ γ, |G α γ|)*κ := by
  have he : ∑ γ, ((G α γ:ℝ):ℂ) • ∑ α', ((J γ α':ℝ):ℂ) • D α' = D α := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hin (α' : Fin 3) : ∑ γ, (((G α γ:ℝ):ℂ)*((J γ α':ℝ):ℂ)) • D α' =
        (((G*J) α α':ℝ):ℂ) • D α' := by
      rw [←Finset.sum_smul, Matrix.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    simp only [hin, hGJ, Matrix.one_apply]
    rw [Finset.sum_eq_single α]
    · rw [if_pos rfl, Complex.ofReal_one, one_smul]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), Complex.ofReal_zero, zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ α) hc
  rw [←he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun γ _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h γ) (abs_nonneg _)
end General

variable {n : ℕ}

private theorem val_castSucc' (e : Fin (n+1)) : (e.castSucc:ℕ) = e := rfl

private theorem castSucc_ne_succ (e : Fin (n+1)) : e.castSucc ≠ e.succ := fun h => by
  have := congrArg Fin.val h
  simp at this

/-- A chain term with letter γ at the site v, stripped of that letter; zero otherwise. -/
def partnerTerm (v : Fin (n+2)) (γ : Fin 3) (l : PathLabel n) : SpinMatrix (Fin (n+2)) :=
  spin v γ*selectAxis v γ (finitePauliMatrix (pathWord l))

private theorem coupling_eq (e : Fin (n+1)) (a a' : Fin 3) :
    finitePauliMatrix (pathWord (Sum.inr (e,(a,a')) : PathLabel n)) =
      spin e.castSucc a*spin e.succ a' := spin_pair (castSucc_ne_succ e) a a'

/-- A field term leaves nothing or a scalar. -/
theorem partnerTerm_onsite (v : Fin (n+2)) (γ : Fin 3) (w : Fin (n+2)) (q : Fin 3) :
    partnerTerm v γ (Sum.inl (w,q)) = 0 ∨ partnerTerm v γ (Sum.inl (w,q)) = 1 := by
  unfold partnerTerm
  rw [selectAxis_word]
  by_cases h : pathWord (Sum.inl (w,q) : PathLabel n) v = some γ
  · right
    rw [if_pos h]
    have hw : v = w := by
      by_contra hc
      simp [pathWord, onsiteWord, hc] at h
    subst hw
    have hq : q = γ := by simpa [pathWord, onsiteWord] using h
    subst hq
    exact spin_sq _ _
  · left
    rw [if_neg h, mul_zero]

/-- A bond seen from its left end leaves the Pauli matrix of its right end. -/
theorem partnerTerm_castSucc (e : Fin (n+1)) (γ a a' : Fin 3) :
    partnerTerm e.castSucc γ (Sum.inr (e,(a,a'))) = if a = γ then spin e.succ a' else 0 := by
  unfold partnerTerm
  rw [selectAxis_word]
  have hw : pathWord (Sum.inr (e,(a,a')) : PathLabel n) e.castSucc = some a := by
    simp [pathWord, couplingWord]
  rw [hw]
  by_cases h : a = γ
  · subst h
    rw [if_pos rfl, if_pos rfl, coupling_eq, ←mul_assoc, spin_sq, one_mul]
  · rw [if_neg fun hc => h (Option.some_injective _ hc), if_neg h, mul_zero]

theorem partnerTerm_castSucc_self (e : Fin (n+1)) (γ a' : Fin 3) :
    partnerTerm e.castSucc γ (Sum.inr (e,(γ,a'))) = spin e.succ a' := by
  rw [partnerTerm_castSucc, if_pos rfl]

/-- A bond seen from its right end leaves the Pauli matrix of its left end. -/
theorem partnerTerm_succ (e : Fin (n+1)) (γ a a' : Fin 3) :
    partnerTerm e.succ γ (Sum.inr (e,(a,a'))) = if a' = γ then spin e.castSucc a else 0 := by
  unfold partnerTerm
  rw [selectAxis_word]
  have hw : pathWord (Sum.inr (e,(a,a')) : PathLabel n) e.succ = some a' := by
    simp [pathWord, couplingWord, (castSucc_ne_succ e).symm]
  rw [hw]
  by_cases h : a' = γ
  · subst h
    rw [if_pos rfl, if_pos rfl, coupling_eq, ←mul_assoc,
      (spin_comm (castSucc_ne_succ e).symm a' a).eq, mul_assoc, spin_sq, mul_one]
  · rw [if_neg fun hc => h (Option.some_injective _ hc), if_neg h, mul_zero]

theorem partnerTerm_succ_self (e : Fin (n+1)) (γ a : Fin 3) :
    partnerTerm e.succ γ (Sum.inr (e,(a,γ))) = spin e.castSucc a := by
  rw [partnerTerm_succ, if_pos rfl]

/-- A bond not meeting the site leaves nothing. -/
theorem partnerTerm_far (v : Fin (n+2)) (γ : Fin 3) (e : Fin (n+1)) (ab : Fin 3 × Fin 3)
    (h1 : e.castSucc ≠ v) (h2 : e.succ ≠ v) : partnerTerm v γ (Sum.inr (e,ab)) = 0 := by
  unfold partnerTerm
  have hw : pathWord (Sum.inr (e,ab) : PathLabel n) v = none := by
    simp [pathWord, couplingWord, Ne.symm h1, Ne.symm h2]
  rw [selectAxis_word, hw, if_neg (by simp : ¬(none : Option (Fin 3)) = some γ), mul_zero]

/-- The filtered Hamiltonian, stripped of its letter, as a sum over the chain terms. -/
theorem selected_eq_sum (u : PathShell n) (v : Fin (n+2)) (γ : Fin 3) :
    spin v γ*selectAxis v γ (pathHamiltonian u) =
      ∑ l : PathLabel n, ((u l:ℝ):ℂ) • partnerTerm v γ l := by
  unfold partnerTerm
  rw [pathHamiltonian_eq_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, mul_smul_comm]

theorem norm_pathHamiltonian_le (u : PathShell n) : ‖pathHamiltonian u‖ ≤ ∑ l, |u l| := by
  rw [pathHamiltonian_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_finitePauliMatrix, mul_one]

/-- The terms of a set of labels carry the whole commutator when the
partners of all other labels nearly commute with X. -/
theorem norm_sum_partnerTerm_le (u : PathShell n) {X : SpinMatrix (Fin (n+2))}
    (hX : ad X (pathHamiltonian u) = 0) (v : Fin (n+2)) (γ : Fin 3) {θ : ℝ}
    (hθ : ∀ a, ‖ad X (spin v a)‖ ≤ θ) (s : Finset (PathLabel n))
    (hs : ∀ l, l ∉ s → ‖ad X (partnerTerm v γ l)‖ ≤ θ) :
    ‖∑ l ∈ s, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l)‖ ≤ 4*(∑ l, |u l|)*θ := by
  classical
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hθ 0)
  obtain ⟨h1, h2⟩ := norm_ad_selectAxis_le hX v γ hθ
  have hH := norm_pathHamiltonian_le u
  have hB : ‖ad X (spin v γ*selectAxis v γ (pathHamiltonian u))‖ ≤ 3*θ*‖pathHamiltonian u‖ := by
    refine (norm_ad_mul_le _ _ _).trans ?_
    rw [opNorm_spin]
    have h3 : ‖ad X (spin v γ)‖*‖selectAxis v γ (pathHamiltonian u)‖ ≤ θ*‖pathHamiltonian u‖ :=
      mul_le_mul (hθ γ) h2 (norm_nonneg _) h0
    linarith only [h1, h3]
  have hsum : ad X (spin v γ*selectAxis v γ (pathHamiltonian u)) =
      ∑ l ∈ s, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l)+
        ∑ l ∈ sᶜ, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l) := by
    rw [selected_eq_sum, map_sum, Finset.sum_add_sum_compl]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  have hc : ‖∑ l ∈ sᶜ, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l)‖ ≤ (∑ l, |u l|)*θ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun l hl => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
        mul_nonneg (abs_nonneg _) h0)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hs l (Finset.mem_compl.mp hl)) (abs_nonneg _)
  have he : ∑ l ∈ s, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l) =
      ad X (spin v γ*selectAxis v γ (pathHamiltonian u))-
        ∑ l ∈ sᶜ, ((u l:ℝ):ℂ) • ad X (partnerTerm v γ l) := eq_sub_of_add_eq hsum.symm
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h4 : 3*θ*‖pathHamiltonian u‖ ≤ 3*θ*∑ l, |u l| :=
    mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num) h0)
  linarith only [hB, hc, h4]

/-- From a site and its left neighbour to its right neighbour: the three
combinations of commutators weighted by the rows of the bond. -/
theorem norm_right_le (u : PathShell n) {X : SpinMatrix (Fin (n+2))}
    (hX : ad X (pathHamiltonian u) = 0) (e₀ : Fin (n+1)) {θ : ℝ}
    (hv : ∀ a, ‖ad X (spin e₀.castSucc a)‖ ≤ θ)
    (hL : ∀ e : Fin (n+1), e.succ = e₀.castSucc → ∀ a, ‖ad X (spin e.castSucc a)‖ ≤ θ)
    (γ : Fin 3) :
    ‖∑ α, ((u (Sum.inr (e₀,(γ,α))):ℝ):ℂ) • ad X (spin e₀.succ α)‖ ≤ 4*(∑ l, |u l|)*θ := by
  classical
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hv 0)
  have hinj : Function.Injective fun α : Fin 3 => (Sum.inr (e₀,(γ,α)) : PathLabel n) :=
    fun α α' h => by simpa using h
  have hs : ∀ l : PathLabel n,
      l ∉ Finset.univ.image (fun α : Fin 3 => (Sum.inr (e₀,(γ,α)) : PathLabel n)) →
      ‖ad X (partnerTerm e₀.castSucc γ l)‖ ≤ θ := by
    intro l hl
    rcases l with ⟨w,q⟩ | ⟨e,a,a'⟩
    · rcases partnerTerm_onsite e₀.castSucc γ w q with h | h
      · rw [h, map_zero, norm_zero]
        exact h0
      · rw [h, ad_one, norm_zero]
        exact h0
    · by_cases h1 : e.castSucc = e₀.castSucc
      · have he : e = e₀ := Fin.castSucc_injective _ h1
        rw [he, partnerTerm_castSucc]
        by_cases ha : a = γ
        · exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, by rw [he, ha]⟩) hl
        · rw [if_neg ha, map_zero, norm_zero]
          exact h0
      · by_cases h2 : e.succ = e₀.castSucc
        · rw [←h2, partnerTerm_succ]
          split_ifs
          · exact hL e h2 a
          · rw [map_zero, norm_zero]
            exact h0
        · rw [partnerTerm_far _ _ _ _ h1 h2, map_zero, norm_zero]
          exact h0
  have h := norm_sum_partnerTerm_le u hX e₀.castSucc γ hv _ hs
  rw [Finset.sum_image fun α _ α' _ hαα => hinj hαα] at h
  simpa only [partnerTerm_castSucc_self] using h

/-- From a site and its right neighbour to its left neighbour: the three
combinations of commutators weighted by the columns of the bond. -/
theorem norm_left_le (u : PathShell n) {X : SpinMatrix (Fin (n+2))}
    (hX : ad X (pathHamiltonian u) = 0) (e₀ : Fin (n+1)) {θ : ℝ}
    (hv : ∀ a, ‖ad X (spin e₀.succ a)‖ ≤ θ)
    (hR : ∀ e : Fin (n+1), e.castSucc = e₀.succ → ∀ a, ‖ad X (spin e.succ a)‖ ≤ θ)
    (γ : Fin 3) :
    ‖∑ α, ((u (Sum.inr (e₀,(α,γ))):ℝ):ℂ) • ad X (spin e₀.castSucc α)‖ ≤ 4*(∑ l, |u l|)*θ := by
  classical
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hv 0)
  have hinj : Function.Injective fun α : Fin 3 => (Sum.inr (e₀,(α,γ)) : PathLabel n) :=
    fun α α' h => by simpa using h
  have hs : ∀ l : PathLabel n,
      l ∉ Finset.univ.image (fun α : Fin 3 => (Sum.inr (e₀,(α,γ)) : PathLabel n)) →
      ‖ad X (partnerTerm e₀.succ γ l)‖ ≤ θ := by
    intro l hl
    rcases l with ⟨w,q⟩ | ⟨e,a,a'⟩
    · rcases partnerTerm_onsite e₀.succ γ w q with h | h
      · rw [h, map_zero, norm_zero]
        exact h0
      · rw [h, ad_one, norm_zero]
        exact h0
    · by_cases h2 : e.succ = e₀.succ
      · have he : e = e₀ := Fin.succ_injective _ h2
        rw [he, partnerTerm_succ]
        by_cases ha : a' = γ
        · exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by rw [he, ha]⟩) hl
        · rw [if_neg ha, map_zero, norm_zero]
          exact h0
      · by_cases h1 : e.castSucc = e₀.succ
        · rw [←h1, partnerTerm_castSucc]
          split_ifs
          · exact hR e h1 a'
          · rw [map_zero, norm_zero]
            exact h0
        · rw [partnerTerm_far _ _ _ _ h1 h2, map_zero, norm_zero]
          exact h0
  have h := norm_sum_partnerTerm_le u hX e₀.succ γ hv _ hs
  rw [Finset.sum_image fun α _ α' _ hαα => hinj hαα] at h
  simpa only [partnerTerm_succ_self] using h

/-- The nine couplings of a bond, rows indexed by the letter at its left end. -/
def bondMatrix (u : PathShell n) (e : Fin (n+1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a a' => u (Sum.inr (e,(a,a')))

/-- Total absolute mass of a family of matrices, one per bond. -/
def inverseMass (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ e, ∑ a, ∑ a', |G e a a'|

/-- Growth factor of the commutator defect across one bond. -/
def spreadFactor (u : PathShell n) (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max 1 (4*inverseMass G*∑ l, |u l|)

theorem one_le_spreadFactor (u : PathShell n) (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) :
    1 ≤ spreadFactor u G := le_max_left _ _

private theorem row_le (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin (n+1)) (a : Fin 3) :
    ∑ γ, |G e a γ| ≤ inverseMass G := by
  have h1 := Finset.single_le_sum (f := fun a => ∑ a', |G e a a'|)
    (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (f := fun e => ∑ a, ∑ a', |G e a a'|)
    (fun e _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ e)
  exact h1.trans h2

private theorem col_le (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin (n+1)) (a : Fin 3) :
    ∑ γ, |G e γ a| ≤ inverseMass G := by
  have h1 : ∑ γ, |G e γ a| ≤ ∑ γ, ∑ a', |G e γ a'| := Finset.sum_le_sum fun γ _ =>
    Finset.single_le_sum (f := fun a' => |G e γ a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (f := fun e => ∑ a, ∑ a', |G e a a'|)
    (fun e _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ e)
  exact h1.trans h2

private theorem step_le (u : PathShell n) (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) {r η : ℝ}
    (hr : r ≤ inverseMass G) (hη : 0 ≤ η) : r*(4*(∑ l, |u l|)*η) ≤ spreadFactor u G*η := by
  have hΛ : 0 ≤ ∑ l, |u l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : r*(4*(∑ l, |u l|)*η) ≤ inverseMass G*(4*(∑ l, |u l|)*η) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg (by norm_num) hΛ) hη)
  have h2 : 4*inverseMass G*(∑ l, |u l|)*η ≤ spreadFactor u G*η :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hη
  linarith only [h1, h2]

/-- **Propagation.** If X commutes with the chain and, up to θ, with the
Pauli matrices of two adjacent sites, then up to M^k·θ it commutes with the
Pauli matrices of every site within distance k of the pair, M the growth
factor of any left inverses of the bond matrices. -/
theorem norm_ad_spin_le (u : PathShell n) (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ e, G e*bondMatrix u e = 1) {X : SpinMatrix (Fin (n+2))}
    (hX : ad X (pathHamiltonian u) = 0) (p : Fin (n+1)) {θ : ℝ}
    (h1 : ∀ a, ‖ad X (spin p.castSucc a)‖ ≤ θ) (h2 : ∀ a, ‖ad X (spin p.succ a)‖ ≤ θ) (k : ℕ) :
    ∀ v : Fin (n+2), (p:ℕ) ≤ (v:ℕ)+k → (v:ℕ) ≤ (p:ℕ)+1+k →
      ∀ a, ‖ad X (spin v a)‖ ≤ spreadFactor u G^k*θ := by
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (h1 0)
  have hM : 1 ≤ spreadFactor u G := one_le_spreadFactor u G
  induction k with
  | zero =>
    intro v hv1 hv2 a
    rw [pow_zero, one_mul]
    rcases Nat.lt_or_ge (v:ℕ) ((p:ℕ)+1) with h | h
    · have hv : v = p.castSucc := Fin.ext (by rw [val_castSucc']; omega)
      rw [hv]
      exact h1 a
    · have hv : v = p.succ := Fin.ext (by rw [Fin.val_succ]; omega)
      rw [hv]
      exact h2 a
  | succ k ih =>
    intro v hv1 hv2 a
    have hθk : 0 ≤ spreadFactor u G^k*θ := mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) h0
    have hup : spreadFactor u G*(spreadFactor u G^k*θ) = spreadFactor u G^(k+1)*θ := by ring
    by_cases hin : (p:ℕ) ≤ (v:ℕ)+k ∧ (v:ℕ) ≤ (p:ℕ)+1+k
    · refine (ih v hin.1 hin.2 a).trans ?_
      rw [←hup]
      have := mul_le_mul_of_nonneg_right hM hθk
      linarith only [this]
    · rcases Nat.lt_or_ge ((p:ℕ)+1+k) (v:ℕ) with hr | hl
      · -- the new site lies to the right of the known interval
        have hvn := v.isLt
        let e₀ : Fin (n+1) := ⟨(v:ℕ)-1, by omega⟩
        have hes : e₀.succ = v := Fin.ext (by rw [Fin.val_succ]; show (v:ℕ)-1+1 = v; omega)
        have hec : (e₀.castSucc:ℕ) = (v:ℕ)-1 := rfl
        have hv' : ∀ a, ‖ad X (spin e₀.castSucc a)‖ ≤ spreadFactor u G^k*θ := fun a =>
          ih e₀.castSucc (by rw [hec]; omega) (by rw [hec]; omega) a
        have hL : ∀ e : Fin (n+1), e.succ = e₀.castSucc →
            ∀ a, ‖ad X (spin e.castSucc a)‖ ≤ spreadFactor u G^k*θ := fun e he a => by
          have hval : (e:ℕ)+1 = (v:ℕ)-1 := by
            have := congrArg Fin.val he
            rwa [Fin.val_succ, hec] at this
          exact ih e.castSucc (by rw [val_castSucc']; omega) (by rw [val_castSucc']; omega) a
        have hD : ‖ad X (spin e₀.succ a)‖ ≤
            (∑ γ, |G e₀ a γ|)*(4*(∑ l, |u l|)*(spreadFactor u G^k*θ)) :=
          norm_le_of_inverse (hG e₀) (fun α => ad X (spin e₀.succ α))
            (fun γ => norm_right_le u hX e₀ hv' hL γ) a
        rw [hes] at hD
        exact hD.trans ((step_le u G (row_le G e₀ a) hθk).trans hup.le)
      · -- the new site lies to the left of the known interval
        have hpn := p.isLt
        let e₀ : Fin (n+1) := ⟨(v:ℕ), by omega⟩
        have hec : e₀.castSucc = v := Fin.ext rfl
        have hes : (e₀.succ:ℕ) = (v:ℕ)+1 := rfl
        have hv' : ∀ a, ‖ad X (spin e₀.succ a)‖ ≤ spreadFactor u G^k*θ := fun a =>
          ih e₀.succ (by rw [hes]; omega) (by rw [hes]; omega) a
        have hR : ∀ e : Fin (n+1), e.castSucc = e₀.succ →
            ∀ a, ‖ad X (spin e.succ a)‖ ≤ spreadFactor u G^k*θ := fun e he a => by
          have hval : (e:ℕ) = (v:ℕ)+1 := by
            have := congrArg Fin.val he
            rwa [val_castSucc', hes] at this
          exact ih e.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega) a
        have hJG : (G e₀)ᵀ*(bondMatrix u e₀)ᵀ = 1 := by
          rw [←Matrix.transpose_mul, mul_eq_one_comm.mp (hG e₀), Matrix.transpose_one]
        have hD : ‖ad X (spin e₀.castSucc a)‖ ≤
            (∑ γ, |G e₀ γ a|)*(4*(∑ l, |u l|)*(spreadFactor u G^k*θ)) :=
          norm_le_of_inverse hJG (fun α => ad X (spin e₀.castSucc α))
            (fun γ => norm_left_le u hX e₀ hv' hR γ) a
        rw [hec] at hD
        exact hD.trans ((step_le u G (col_le G e₀ a) hθk).trans hup.le)

/-- **Unique continuation.** A matrix commuting with the chain and, up to
θ, with the Pauli matrices of two adjacent sites is within N·M^N·θ of a
scalar, N the number of qubits. -/
theorem exists_scalar_of_adjacent (u : PathShell n) (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ e, G e*bondMatrix u e = 1) {X : SpinMatrix (Fin (n+2))}
    (hX : ad X (pathHamiltonian u) = 0) (p : Fin (n+1)) {θ : ℝ}
    (h1 : ∀ a, ‖ad X (spin p.castSucc a)‖ ≤ θ) (h2 : ∀ a, ‖ad X (spin p.succ a)‖ ≤ θ) :
    ∃ w : ℂ, ‖X-w • (1 : SpinMatrix (Fin (n+2)))‖ ≤ (n+2:ℕ)*(spreadFactor u G^(n+2)*θ) := by
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (h1 0)
  have hM : 1 ≤ spreadFactor u G := one_le_spreadFactor u G
  have hall : ∀ (v : Fin (n+2)) (a : Fin 3), ‖ad X (spin v a)‖ ≤ spreadFactor u G^(n+2)*θ :=
    fun v a => norm_ad_spin_le u G hG hX p h1 h2 (n+2) v
      (by have := p.isLt; omega) (by have := v.isLt; omega) a
  obtain ⟨w, hw⟩ := exists_scalar_near (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) h0) hall
  exact ⟨w, by simpa only [Fintype.card_fin] using hw⟩

/-- A set of sites of less than half the length of the chain misses two adjacent sites. -/
theorem exists_adjacent_notMem (T : Finset (Fin (n+2))) (h : 2*T.card+1 < n+2) :
    ∃ e : Fin (n+1), e.castSucc ∉ T ∧ e.succ ∉ T := by
  by_contra hc
  push Not at hc
  have hlt (j : Fin ((n+2)/2)) : 2*(j:ℕ)+1 < n+2 := by have := j.isLt; omega
  -- each of the disjoint pairs {2j, 2j+1} would contain a point of T
  let f (j : Fin ((n+2)/2)) : Fin (n+2) :=
    if (⟨2*(j:ℕ), by have := hlt j; omega⟩ : Fin (n+2)) ∈ T then
      ⟨2*(j:ℕ), by have := hlt j; omega⟩
    else ⟨2*(j:ℕ)+1, hlt j⟩
  have hfT (j : Fin ((n+2)/2)) : f j ∈ T := by
    dsimp only [f]
    split_ifs with h1
    · exact h1
    · have h2 := hc ⟨2*(j:ℕ), by have := hlt j; omega⟩ h1
      exact h2
  have hval (j : Fin ((n+2)/2)) : ((f j:Fin (n+2)):ℕ)/2 = j := by
    dsimp only [f]
    split_ifs
    · show 2*(j:ℕ)/2 = j
      omega
    · show (2*(j:ℕ)+1)/2 = j
      omega
  have hinj : Function.Injective f := fun j j' hj => Fin.ext (by rw [←hval j, ←hval j', hj])
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin ((n+2)/2))))
    (t := T) f (fun j _ => hfT j) (fun j _ j' _ hj => hinj hj)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- **Evolution near a circuit skipping two adjacent qubits.** For a chain
whose bond matrices have left inverses G, a fit of exp(-itH) within ε by a
circuit of fewer than a quarter as many gates as qubits is a return to a
scalar within 2N·M^N·ε. -/
theorem evolution_scalar_of_few_gates (u : PathShell n)
    (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ e, G e*bondMatrix u e = 1)
    {t ε : ℝ} {s : ℕ} (hs : 4*s+1 < n+2)
    (h : HasProjectiveCircuitApproximation (n+2) ε s (unitaryEvolution (pathHamiltonian u) t)) :
    ∃ w : ℂ, ‖(unitaryEvolution (pathHamiltonian u) t : SpinMatrix (Fin (n+2)))-
      w • (1 : SpinMatrix (Fin (n+2)))‖ ≤ (n+2:ℕ)*(spreadFactor u G^(n+2)*(2*ε)) := by
  obtain ⟨T, hT, hcomm⟩ := commutator_le_of_approximation h
  obtain ⟨p, hp1, hp2⟩ := exists_adjacent_notMem T (by omega)
  have hX : ad (unitaryEvolution (pathHamiltonian u) t) (pathHamiltonian u) = 0 := by
    rw [ad_apply, sub_eq_zero]
    exact (unitaryEvolution_commutes_generator _ _).symm
  exact exists_scalar_of_adjacent u G hG hX p (θ := 2*ε)
    (fun a => by rw [ad_apply]; exact hcomm _ hp1 a)
    (fun a => by rw [ad_apply]; exact hcomm _ hp2 a)

/-- The same with the inverse bond matrices of a chain without singular bonds. -/
theorem evolution_scalar_of_few_gates_det (u : PathShell n)
    (hdet : ∀ e, (bondMatrix u e).det ≠ 0) {t ε : ℝ} {s : ℕ} (hs : 4*s+1 < n+2)
    (h : HasProjectiveCircuitApproximation (n+2) ε s (unitaryEvolution (pathHamiltonian u) t)) :
    ∃ w : ℂ, ‖(unitaryEvolution (pathHamiltonian u) t : SpinMatrix (Fin (n+2)))-
      w • (1 : SpinMatrix (Fin (n+2)))‖ ≤
        (n+2:ℕ)*(spreadFactor u (fun e => (bondMatrix u e)⁻¹)^(n+2)*(2*ε)) :=
  evolution_scalar_of_few_gates u _
    (fun e => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet e))) hs h

/-- **Fine tolerance.** While exp(-itH) stays δ away from the scalars, no
circuit of fewer than a quarter as many gates as qubits fits it within
δ/(2N·M^N). -/
theorem not_approximation_of_far (u : PathShell n)
    (G : Fin (n+1) → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ e, G e*bondMatrix u e = 1)
    {t ε δ : ℝ} {s : ℕ} (hs : 4*s+1 < n+2)
    (hfar : ∀ w : ℂ, δ < ‖(unitaryEvolution (pathHamiltonian u) t : SpinMatrix (Fin (n+2)))-
      w • (1 : SpinMatrix (Fin (n+2)))‖)
    (hε : (n+2:ℕ)*(spreadFactor u G^(n+2)*(2*ε)) ≤ δ) :
    ¬HasProjectiveCircuitApproximation (n+2) ε s (unitaryEvolution (pathHamiltonian u) t) :=
  fun h => by
    obtain ⟨w, hw⟩ := evolution_scalar_of_few_gates u G hG hs h
    exact absurd (hw.trans hε) (not_le.mpr (hfar w))

#print axioms evolution_scalar_of_few_gates_det
#print axioms not_approximation_of_far
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.Continuation
