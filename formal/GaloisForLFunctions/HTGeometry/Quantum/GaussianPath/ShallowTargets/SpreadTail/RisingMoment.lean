import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.FlatReturns
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.PermutationTrace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SizeCertificate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.PauliChannel

/-!
# The spread plateau is flat below the maximum

Long-time moments of a decoupled phase chaos are moments in iid uniform phases on the
eigenvalues. For a cut the first letters j enter through the class kernel [j ~ j'] of words
with equal letter counts, and this kernel is dominated, as a positive form, by the
permutation kernel #{π : j ∘ π = j'} of Gaussian moments: on a class of stabilizer order s the
two differ by (s - 1) times a square. The Gaussian moment is a sum of permutation traces of the
Gram matrix G = ∑_m u_m u_m^* of the one-sided sums u_m(a) = ∑_k b_m(a,k) e^{-iE_k t}, at most
∏_{i<q} (tr G + i ‖G‖). The trace is the old operator bound Λ D, but the operator norm is
pointwise: for the Heisenberg amplitudes it is at most 4^{|L|} 2^{-K} by full Pauli Parseval,
whatever the eigenvectors.

So the long-time mean of the moment majorant is at most 16^q ∏_{i<q} (Λ D + i γ): the factorial
of the flat bound becomes a rising factorial whose step γ does not see the probe A. With the
two-site probe, fits of spread R occupy less than any b > 2^{-q} of the late dates once
128 (4·2^R + q) ≤ 2^K (1 - 8ε²). For every R ≤ K - 11 one may take q = 2^{K-8}: the occupation
of every sub-maximal spread is below 2^{-2^{K-8}}, uniformly in the deficit, and the returns to
it are spaced 2^{2^{K-8}} δ apart.
-/

open Finset Filter Topology MeasureTheory Set Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

section Fibres
variable {ι : Type*} [Fintype ι]

/-- Fibre kernels are positive: ∑_{a,b} [f a = f b] z_a conj(z_b) = ∑_v |∑_{f a = v} z_a|². -/
theorem re_sum_fiber_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (z : α → ℂ) : 0 ≤ (∑ a, ∑ b, if f a = f b then z a*conj (z b) else 0).re := by
  have h1 (a : α) : ∑ b, (if f a = f b then z a*conj (z b) else 0) =
      z a*conj (∑ b with f b = f a, z b) := by
    rw [map_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : f a = f b
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  have h2 : ∑ a, z a*conj (∑ b with f b = f a, z b) =
      ∑ v ∈ univ.image f, ((Complex.normSq (∑ b with f b = v, z b) : ℝ) : ℂ) := by
    rw [← sum_fiberwise_of_maps_to (fun a _ => mem_image_of_mem f (mem_univ a))]
    refine sum_congr rfl fun v _ => ?_
    rw [← Complex.mul_conj, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2]
  rw [sum_congr rfl fun a _ => h1 a, h2, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact sum_nonneg fun v _ => Complex.normSq_nonneg _

/-- Class-diagonal sums of equal-frequency forms are positive. -/
theorem re_sum_class_eqForm_nonneg {κ : Type*} [Fintype κ] (φ : κ → ℝ) (θ : ι → ℝ)
    (X : κ → ι → ℂ) :
    0 ≤ (∑ j, ∑ j', if φ j = φ j' then eqForm θ (X j) (X j') else 0).re := by
  have hEq : (∑ j, ∑ j', if φ j = φ j' then eqForm θ (X j) (X j') else 0) =
      ∑ p : κ × ι, ∑ p' : κ × ι, if (φ p.1, θ p.2) = (φ p'.1, θ p'.2) then
        X p.1 p.2*conj (X p'.1 p'.2) else 0 := by
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j' _ => ?_
    unfold eqForm
    by_cases hφ : φ j = φ j'
    · rw [if_pos hφ]
      simp only [Prod.mk.injEq, hφ, true_and]
    · rw [if_neg hφ]
      simp only [Prod.mk.injEq, hφ, false_and, if_false, sum_const_zero]
  rw [hEq]
  exact re_sum_fiber_nonneg _ _

theorem eqForm_ofReal_mul (θ : ι → ℝ) (v w : ι → ℂ) (c d : ℝ) :
    eqForm θ (fun k => (c:ℂ)*v k) (fun k => (d:ℂ)*w k) = ((c*d : ℝ) : ℂ)*eqForm θ v w := by
  unfold eqForm
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k' _ => ?_
  split_ifs
  · rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · rw [mul_zero]

/-- Class sums with a nonnegative class weight are positive. -/
theorem re_sum_class_weighted_nonneg {κ : Type*} [Fintype κ] (φ : κ → ℝ) (θ : ι → ℝ)
    (X : κ → ι → ℂ) (w : κ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw : ∀ j j', φ j = φ j' → w j = w j') :
    0 ≤ (∑ j, ∑ j', if φ j = φ j' then (w j : ℂ)*eqForm θ (X j) (X j') else 0).re := by
  have hterm (j j' : κ) : (if φ j = φ j' then (w j : ℂ)*eqForm θ (X j) (X j') else 0) =
      if φ j = φ j' then eqForm θ (fun k => (Real.sqrt (w j) : ℂ)*X j k)
        (fun k => (Real.sqrt (w j') : ℂ)*X j' k) else 0 := by
    by_cases h : φ j = φ j'
    · rw [if_pos h, if_pos h, eqForm_ofReal_mul, ← hw j j' h, Real.mul_self_sqrt (hw0 j)]
    · rw [if_neg h, if_neg h]
  simp only [hterm]
  exact re_sum_class_eqForm_nonneg φ θ fun j k => (Real.sqrt (w j) : ℂ)*X j k

/-- Window means of V conj(W) for exponential sums V, W converge to the equal-frequency form. -/
theorem tendsto_window_eqForm_pair (θ : ι → ℝ) (v w : ι → ℂ) (a : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a..T, (∑ k, v k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ)))*
        conj (∑ k, w k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ))))/((T-a:ℝ):ℂ))
      atTop (𝓝 (eqForm θ v w)) := by
  have h := tendsto_window_expSum (fun r : ι × ι => v r.1*conj (w r.2))
    (fun r => θ r.1-θ r.2) a
  have hlim : (∑ r : ι × ι, if θ r.1-θ r.2 = 0 then v r.1*conj (w r.2) else 0) =
      eqForm θ v w := by
    rw [Fintype.sum_prod_type]
    simp only [sub_eq_zero]
    rfl
  rw [hlim] at h
  refine h.congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_sum, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have hc : conj (-Complex.I*(θ q:ℂ)*(t:ℂ)) = Complex.I*(θ q:ℂ)*(t:ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hc]
  calc v p*conj (w q)*Complex.exp (-Complex.I*((θ p-θ q:ℝ):ℂ)*(t:ℂ)) =
        v p*conj (w q)*(Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))*
          Complex.exp (Complex.I*(θ q:ℂ)*(t:ℂ))) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = _ := by ring

theorem continuous_expSum (θ : ι → ℝ) (v : ι → ℂ) :
    Continuous fun t : ℝ => ∑ k, v k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ)) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))

/-- Window means of finite sums of continuous signals with window limits. -/
theorem tendsto_window_finsetSum {κ : Type*} (s : Finset κ) (F : κ → ℝ → ℂ)
    (hF : ∀ x, Continuous (F x)) (l : κ → ℂ) (a : ℝ)
    (h : ∀ x, Tendsto (fun T : ℝ => (∫ t in a..T, F x t)/((T-a:ℝ):ℂ)) atTop (𝓝 (l x))) :
    Tendsto (fun T : ℝ => (∫ t in a..T, ∑ x ∈ s, F x t)/((T-a:ℝ):ℂ)) atTop
      (𝓝 (∑ x ∈ s, l x)) := by
  refine (tendsto_finsetSum s fun x _ => h x).congr fun T => ?_
  rw [intervalIntegral.integral_finsetSum fun x _ => (hF x).intervalIntegrable _ _, sum_div]

end Fibres

section Perms
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem wordPhase_comp_perm (E : I → ℝ) (j : Fin q → I) (π : Equiv.Perm (Fin q)) :
    wordPhase E (fun i => j (π i)) = wordPhase E j :=
  Equiv.sum_comp π (fun i => E (j i))

/-- Number of position permutations carrying the word j to j'. -/
def permCount (j j' : Fin q → I) : ℕ :=
  (univ.filter fun π : Equiv.Perm (Fin q) => (fun i => j (π i)) = j').card

/-- Inside a phase class the permutation count is the stabilizer order; across classes it
vanishes. -/
theorem permCount_eq {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) (j j' : Fin q → I) :
    permCount j j' = if wordPhase E j = wordPhase E j' then permCount j j else 0 := by
  by_cases h : wordPhase E j = wordPhase E j'
  · rw [if_pos h]
    obtain ⟨π₀, hπ₀⟩ := exists_perm_of_letterCount_eq (letterCount_eq_of_wordPhase_eq hE h.symm)
    unfold permCount
    refine Finset.card_bij' (fun π _ => π*π₀⁻¹) (fun π _ => π*π₀) ?_ ?_ ?_ ?_
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, funext fun i => ?_⟩
      show j (π (π₀⁻¹ i)) = j i
      have h1 : j (π (π₀⁻¹ i)) = j' (π₀⁻¹ i) := congrFun hπ.2 (π₀⁻¹ i)
      have h2 : π₀ (π₀⁻¹ i) = i := π₀.apply_symm_apply i
      rw [h1, hπ₀, h2]
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, funext fun i => ?_⟩
      show j (π (π₀ i)) = j' i
      have h1 : j (π (π₀ i)) = j (π₀ i) := congrFun hπ.2 (π₀ i)
      rw [h1, hπ₀]
    · intro π _
      exact inv_mul_cancel_right π π₀
    · intro π _
      exact mul_inv_cancel_right π π₀
  · rw [if_neg h]
    unfold permCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    apply h
    rw [← hπ, wordPhase_comp_perm]

omit [Fintype I] in
theorem one_le_permCount_self (j : Fin q → I) : 1 ≤ permCount j j :=
  Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, funext fun _ => rfl⟩⟩

theorem sum_permCount (j : Fin q → I) : ∑ j', permCount j j' = q.factorial := by
  unfold permCount
  simp only [card_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Orbit–stabilizer: class size times stabilizer order is q!. -/
theorem card_class_mul_permCount {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (j : Fin q → I) :
    (univ.filter fun j' : Fin q → I => wordPhase E j = wordPhase E j').card*permCount j j =
      q.factorial := by
  rw [← sum_permCount j]
  calc _ = ∑ j', if wordPhase E j = wordPhase E j' then permCount j j else 0 := by
        rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul]
    _ = _ := sum_congr rfl fun j' _ => (permCount_eq hE j j').symm

/-- The stabilizer order is a class function. -/
theorem permCount_self_eq {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) {j j' : Fin q → I}
    (h : wordPhase E j = wordPhase E j') : permCount j j = permCount j' j' := by
  have hc : (univ.filter fun j'' : Fin q → I => wordPhase E j = wordPhase E j'') =
      univ.filter fun j'' : Fin q → I => wordPhase E j' = wordPhase E j'' :=
    filter_congr fun j'' _ => by rw [h]
  have h1 := card_class_mul_permCount hE j
  have h2 := card_class_mul_permCount hE j'
  rw [hc] at h1
  have hpos : 0 < (univ.filter fun j'' : Fin q → I => wordPhase E j' = wordPhase E j'').card :=
    card_pos.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)

/-- **Steinhaus moments are dominated by Gaussian moments.** For energies without balanced
relations, the class-diagonal sum of equal-frequency forms over words of equal phase is at most
the permutation sum ∑_j ∑_π of the forms between j and j ∘ π. -/
theorem re_sum_class_eqForm_le_perm {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    {ι : Type*} [Fintype ι] (θ : ι → ℝ) (X : (Fin q → I) → ι → ℂ) :
    (∑ j, ∑ j', if wordPhase E j = wordPhase E j' then eqForm θ (X j) (X j') else 0).re ≤
      (∑ j, ∑ π : Equiv.Perm (Fin q), eqForm θ (X j) (X fun i => j (π i))).re := by
  have h1 (j : Fin q → I) : ∑ π : Equiv.Perm (Fin q), eqForm θ (X j) (X fun i => j (π i)) =
      ∑ j', (permCount j j' : ℂ)*eqForm θ (X j) (X j') := by
    unfold permCount
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hR : (∑ j, ∑ π : Equiv.Perm (Fin q), eqForm θ (X j) (X fun i => j (π i))) =
      ∑ j, ∑ j', if wordPhase E j = wordPhase E j' then
        ((permCount j j : ℝ) : ℂ)*eqForm θ (X j) (X j') else 0 := by
    refine sum_congr rfl fun j _ => ?_
    rw [h1 j]
    refine sum_congr rfl fun j' _ => ?_
    rw [permCount_eq hE j j']
    split_ifs <;> simp
  have hdiff : (∑ j, ∑ j', if wordPhase E j = wordPhase E j' then
        ((permCount j j : ℝ) : ℂ)*eqForm θ (X j) (X j') else 0) =
      (∑ j, ∑ j', if wordPhase E j = wordPhase E j' then eqForm θ (X j) (X j') else 0)+
        ∑ j, ∑ j', if wordPhase E j = wordPhase E j' then
          (((permCount j j : ℝ)-1 : ℝ) : ℂ)*eqForm θ (X j) (X j') else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j' _ => ?_
    split_ifs
    · push_cast
      ring
    · rw [add_zero]
  have hpos := re_sum_class_weighted_nonneg (wordPhase E) θ X (fun j => (permCount j j : ℝ)-1)
    (fun j => sub_nonneg.mpr (by exact_mod_cast one_le_permCount_self j))
    (fun j j' h => by rw [permCount_self_eq hE h])
  rw [hR, hdiff, Complex.add_re]
  linarith

end Perms


section Rising
variable {I : Type*} [Fintype I] [DecidableEq I] {M : Type*} [Fintype M] {q : ℕ}

omit [DecidableEq I] in
/-- A word sum of products against the word phase factorizes over the letters. -/
theorem sum_word_prod_exp (E : I → ℝ) (f : Fin q → I → ℂ) (t : ℝ) :
    ∑ k : Fin q → I, (∏ i, f i (k i))*Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ)) =
      ∏ i, ∑ k, f i k*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ)) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib]
  congr 1
  unfold wordPhase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

omit [DecidableEq I] in
/-- The Gaussian moment of one-sided products is a sum of permutation traces of the Gram
matrix: ∑_μ ∑_j ∑_π ∏_i u_{μ_i}(j_i) conj(u_{μ_i}(j_{π i})) = ∑_π ptr_π(G). -/
theorem sum_prod_mul_conj_eq_permTrace (u : M → I → ℂ) (q : ℕ) :
    ∑ μ : Fin q → M, ∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
      (∏ i, u (μ i) (j i))*conj (∏ i, u (μ i) (j (π i))) =
        ∑ π : Equiv.Perm (Fin q), permTrace (fun _ => gram u) π := by
  have hj (j : Fin q → I) (π : Equiv.Perm (Fin q)) :
      ∑ μ : Fin q → M, (∏ i, u (μ i) (j i))*conj (∏ i, u (μ i) (j (π i))) =
        ∏ i, gram u (j i) (j (π i)) := by
    simp only [gram, Matrix.of_apply]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_prod, ← prod_mul_distrib]
  calc _ = ∑ j : Fin q → I, ∑ μ : Fin q → M, ∑ π : Equiv.Perm (Fin q),
        (∏ i, u (μ i) (j i))*conj (∏ i, u (μ i) (j (π i))) := Finset.sum_comm
    _ = ∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q), ∑ μ : Fin q → M,
        (∏ i, u (μ i) (j i))*conj (∏ i, u (μ i) (j (π i))) :=
        sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin q), ∑ j : Fin q → I, ∑ μ : Fin q → M,
        (∏ i, u (μ i) (j i))*conj (∏ i, u (μ i) (j (π i))) := Finset.sum_comm
    _ = _ := by
        refine sum_congr rfl fun π _ => ?_
        unfold permTrace
        exact sum_congr rfl fun j _ => hj j π

/-- **Rising moment bound for a decoupled chaos.** Let b_m vanish off the cut pairs of σ, with
∑_m ∑_j |∑_k b_m(j,k) z_k|² ≤ Λ ‖z‖² for every z and
∑_m |∑_a conj(c_a) ∑_k b_m(a,k) y_k|² ≤ γ ‖c‖² for every c and every y with |y_k| ≤ 1. Then the
long-time means of |∏_i ∑_p b_{μ_i}(p) e^{-i(E_j-E_k)t}|², summed over μ, total at most
∏_{i<q} (Λ |I| + i γ). -/
theorem sum_eqForm_cutProd_le_rising {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (σ : I → Bool) (b : M → I × I → ℂ) (hb : ∀ m p, b m p ≠ 0 → σ p.1 = true ∧ σ p.2 = false)
    {Λ γ : ℝ} (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, b m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2)
    (hγ0 : 0 ≤ γ) (hγ : ∀ y : I → ℂ, (∀ k, ‖y k‖ ≤ 1) → ∀ c : I → ℂ,
      ∑ m, ‖∑ a, conj (c a)*∑ k, b m (a, k)*y k‖^2 ≤ γ*∑ a, ‖c a‖^2) (q : ℕ) :
    ∑ μ : Fin q → M, (eqForm (pairPhase E) (fun s => ∏ i, b (μ i) (s i))
      (fun s => ∏ i, b (μ i) (s i))).re ≤ ∏ i ∈ range q, (Λ*Fintype.card I+i*γ) := by
  have hA (μ : Fin q → M) : (eqForm (pairPhase E) (fun s => ∏ i, b (μ i) (s i))
      (fun s => ∏ i, b (μ i) (s i))).re ≤ (∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
        eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
          (fun k => ∏ i, b (μ i) (j (π i), k i))).re := by
    rw [eqForm_pairPhase_split hE σ _
      fun s hs i => hb _ (s i) fun h0 => hs (prod_eq_zero (Finset.mem_univ i) h0)]
    exact re_sum_class_eqForm_le_perm hE (wordPhase E) fun j k => ∏ i, b (μ i) (j i, k i)
  -- the moment signal and its window limit
  have hcF (μ : Fin q → M) (j : Fin q → I) (π : Equiv.Perm (Fin q)) : Continuous fun t : ℝ =>
      (∑ k : Fin q → I, (∏ i, b (μ i) (j i, k i))*
          Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ)))*
        conj (∑ k : Fin q → I, (∏ i, b (μ i) (j (π i), k i))*
          Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ))) :=
    (continuous_expSum _ _).mul (Complex.continuous_conj.comp (continuous_expSum _ _))
  have hlim := tendsto_window_finsetSum univ _
    (fun μ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun π _ => hcF μ j π) _ 0
    fun μ => tendsto_window_finsetSum univ _
      (fun j => continuous_finsetSum _ fun π _ => hcF μ j π) _ 0
      fun j => tendsto_window_finsetSum univ _ (fun π => hcF μ j π) _ 0
        fun π => tendsto_window_eqForm_pair (wordPhase E)
          (fun k => ∏ i, b (μ i) (j i, k i)) (fun k => ∏ i, b (μ i) (j (π i), k i)) 0
  -- the signal is a sum of permutation traces of a Gram matrix
  have hF (t : ℝ) : ∑ μ : Fin q → M, ∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
      (∑ k : Fin q → I, (∏ i, b (μ i) (j i, k i))*
          Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ)))*
        conj (∑ k : Fin q → I, (∏ i, b (μ i) (j (π i), k i))*
          Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ))) =
      ∑ π : Equiv.Perm (Fin q), permTrace (fun _ => gram fun m a =>
        ∑ k, b m (a, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))) π := by
    rw [← sum_prod_mul_conj_eq_permTrace]
    refine sum_congr rfl fun μ _ => sum_congr rfl fun j _ => sum_congr rfl fun π _ => ?_
    have h1 := sum_word_prod_exp E (fun i k => b (μ i) (j i, k)) t
    have h2 := sum_word_prod_exp E (fun i k => b (μ i) (j (π i), k)) t
    exact congrArg₂ (fun x y : ℂ => x*conj y) h1 h2
  -- pointwise rising-factorial bound
  have hexp (k : I) (t : ℝ) : ‖Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hbound (t : ℝ) : ‖∑ π : Equiv.Perm (Fin q), permTrace (fun _ => gram fun m a =>
      ∑ k, b m (a, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))) π‖ ≤
        ∏ i ∈ range q, (Λ*Fintype.card I+i*γ) := by
    have hT : ∑ m, ∑ a, ‖∑ k, b m (a, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2 ≤
        Λ*Fintype.card I := by
      have h := hΛ fun k => Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))
      simp only [hexp, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
      exact h
    have h := norm_sum_permTrace_pow_le (gram fun m a =>
        ∑ k, b m (a, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))) hγ0
      (by positivity : (0:ℝ) ≤ ∑ m, ∑ a,
        ‖∑ k, b m (a, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2)
      (norm_trace_gram_pow_le _ (hγ _ fun k => (hexp k t).le)) q fun _ => 0
    simp only [zero_add, pow_one, sum_const_zero, pow_zero, mul_one] at h
    refine h.trans (prod_le_prod (fun i _ => add_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) hγ0)) fun i _ => by linarith)
  -- the limit inherits the pointwise bound
  have hnorm : ‖∑ μ : Fin q → M, ∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
      eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
        (fun k => ∏ i, b (μ i) (j (π i), k i))‖ ≤ ∏ i ∈ range q, (Λ*Fintype.card I+i*γ) := by
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, sub_zero, abs_of_pos hT,
      div_le_iff₀ hT]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ∏ i ∈ range q, (Λ*Fintype.card I+i*γ)) fun t _ => ?_).trans_eq ?_
    · rw [hF t]
      exact hbound t
    · rw [sub_zero, abs_of_pos hT]
  calc _ ≤ ∑ μ : Fin q → M, (∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
        eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
          (fun k => ∏ i, b (μ i) (j (π i), k i))).re := sum_le_sum fun μ _ => hA μ
    _ = (∑ μ : Fin q → M, ∑ j : Fin q → I, ∑ π : Equiv.Perm (Fin q),
        eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
          (fun k => ∏ i, b (μ i) (j (π i), k i))).re := (Complex.re_sum _ _).symm
    _ ≤ _ := (Complex.re_le_norm _).trans hnorm

omit [DecidableEq I] in
/-- Cutting keeps the pointwise operator bound. -/
theorem sum_cutAmp_gamma_le (σ : I → Bool) (c : M → I × I → ℂ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ y : I → ℂ, (∀ k, ‖y k‖ ≤ 1) → ∀ c' : I → ℂ,
      ∑ m, ‖∑ a, conj (c' a)*∑ k, c m (a, k)*y k‖^2 ≤ γ*∑ a, ‖c' a‖^2)
    (y : I → ℂ) (hy : ∀ k, ‖y k‖ ≤ 1) (c' : I → ℂ) :
    ∑ m, ‖∑ a, conj (c' a)*∑ k, cutAmp σ (c m) (a, k)*y k‖^2 ≤ γ*∑ a, ‖c' a‖^2 := by
  set y' : I → ℂ := fun k => if σ k = false then y k else 0
  set c'' : I → ℂ := fun a => if σ a = true then c' a else 0
  have hterm (m : M) : ∑ a, conj (c' a)*∑ k, cutAmp σ (c m) (a, k)*y k =
      ∑ a, conj (c'' a)*∑ k, c m (a, k)*y' k := by
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : σ a = true
    · simp only [c'', ha, if_true]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      simp only [cutAmp, y', ha, true_and]
      split_ifs <;> simp
    · simp [c'', cutAmp, ha]
  have hy' (k : I) : ‖y' k‖ ≤ 1 := by
    simp only [y']
    split_ifs
    · exact hy k
    · simp
  have hc : ∑ a, ‖c'' a‖^2 ≤ ∑ a, ‖c' a‖^2 := sum_le_sum fun a _ => by
    simp only [c'']
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  calc _ = ∑ m, ‖∑ a, conj (c'' a)*∑ k, c m (a, k)*y' k‖^2 :=
        sum_congr rfl fun m _ => by rw [hterm m]
    _ ≤ γ*∑ a, ‖c'' a‖^2 := hγ y' hy' c''
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hγ0

/-- **Long-time mean of the majorant, rising form.** Under the operator bound Λ and the
pointwise operator bound γ, the window means of the moment majorant converge to a limit at
most 16^q ∏_{i<q} (Λ |I| + i γ). -/
theorem exists_tendsto_window_majorant_rising {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (c : M → I × I → ℂ) {Λ γ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, c m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2) (hγ0 : 0 ≤ γ)
    (hγ : ∀ y : I → ℂ, (∀ k, ‖y k‖ ≤ 1) → ∀ c' : I → ℂ,
      ∑ m, ‖∑ a, conj (c' a)*∑ k, c m (a, k)*y k‖^2 ≤ γ*∑ a, ‖c' a‖^2) (q : ℕ) (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun T : ℝ => (∫ t in a..T, momentMajorant E c q t)/(T-a)) atTop (𝓝 l) ∧
      l ≤ 16^q*∏ i ∈ range q, (Λ*Fintype.card I+i*γ) :=
  exists_tendsto_window_majorant_le E c q a fun σ =>
    sum_eqForm_cutProd_le_rising hE σ (fun m => cutAmp σ (c m))
      (fun m p hp => by
        by_contra h'
        exact hp (if_neg h'))
      (sum_cutAmp_mulVec_le σ c hΛ0 hΛ) hγ0 (sum_cutAmp_gamma_le σ c hγ0 hγ) q

end Rising


section Amplitudes
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Unitary conjugation preserves the Hilbert–Schmidt square. -/
theorem frobSq_unitary_conj {V : SpinMatrix S} (hV : V ∈ unitary (SpinMatrix S))
    (N : SpinMatrix S) : frobSq (V*N*star V) = frobSq N := by
  have hVV : star V*V = 1 := Unitary.star_mul_self_of_mem hV
  apply Complex.ofReal_injective
  rw [ofReal_frobSq_eq_trace, ofReal_frobSq_eq_trace]
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star V) V, hVV, Matrix.one_mul, Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]
  rw [hVV, Matrix.mul_one]

/-- Rows of a unitary have unit length. -/
theorem sum_normSq_row {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S)) (j : S → Bool) :
    ∑ k, ‖U j k‖^2 = 1 := by
  rw [← sum_normSq_col (Unitary.star_mem hU) j]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.star_apply, norm_star]

/-- **Full Pauli Parseval in a unitary frame.** For unitaries V, P̃ and |y_k| ≤ 1, the matrix
elements ∑_j conj(c_j) ∑_k (V^* W V)_{kj} P̃_{jk} y_k = tr(W V N V^*), N_{jk} = conj(c_j) P̃_{jk} y_k,
have total square over all Pauli words W at most 2^{|S|} ‖c‖². -/
theorem sum_frame_gamma_le {V : SpinMatrix S} (hV : V ∈ unitary (SpinMatrix S))
    {Pt : SpinMatrix S} (hPt : Pt ∈ unitary (SpinMatrix S)) (c y : (S → Bool) → ℂ)
    (hy : ∀ k, ‖y k‖ ≤ 1) :
    ∑ W : S → Option (Fin 3),
      ‖∑ j, conj (c j)*∑ k, (star V*finitePauliMatrix W*V) k j*Pt j k*y k‖^2 ≤
        (2:ℝ)^Fintype.card S*∑ j, ‖c j‖^2 := by
  set N : SpinMatrix S := Matrix.of fun j k => conj (c j)*Pt j k*y k with hN
  have hX (W : S → Option (Fin 3)) :
      ∑ j, conj (c j)*∑ k, (star V*finitePauliMatrix W*V) k j*Pt j k*y k =
        (2:ℂ)^Fintype.card S*pauliCoeff (V*N*star V) W := by
    rw [pauliCoeff_eq_trace, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    have htr : trace (finitePauliMatrix W*(V*N*star V)) =
        trace (star V*finitePauliMatrix W*V*N) := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (star V)]
      simp only [Matrix.mul_assoc]
    have hexp : trace (star V*finitePauliMatrix W*V*N) =
        ∑ k, ∑ j, (star V*finitePauliMatrix W*V) k j*N j k := by
      simp only [Matrix.trace, Matrix.diag]
      exact sum_congr rfl fun k _ => Matrix.mul_apply
    rw [htr, hexp, Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    ring
  have hfrob : frobSq N ≤ ∑ j, ‖c j‖^2 := by
    unfold frobSq
    refine sum_le_sum fun j _ => ?_
    calc ∑ k, ‖N j k‖^2 = ∑ k, ‖c j‖^2*(‖Pt j k‖^2*‖y k‖^2) :=
          sum_congr rfl fun k _ => by
            simp only [hN, Matrix.of_apply, norm_mul, RCLike.norm_conj, mul_pow]
            ring
      _ ≤ ∑ k, ‖c j‖^2*‖Pt j k‖^2 := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hy k)))
          (sq_nonneg _)
      _ = ‖c j‖^2 := by rw [← mul_sum, sum_normSq_row hPt, mul_one]
  calc _ = ∑ W : S → Option (Fin 3), (2:ℝ)^Fintype.card S*((2:ℝ)^Fintype.card S*
        ‖pauliCoeff (V*N*star V) W‖^2) := by
        refine sum_congr rfl fun W _ => ?_
        rw [hX W, norm_mul, mul_pow, norm_pow, Complex.norm_ofNat]
        ring
    _ = (2:ℝ)^Fintype.card S*((2:ℝ)^Fintype.card S*
        ∑ W : S → Option (Fin 3), ‖pauliCoeff (V*N*star V) W‖^2) := by rw [mul_sum, mul_sum]
    _ = (2:ℝ)^Fintype.card S*frobSq N := by
        rw [sum_normSq_pauliCoeff, frobSq_unitary_conj hV]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrob (by positivity)

/-- **Pointwise operator bound for one word inside L.** For |y_k| ≤ 1,
∑_{Q'} |∑_j conj(c_j) ∑_k a_{Q,Q'}(j,k) y_k|² ≤ 2^{-|S|} ‖c‖², whatever the probe A. -/
theorem sum_imageAmp_gamma_le {H : SpinMatrix S} (hH : H.IsHermitian) {P : SpinMatrix S}
    (hP : P ∈ unitary (SpinMatrix S)) (A : Finset S) (c y : (S → Bool) → ℂ)
    (hy : ∀ k, ‖y k‖ ≤ 1) :
    ∑ Q' : {s // s ∈ A} → Option (Fin 3),
      ‖∑ j, conj (c j)*∑ k, imageAmp hH P (extendWord A Q') (j, k)*y k‖^2 ≤
        ((2:ℝ)^Fintype.card S)⁻¹*∑ j, ‖c j‖^2 := by
  have hV : (hH.eigenvectorUnitary : SpinMatrix S) ∈ unitary (SpinMatrix S) :=
    hH.eigenvectorUnitary.2
  have hPt : star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S) ∈
      unitary (SpinMatrix S) := mul_mem (mul_mem (Unitary.star_mem hV) hP) hV
  have hc : ‖((2:ℂ)^Fintype.card S)⁻¹‖ = ((2:ℝ)^Fintype.card S)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  have hterm (W : S → Option (Fin 3)) :
      ‖∑ j, conj (c j)*∑ k, imageAmp hH P W (j, k)*y k‖^2 = ((2:ℝ)^Fintype.card S)⁻¹^2*
        ‖∑ j, conj (c j)*∑ k, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
          (hH.eigenvectorUnitary : SpinMatrix S)) k j*(star (hH.eigenvectorUnitary : SpinMatrix S)*
            P*(hH.eigenvectorUnitary : SpinMatrix S)) j k*y k‖^2 := by
    have h : ∑ j, conj (c j)*∑ k, imageAmp hH P W (j, k)*y k = ((2:ℂ)^Fintype.card S)⁻¹*
        ∑ j, conj (c j)*∑ k, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
          (hH.eigenvectorUnitary : SpinMatrix S)) k j*(star (hH.eigenvectorUnitary : SpinMatrix S)*
            P*(hH.eigenvectorUnitary : SpinMatrix S)) j k*y k := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [imageAmp_mulVec_eq]
      ring
    rw [h, norm_mul, mul_pow, hc]
  calc _ ≤ ∑ W : S → Option (Fin 3), ‖∑ j, conj (c j)*∑ k, imageAmp hH P W (j, k)*y k‖^2 :=
        sum_extendWord_le (A := A)
          (fun W => ‖∑ j, conj (c j)*∑ k, imageAmp hH P W (j, k)*y k‖^2) fun W => by positivity
    _ = ((2:ℝ)^Fintype.card S)⁻¹^2*∑ W : S → Option (Fin 3),
        ‖∑ j, conj (c j)*∑ k, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
          (hH.eigenvectorUnitary : SpinMatrix S)) k j*(star (hH.eigenvectorUnitary : SpinMatrix S)*
            P*(hH.eigenvectorUnitary : SpinMatrix S)) j k*y k‖^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun W _ => hterm W
    _ ≤ ((2:ℝ)^Fintype.card S)⁻¹^2*((2:ℝ)^Fintype.card S*∑ j, ‖c j‖^2) :=
        mul_le_mul_of_nonneg_left (sum_frame_gamma_le hV hPt c y hy) (by positivity)
    _ = _ := by field_simp

end Amplitudes

variable {n : ℕ}

private theorem card_coneWords_real (L : Finset (Fin n)) :
    (Fintype.card ({s // s ∈ L} → Option (Fin 3)) : ℝ) = 4^L.card := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]
  push_cast
  ring

/-- **Pointwise operator bound for the light-cone amplitudes.** For |y_k| ≤ 1,
∑_m |∑_j conj(c_j) ∑_k a_m(j,k) y_k|² ≤ 4^{|L|} 2^{-K} ‖c‖², independently of the probe A. -/
theorem sum_coneAmp_gamma_le (H : selfAdjoint (Register n)) (L A : Finset (Fin n))
    (c y : (Fin n → Bool) → ℂ) (hy : ∀ k, ‖y k‖ ≤ 1) :
    ∑ m : WordPair L A, ‖∑ j, conj (c j)*∑ k, coneAmp H L A m (j, k)*y k‖^2 ≤
      (4:ℝ)^L.card/2^n*∑ j, ‖c j‖^2 := by
  have hrow (Q : {s // s ∈ L} → Option (Fin 3)) :
      ∑ Q' : {s // s ∈ A} → Option (Fin 3),
        ‖∑ j, conj (c j)*∑ k, coneAmp H L A (Q, Q') (j, k)*y k‖^2 ≤
          ((2:ℝ)^n)⁻¹*∑ j, ‖c j‖^2 := by
    have h := sum_imageAmp_gamma_le H.2.isHermitian
      (finitePauliMatrix_mem_unitary (extendWord L Q)) A c y hy
    rw [Fintype.card_fin] at h
    simp only [coneAmp]
    exact h
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun Q _ => hrow Q).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, card_coneWords_real]
  field_simp

/-- **Rising moment bound on fits.** With the R-thickening of L inside A and
τ = (4^{|L|}(1 - 4ε²) - 2^{|L|+1})/2 > 0, fits of spread R occupy eventually less than any
b above 16^q ∏_{i<q} (4^{|L|} 2^{|A|-K} + i 4^{|L|} 2^{-K}) / τ^q of the window. -/
theorem spreadFraction_eventually_lt_rising (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ}
    {L A : Finset (Fin n)} (hLA : thicken R L ⊆ A) {ε : ℝ}
    (hτ : 2*2^L.card < (4:ℝ)^L.card*(1-4*ε^2)) (q : ℕ) (a : ℝ) {b : ℝ}
    (hb : 16^q*(∏ i ∈ range q, ((4:ℝ)^L.card*(2^A.card/2^n)+i*((4:ℝ)^L.card/2^n)))/
      (((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2)^q < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  set τ : ℝ := ((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2 with hτdef
  have hτ0 : 0 < τ := by rw [hτdef]; linarith
  have hfit : ∀ t ∈ spreadVisitSet H R ε, τ^q ≤
      momentMajorant H.2.isHermitian.eigenvalues (coneAmp H L A) q t := by
    intro t ht
    have h1 := le_lightConeWeight H hLA ht
    have h2 := lightConeWeight_le H L A t
    have hF : τ ≤ ∑ m, ‖offSum H.2.isHermitian.eigenvalues (coneAmp H L A m) t‖^2 := by
      rw [hτdef]
      linarith
    exact (pow_le_pow_left₀ hτ0.le hF q).trans (pow_sum_normSq_offSum_le _ _ q t)
  obtain ⟨l, hl, hle⟩ := exists_tendsto_window_majorant_rising hmax (coneAmp H L A)
    (by positivity : (0:ℝ) ≤ (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2)
    (sum_coneAmp_mulVec_le H L A) (by positivity : (0:ℝ) ≤ (4:ℝ)^L.card/2^n)
    (fun y hy c' => sum_coneAmp_gamma_le H L A c' y hy) q a
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have hΛD : (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2*Fintype.card (Fin n → Bool) =
      (4:ℝ)^L.card*(2^A.card/2^n) := by
    rw [hcard]
    field_simp
  have hlt : l/τ^q < b := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pow_pos hτ0 q).le) hb
    rw [← hΛD]
    exact hle
  filter_upwards [(hl.div_const (τ^q)).eventually_lt_const hlt, eventually_gt_atTop a]
    with T hT hTa
  exact (spreadFraction_le_of_le H (continuous_momentMajorant _ _ q)
    (momentMajorant_nonneg _ _ q) (pow_pos hτ0 q) hfit hTa).trans_lt hT

private theorem rising_arith {R q : ℕ} {ε : ℝ} (h : 128*(4*2^R+(q:ℝ)) ≤ 2^n*(1-8*ε^2)) :
    16^q*(∏ i ∈ range q, ((4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n)))/
      (((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2)^q ≤ (1/2)^q := by
  have hv : (0:ℝ) < 2^n := by positivity
  have h0 : (0:ℝ) < 128*(4*2^R+q) := by positivity
  have hw : 0 < 1-8*ε^2 := by nlinarith
  have hden : ((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2 = 4*(1-8*ε^2) := by ring
  have hfac : ∀ i ∈ range q, (4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n) ≤ 16*(4*2^R+q)/2^n := by
    intro i hi
    have hi' : (i:ℝ) ≤ q := by exact_mod_cast (mem_range.mp hi).le
    have he : (4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n) = 16*(4*2^R+i)/2^n := by
      rw [pow_add]
      ring
    rw [he]
    gcongr
  have hprod : ∏ i ∈ range q, ((4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n)) ≤
      (16*(4*2^R+(q:ℝ))/2^n)^q :=
    calc _ ≤ ∏ _i ∈ range q, 16*(4*2^R+(q:ℝ))/2^n :=
          prod_le_prod (fun i _ => by positivity) hfac
      _ = _ := by rw [prod_const, card_range]
  rw [hden, div_le_iff₀ (pow_pos (by linarith) q)]
  calc 16^q*∏ i ∈ range q, ((4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n)) ≤
        16^q*(16*(4*2^R+(q:ℝ))/2^n)^q := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (256*(4*2^R+(q:ℝ))/2^n)^q := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ (2*(1-8*ε^2))^q := by
        refine pow_le_pow_left₀ (by positivity) ?_ q
        rw [div_le_iff₀ hv]
        nlinarith
    _ = (1/2)^q*(4*(1-8*ε^2))^q := by
        rw [← mul_pow]
        congr 1
        ring

/-- **The two-site rising tail.** If R + 2 ≤ K and 128 (4·2^R + q) ≤ 2^K (1 - 8ε²), fits of
spread R occupy eventually less than any b above 2^{-q} of the window [a, T], for every
Hamiltonian with maximally projective energies. -/
theorem spreadFraction_eventually_lt_two_site_rising (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R q : ℕ}
    (h : R+2 ≤ n) {ε : ℝ} (hqR : 128*(4*2^R+(q:ℝ)) ≤ 2^n*(1-8*ε^2)) (a : ℝ)
    {b : ℝ} (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  have hL := card_firstSites (n := n) (m := 2) (by omega)
  have hA : (firstSites n (n-(n-(R+2)))).card = R+2 := by
    rw [card_firstSites (by omega)]
    omega
  have hv : (0:ℝ) < 2^n := by positivity
  have h0 : (0:ℝ) < 128*(4*2^R+q) := by positivity
  have hw : 0 < 1-8*ε^2 := by nlinarith
  refine spreadFraction_eventually_lt_rising H hmax
    (thicken_firstSites_subset (m := 2) (d := n-(R+2)) (by omega)) ?_ q a ?_
  · rw [hL]
    nlinarith
  · rw [hL, hA]
    exact (rising_arith hqR).trans_lt hb

private theorem uniform_arith {R d : ℕ} (hR : R ≤ d) {ε : ℝ} (hε : ε^2 ≤ 1/64) :
    128*(4*2^R+((2^(d+3) : ℕ) : ℝ)) ≤ 2^(d+11)*(1-8*ε^2) := by
  have hx : (0:ℝ) < 2^d := by positivity
  have h2R : (2:ℝ)^R ≤ 2^d := pow_le_pow_right₀ (by norm_num) hR
  have hxε : (2:ℝ)^d*ε^2 ≤ 2^d*(1/64) := mul_le_mul_of_nonneg_left hε hx.le
  push_cast
  rw [show (2:ℝ)^(d+3) = 2^d*8 by ring, show (2:ℝ)^(d+11) = 2^d*2048 by ring]
  nlinarith

/-- **The flat plateau.** If R + 11 ≤ K and ε² ≤ 1/64, the ε-fits of spread R occupy
eventually less than any b above 2^{-2^{K-8}} of the window [a, T], for every Hamiltonian with
maximally projective energies: every sub-maximal spread is doubly exponentially rare in K,
uniformly in the deficit. -/
theorem spreadFraction_eventually_lt_uniform (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ} (h : R+11 ≤ n)
    {ε : ℝ} (hε : ε^2 ≤ 1/64) (a : ℝ) {b : ℝ} (hb : (1/2:ℝ)^(2^(n-8)) < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  obtain ⟨d, hd⟩ : ∃ d, n = d+11 := ⟨n-11, by omega⟩
  have h8 : n-8 = d+3 := by omega
  rw [h8] at hb
  refine spreadFraction_eventually_lt_two_site_rising H hmax (by omega) ?_ a hb
  rw [hd]
  exact uniform_arith (by omega) hε

/-- **Returns to a sub-maximal spread.** If R + 11 ≤ K, ε² ≤ 1/144 and ‖H‖δ ≤ ε, then in all
long windows [a, T] every δ-separated family of ε-fit dates of spread R has fewer than
b(T - a + δ)/δ members, and the origins with such a fit within time w ≥ 0 have measure below
b(w + 2δ)(T - a + w + δ)/δ, for every b > 2^{-2^{K-8}}. -/
theorem spread_returns_uniform (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ} (h : R+11 ≤ n)
    {ε : ℝ} (hε : ε^2 ≤ 1/144) {δ : ℝ} (hδ : 0 < δ) (hHδ : ‖H.val‖*δ ≤ ε) {w : ℝ}
    (hw : 0 ≤ w) (a : ℝ) {b : ℝ} (hb : (1/2:ℝ)^(2^(n-8)) < b) :
    (∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ)) ∧
    ∀ᶠ T : ℝ in atTop, volume.real (earlyOrigins H R ε w a T)*δ < b*(w+2*δ)*(T-a+w+δ) := by
  have hε' : (3*ε/2)^2 ≤ 1/64 := by nlinarith
  have hev := eventually_card_separated_lt_of_tail H hδ hHδ a
    (spreadFraction_eventually_lt_uniform H hmax h hε' (a-δ/2) hb)
  exact ⟨hev, eventually_earlyOrigins_lt_of_card H hδ hw a hev⟩

/-- **The plateau is flat and two-sided.** If R + 11 ≤ K, 0 < ε, ε² ≤ 1/64, 0 < l below the
physical arc of ε and b > 2^{-2^{K-8}}, the ε-fits of spread R occupy eventually more than l^D
and less than b of the window [a, T], D = 2^K: the occupation of every spread from 0 to K - 11
is exp(-Θ(D)), the order of the returns to the identity. -/
theorem spreadFraction_two_sided (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ} (h : R+11 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε^2 ≤ 1/64) {l b : ℝ} (hl : 0 < l) (hlx : l < physicalArc ε)
    (hb : (1/2:ℝ)^(2^(n-8)) < b) (a : ℝ) :
    ∀ᶠ T : ℝ in atTop, l^(2^n) < spreadFraction H R ε a T ∧ spreadFraction H R ε a T < b := by
  have hε2 : ε < Real.sqrt 2 := by
    have h8 : ε ≤ 1/8 := by nlinarith
    have h1 : (1:ℝ) < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  obtain ⟨harc, htol⟩ := physicalArc_spec hε0 hε2
  have hD1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have hx1 : physicalArc ε ≤ 1 := by linarith only [harc.2]
  have hlow : l^(2^n) < zeroGateArcDensity (2^n) (physicalArc ε) :=
    calc l^(2^n) < (physicalArc ε)^(2^n) :=
          pow_lt_pow_left₀ hlx hl.le (Nat.one_le_iff_ne_zero.mp hD1)
      _ ≤ (physicalArc ε)^(2^n-1) := pow_le_pow_of_le_one harc.1.le hx1 (Nat.sub_le _ 1)
      _ ≤ ((2^n : ℕ) : ℝ)*(physicalArc ε)^(2^n-1) :=
          le_mul_of_one_le_left (pow_nonneg harc.1.le _) (by exact_mod_cast hD1)
  have hgt := spreadFraction_eventually_gt H hmax R ⟨harc.1.le, harc.2.le⟩ a (l^(2^n)) hlow
  rw [htol] at hgt
  filter_upwards [hgt, spreadFraction_eventually_lt_uniform H hmax h hε a hb] with T h1 h2
  exact ⟨h1, h2⟩

/-- **The flat plateau on the Gaussian chain.** Almost surely, on every prefix of K sites,
D = 2^K: fits of spread R with R + 2 ≤ K occupy eventually less than any b > 2^{-q} of the
window whenever 128 (4·2^R + q) ≤ 2^K (1 - 8ε²); for R + 11 ≤ K and 0 < ε ≤ 1/8 they occupy
more than l^D and less than any b > 2^{-2^{K-8}}, for every 0 < l below the physical arc; and
for ε ≤ 1/12 and ‖H‖δ ≤ ε the δ-separated returns to spread R number fewer than
b(T - a + δ)/δ for every b > 2^{-2^{K-8}}. -/
theorem gaussian_spread_plateau_flat :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      (∀ R q : ℕ, R+2 ≤ N → ∀ ε : ℝ, 128*(4*2^R+(q:ℝ)) ≤ 2^N*(1-8*ε^2) →
        ∀ a b : ℝ, (1/2:ℝ)^q < b → ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b) ∧
      (∀ R : ℕ, R+11 ≤ N → ∀ ε : ℝ, 0 < ε → ε^2 ≤ 1/64 → ∀ l b a : ℝ, 0 < l →
        l < physicalArc ε → (1/2:ℝ)^(2^(N-8)) < b → ∀ᶠ T : ℝ in atTop,
          l^(2^N) < spreadFraction H R ε a T ∧ spreadFraction H R ε a T < b) ∧
      ∀ R : ℕ, R+11 ≤ N → ∀ ε : ℝ, ε^2 ≤ 1/144 → ∀ δ : ℝ, 0 < δ → ‖H.val‖*δ ≤ ε →
        ∀ a b : ℝ, (1/2:ℝ)^(2^(N-8)) < b →
          ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℝ, (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc a T) →
            (∀ t ∈ F, ∀ u ∈ F, t ≠ u → δ ≤ |t-u|) → (F.card:ℝ)*δ < b*(T-a+δ) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H
  exact ⟨fun R q h ε hqR a b hb => spreadFraction_eventually_lt_two_site_rising H (hω k) h hqR a hb,
    fun R h ε hε0 hε l b a hl hlx hb => spreadFraction_two_sided H (hω k) h hε0 hε hl hlx hb a,
    fun R h ε hε δ hδ hHδ a b hb => (spread_returns_uniform H (hω k) h hε hδ hHδ le_rfl a hb).1⟩

#print axioms gaussian_spread_plateau_flat

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
