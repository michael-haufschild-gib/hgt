import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutation traces and the rising factorial

For matrices M_0, …, M_{q-1} on a finite set and a permutation π of [q] the permutation trace
∑_j ∏_i M_i(j_i, j_{π i}) is the product, over the cycles of π, of the traces of the products
of the M_i along each cycle. Summed over all π it obeys the recursion of the element 0: either
0 is a fixed point, which splits off the factor tr M_0, or 0 sits before some position x, which
merges M_0 into M_x. For powers of one matrix G with |tr G^{b+1}| ≤ γ^b T this gives

  |∑_π ∑_j ∏_i G^{a_i+1}(j_i, j_{π i})| ≤ ∏_{i<q} (T + iγ) · γ^{∑ a_i},

the moment bound of a Gaussian quadratic form, E (g^* G g)^q = ∑_π ∏_cycles tr G^{|c|}.

For a Gram matrix G = ∑_m u_m u_m^* whose quadratic form is at most γ ‖c‖², every eigenvalue
lies in [0, γ], so |tr G^{b+1}| ≤ γ^b tr G.
-/

open Finset Matrix
open scoped ComplexConjugate

namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
noncomputable section

section PermTrace
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The permutation trace ∑_j ∏_i M_i(j_i, j_{π i}). -/
def permTrace {q : ℕ} (M : Fin q → Matrix S S ℂ) (π : Equiv.Perm (Fin q)) : ℂ :=
  ∑ j : Fin q → S, ∏ i, M i (j i) (j (π i))

omit [DecidableEq S] in
private theorem sum_cons {q : ℕ} {β : Type*} [AddCommMonoid β] (F : (Fin (q+1) → S) → β) :
    ∑ j, F j = ∑ j0 : S, ∑ j' : Fin q → S, F (Fin.cons j0 j') := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq S] in
/-- A fixed point 0 splits off the trace of M_0. -/
theorem permTrace_decomposeFin_zero {q : ℕ} (M : Fin (q+1) → Matrix S S ℂ)
    (e : Equiv.Perm (Fin q)) :
    permTrace M (Equiv.Perm.decomposeFin.symm (0, e)) =
      (M 0).trace*permTrace (fun i => M i.succ) e := by
  unfold permTrace
  rw [sum_cons, Matrix.trace, Finset.sum_mul_sum]
  refine sum_congr rfl fun j0 _ => sum_congr rfl fun j' _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ, Matrix.diag_apply]

omit [DecidableEq S] in
/-- Inserting 0 before the position e x merges M_0 into M_x. -/
theorem permTrace_decomposeFin_succ {q : ℕ} (M : Fin (q+1) → Matrix S S ℂ)
    (e : Equiv.Perm (Fin q)) (x : Fin q) :
    permTrace M (Equiv.Perm.decomposeFin.symm ((e x).succ, e)) =
      permTrace (Function.update (fun i => M i.succ) x (M x.succ*M 0)) e := by
  unfold permTrace
  rw [sum_cons, Finset.sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  have hval (j0 : S) (y : Fin q) :
      (Fin.cons j0 j' : Fin (q+1) → S) (Equiv.Perm.decomposeFin.symm ((e x).succ, e) y.succ) =
        if y = x then j0 else j' (e y) := by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    by_cases hy : y = x
    · subst hy
      rw [Equiv.swap_apply_right, Fin.cons_zero, if_pos rfl]
    · have hne : (e y).succ ≠ (e x).succ := fun h => hy (e.injective (Fin.succ_injective _ h))
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne, Fin.cons_succ, if_neg hy]
  have hx : ∀ f : Fin q → ℂ, ∏ y, f y = f x*∏ y ∈ univ \ {x}, f y := fun f =>
    Finset.prod_eq_mul_prod_sdiff_singleton x f fun h => absurd (mem_univ x) h
  have hterm (j0 : S) : ∏ i, M i ((Fin.cons j0 j' : Fin (q+1) → S) i)
      ((Fin.cons j0 j' : Fin (q+1) → S) (Equiv.Perm.decomposeFin.symm ((e x).succ, e) i)) =
      M x.succ (j' x) j0*M 0 j0 (j' (e x))*∏ y ∈ univ \ {x}, M y.succ (j' y) (j' (e y)) := by
    rw [Fin.prod_univ_succ]
    simp only [hval, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero, Fin.cons_succ]
    rw [hx]
    have hrest : ∏ y ∈ univ \ {x}, M y.succ (j' y) (if y = x then j0 else j' (e y)) =
        ∏ y ∈ univ \ {x}, M y.succ (j' y) (j' (e y)) :=
      prod_congr rfl fun y hy => by
        have hyx : y ≠ x := by simpa using hy
        rw [if_neg hyx]
    rw [if_pos rfl, hrest]
    ring
  rw [sum_congr rfl fun j0 _ => hterm j0, ← Finset.sum_mul, ← Matrix.mul_apply, hx]
  congr 1
  · rw [Function.update_self]
  · exact prod_congr rfl fun y hy => by
      have hyx : y ≠ x := by simpa using hy
      rw [Function.update_of_ne hyx]

omit [DecidableEq S] in
/-- **Recursion of the permutation traces.** -/
theorem sum_permTrace_succ {q : ℕ} (M : Fin (q+1) → Matrix S S ℂ) :
    ∑ σ : Equiv.Perm (Fin (q+1)), permTrace M σ =
      (M 0).trace*∑ e : Equiv.Perm (Fin q), permTrace (fun i => M i.succ) e +
        ∑ x : Fin q, ∑ e : Equiv.Perm (Fin q),
          permTrace (Function.update (fun i => M i.succ) x (M x.succ*M 0)) e := by
  rw [← (Equiv.Perm.decomposeFin (n := q)).symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  congr 1
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun e _ => permTrace_decomposeFin_zero M e
  · calc ∑ k : Fin q, ∑ e : Equiv.Perm (Fin q),
          permTrace M (Equiv.Perm.decomposeFin.symm (k.succ, e))
        = ∑ e : Equiv.Perm (Fin q), ∑ k : Fin q,
          permTrace M (Equiv.Perm.decomposeFin.symm (k.succ, e)) := Finset.sum_comm
      _ = ∑ e : Equiv.Perm (Fin q), ∑ x : Fin q,
          permTrace M (Equiv.Perm.decomposeFin.symm ((e x).succ, e)) :=
          sum_congr rfl fun e _ => (Equiv.sum_comp e
            fun k : Fin q => permTrace M (Equiv.Perm.decomposeFin.symm (k.succ, e))).symm
      _ = ∑ e : Equiv.Perm (Fin q), ∑ x : Fin q,
          permTrace (Function.update (fun i => M i.succ) x (M x.succ*M 0)) e :=
          sum_congr rfl fun e _ => sum_congr rfl fun x _ => permTrace_decomposeFin_succ M e x
      _ = _ := Finset.sum_comm

/-- **Rising factorial bound.** If |tr G^{b+1}| ≤ γ^b T for every b, then
|∑_π permTrace (G^{a_i+1})_i π| ≤ ∏_{i<q} (T + iγ) · γ^{∑ a_i}. -/
theorem norm_sum_permTrace_pow_le (G : Matrix S S ℂ) {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    (htr : ∀ b : ℕ, ‖(G^(b+1)).trace‖ ≤ γ^b*T) :
    ∀ (q : ℕ) (a : Fin q → ℕ), ‖∑ e : Equiv.Perm (Fin q), permTrace (fun i => G^(a i+1)) e‖ ≤
      (∏ i ∈ range q, (T+i*γ))*γ^(∑ i, a i) := by
  intro q
  induction q with
  | zero =>
    intro a
    simp [permTrace]
  | succ q ih =>
    intro a
    rw [sum_permTrace_succ]
    have hupd (x : Fin q) : Function.update (fun i : Fin q => G^(a i.succ+1)) x
        (G^(a x.succ+1)*G^(a 0+1)) =
        fun i => G^(Function.update (fun i : Fin q => a i.succ) x (a x.succ+a 0+1) i+1) := by
      funext i
      by_cases hi : i = x
      · subst hi
        rw [Function.update_self, Function.update_self, ← pow_add]
        congr 1
        ring
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hsum (x : Fin q) :
        ∑ i, Function.update (fun i : Fin q => a i.succ) x (a x.succ+a 0+1) i =
          (∑ i : Fin q, a i.succ)+a 0+1 := by
      rw [Finset.sum_update_of_mem (mem_univ x), Finset.sum_eq_add_sum_sdiff_singleton x
        (fun i : Fin q => a i.succ) fun h => absurd (mem_univ x) h]
      omega
    have hP : 0 ≤ ∏ i ∈ range q, (T+i*γ) := prod_nonneg fun i _ => by positivity
    simp only [hupd]
    calc _ ≤ ‖(G^(a 0+1)).trace‖*‖∑ e : Equiv.Perm (Fin q),
            permTrace (fun i => G^(a i.succ+1)) e‖+
          ∑ x : Fin q, ‖∑ e : Equiv.Perm (Fin q),
            permTrace (fun i => G^(Function.update (fun i : Fin q => a i.succ) x
              (a x.succ+a 0+1) i+1)) e‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_sum_le _ _))
      _ ≤ (γ^(a 0)*T)*((∏ i ∈ range q, (T+i*γ))*γ^(∑ i : Fin q, a i.succ))+
          ∑ _x : Fin q, (∏ i ∈ range q, (T+i*γ))*γ^((∑ i : Fin q, a i.succ)+a 0+1) :=
          add_le_add (mul_le_mul (htr _) (ih fun i : Fin q => a i.succ) (norm_nonneg _)
            (by positivity))
            (sum_le_sum fun x _ => (ih _).trans_eq (by rw [hsum x]))
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, prod_range_succ,
            Fin.sum_univ_succ]
          ring

end PermTrace

section Gram
variable {S : Type*} [Fintype S] [DecidableEq S] {M : Type*} [Fintype M]

/-- The Gram matrix ∑_m u_m u_m^*. -/
def gram (u : M → S → ℂ) : Matrix S S ℂ := Matrix.of fun a b => ∑ m, u m a*conj (u m b)

omit [Fintype S] [DecidableEq S] in
theorem gram_isHermitian (u : M → S → ℂ) : (gram u).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, gram, of_apply, star_sum, star_mul', RCLike.star_def,
    Complex.conj_conj]
  exact sum_congr rfl fun m _ => mul_comm _ _

omit [DecidableEq S] in
/-- The quadratic form of a Gram matrix is ∑_m |⟨c, u_m⟩|². -/
theorem star_dotProduct_gram_mulVec (u : M → S → ℂ) (c : S → ℂ) :
    star c ⬝ᵥ (gram u *ᵥ c) = ∑ m, ((‖∑ a, conj (c a)*u m a‖^2 : ℝ) : ℂ) := by
  have h (m : M) : ((‖∑ a, conj (c a)*u m a‖^2 : ℝ) : ℂ) =
      ∑ a, ∑ b, conj (c a)*(u m a*conj (u m b))*c b := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_conj]
    ring
  calc star c ⬝ᵥ (gram u *ᵥ c) = ∑ a, ∑ b, ∑ m, conj (c a)*(u m a*conj (u m b))*c b := by
        simp only [dotProduct, mulVec, gram, of_apply, Pi.star_apply, RCLike.star_def, mul_sum,
          sum_mul]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun m _ => by ring
    _ = ∑ a, ∑ m, ∑ b, conj (c a)*(u m a*conj (u m b))*c b :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ m, ∑ a, ∑ b, conj (c a)*(u m a*conj (u m b))*c b := Finset.sum_comm
    _ = _ := by simp only [h]

/-- The trace of a power of a Hermitian matrix is the power sum of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues {G : Matrix S S ℂ} (hG : G.IsHermitian) (k : ℕ) :
    (G^k).trace = ∑ i, ((hG.eigenvalues i : ℂ))^k := by
  conv_lhs => rw [hG.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl

/-- Eigenvalues of a Gram matrix with quadratic form at most γ‖c‖² lie in [0, γ]. -/
theorem gram_eigenvalues_mem (u : M → S → ℂ) {γ : ℝ}
    (hγ : ∀ c : S → ℂ, ∑ m, ‖∑ a, conj (c a)*u m a‖^2 ≤ γ*∑ a, ‖c a‖^2) (i : S) :
    0 ≤ (gram_isHermitian u).eigenvalues i ∧ (gram_isHermitian u).eigenvalues i ≤ γ := by
  set hG := gram_isHermitian u
  obtain ⟨v, hv⟩ : ∃ v : S → ℂ, v = (hG.eigenvectorBasis i).ofLp := ⟨_, rfl⟩
  have hmv : gram u *ᵥ v = hG.eigenvalues i • v := by
    rw [hv]
    exact hG.mulVec_eigenvectorBasis i
  have hn : ∑ a, ‖v a‖^2 = 1 := by
    have h1 : ‖hG.eigenvectorBasis i‖ = 1 := (hG.eigenvectorBasis.orthonormal).1 i
    rw [EuclideanSpace.norm_eq, ← hv] at h1
    have h2 := congrArg (·^2) h1
    simp only [one_pow] at h2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact h2
  have hself : star v ⬝ᵥ v = 1 := by
    have h3 : star v ⬝ᵥ v = ((∑ a, ‖v a‖^2 : ℝ) : ℂ) := by
      push_cast
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
      exact sum_congr rfl fun a _ => by rw [mul_comm, Complex.mul_conj']
    rw [h3, hn, Complex.ofReal_one]
  have hq : star v ⬝ᵥ (gram u *ᵥ v) = ((hG.eigenvalues i : ℝ) : ℂ) := by
    rw [hmv, dotProduct_smul, hself, Complex.real_smul, mul_one]
  rw [star_dotProduct_gram_mulVec] at hq
  have hreal : (hG.eigenvalues i) = ∑ m, ‖∑ a, conj (v a)*u m a‖^2 := by
    apply Complex.ofReal_injective
    rw [← hq]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [hreal]
    positivity
  · rw [hreal]
    have := hγ v
    rw [hn, mul_one] at this
    exact this

/-- **Trace powers of a Gram matrix.** If ∑_m |⟨c, u_m⟩|² ≤ γ ‖c‖² for every c, then
|tr G^{b+1}| ≤ γ^b ∑_m ‖u_m‖². -/
theorem norm_trace_gram_pow_le (u : M → S → ℂ) {γ : ℝ}
    (hγ : ∀ c : S → ℂ, ∑ m, ‖∑ a, conj (c a)*u m a‖^2 ≤ γ*∑ a, ‖c a‖^2) (b : ℕ) :
    ‖((gram u)^(b+1)).trace‖ ≤ γ^b*∑ m, ∑ a, ‖u m a‖^2 := by
  set hG := gram_isHermitian u
  have hmem := gram_eigenvalues_mem u hγ
  have htr : ∑ i, hG.eigenvalues i = ∑ m, ∑ a, ‖u m a‖^2 := by
    apply Complex.ofReal_injective
    have h1 := trace_pow_eq_sum_eigenvalues hG 1
    simp only [pow_one] at h1
    push_cast
    rw [← h1, Finset.sum_comm]
    simp only [Matrix.trace, diag_apply, gram, of_apply]
    exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => by rw [Complex.mul_conj']
  rw [trace_pow_eq_sum_eigenvalues hG, ← htr, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem i).1, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hmem i).1 (hmem i).2 b) (hmem i).1

end Gram

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
