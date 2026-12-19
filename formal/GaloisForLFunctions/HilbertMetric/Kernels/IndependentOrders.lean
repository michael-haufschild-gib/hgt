import GaloisForLFunctions.HilbertMetric.Kernels.OmissionWidth

/-!
# Independent delays and the cost of preserving their order

Fix a depth N. Every strictly increasing integer function on delay
vectors with entries from zero to N has range spanning at least N
times their number. The same lower bound applies to losses under
any embedding of the corresponding polynomial families.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Box

def family (d : ι → ℕ) : Family ι where
  carrier := {x | ∀ i, (X:ℝ[X])^(d i) ∣ x i}
  zero_mem' i := dvd_zero _
  add_mem' hx hy i := dvd_add (hx i) (hy i)
  smul_mem' c _ hx i := by
    rw [Pi.smul_apply,Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hx i) _

theorem powers (d : ι → ℕ) : (fun i => (X:ℝ[X])^(d i)) ∈ family d := fun _ => dvd_refl _

theorem depth {d : ι → ℕ} (hd : ∀ i, d i ≤ N) : Depth N (family d) :=
  ⟨fun _ _ hx i => dvd_mul_of_dvd_right (hx i) _,
   fun _ i => dvd_mul_of_dvd_left (pow_dvd_pow _ (hd i)) _⟩

theorem powers_le {a b : ℕ} (h : (X:ℝ[X])^a ∣ X^b) : a ≤ b := by
  by_contra! hn
  have he := X_pow_dvd_iff.mp h b hn
  rw [coeff_X_pow,if_pos rfl] at he
  exact one_ne_zero he

theorem order (d e : ι → ℕ) : family d ≤ family e ↔ e ≤ d :=
  ⟨fun h i => powers_le (h (powers d) i),
    fun h _ hx i => dvd_trans (pow_dvd_pow _ (h i)) (hx i)⟩

theorem strict {d e : ι → ℕ} (h : d < e) : family e < family d :=
  lt_of_le_not_ge ((order _ _).mpr h.le) (fun hm => h.not_ge ((order _ _).mp hm))

variable [Fintype ι]

theorem span (f : (ι → ℕ) → ℕ)
    (hf : ∀ d e, (∀ i, e i ≤ N) → d < e → f d < f e) :
    f 0 + Fintype.card ι * N ≤ f (fun _ => N) := by
  classical
  have aux (n : ℕ) (d : ι → ℕ) (hd : ∀ i, d i ≤ N) (hn : ∑ i, d i = n) :
      f 0 + n ≤ f d := by
    induction n generalizing d with
    | zero =>
      rw [add_zero]
      by_cases he : d = 0
      · rw [he]
      exact (hf _ _ hd (lt_of_le_of_ne (fun _ => Nat.zero_le _) (Ne.symm he))).le
    | succ n ih =>
      have hex : ∃ i, d i ≠ 0 := by
        by_contra! h
        rw [Finset.sum_eq_zero (fun i _ => h i)] at hn
        omega
      obtain ⟨i,hi⟩ := hex
      let e : ι → ℕ := fun j => if j = i then d i-1 else d j
      have he : e < d := by
        apply Pi.lt_def.mpr
        refine ⟨fun j => ?_,i,?_⟩
        · by_cases hj : j = i
          · subst j; simp [e]
          · exact le_of_eq (if_neg hj)
        · simp only [e,if_pos rfl]
          omega
      have hs : ∑ j, d j = ∑ j, (e j + if j = i then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simp only [e,if_pos rfl,ite_true]
          omega
        · simp [e,hj]
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ i (fun _ => 1),
        if_pos (Finset.mem_univ _),hn] at hs
      have h1 := ih e (fun j => (he.le j).trans (hd j)) (Nat.succ.inj hs.symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 (hf e d hd he))
  exact aux _ _ (fun _ => le_rfl) (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul])

theorem represented [DecidableEq ι] (d : ι → ℕ) : Represents (delay d) (family d) := by
  intro x
  have he (y : VectorPolys ι) (i : ι) : (delay d *ᵥ y) i = X^(d i)*y i := by
    simp [delay,mulVec,dotProduct,diagonal_apply]
  constructor
  · intro hx
    choose y hy using (show ∀ i, X^(d i) ∣ x i from hx)
    exact ⟨y,funext fun i => (he _ _).trans (hy i).symm⟩
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,he y i⟩

theorem diagonal_metric [DecidableEq ι] {d : ι → ℕ} (h : ∀ i, d i ≤ N) :
    metric N (family d) = weights d :=
  (of_basis (depth h) (represented d) (delay_det _) (delay_inner _)).trans (delay_gram _)

end Box

end
end HilbertMetric.PolynomialFrame
