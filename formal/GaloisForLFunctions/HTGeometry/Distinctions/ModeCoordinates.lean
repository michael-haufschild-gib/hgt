import GaloisForLFunctions.HTGeometry.Distinctions.ModeResolution

/-!
# Spectral coordinates of anonymous kernels

Addition of kernels adds the mode weights, composition multiplies
them and reversal conjugates them. The mode weights are unique
and range independently over all values.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def SymmetricBetween (K : Matrix (State X k) (State X i) ℂ) : Prop :=
  ∀ (e : Equiv.Perm X) s t, K (relabel k e s) (relabel i e t) = K s t

omit [Fintype X] in
theorem inc_symmetric : SymmetricBetween (inc X k i) := by
  intro e s t
  rw [inc_at,inc_at]
  have h : (relabel i e t).val ⊆ (relabel k e s).val ↔ t.val ⊆ s.val :=
    map_subset_map (f := e.symm.toEmbedding)
  simp only [h]

omit [Fintype X] [DecidableEq X] in
theorem SymmetricBetween.adj {K : Matrix (State X k) (State X i) ℂ}
    (h : SymmetricBetween K) : SymmetricBetween Kᴴ := by
  intro e s t
  rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,h]

omit [DecidableEq X] in
theorem SymmetricBetween.mul {K : Matrix (State X k) (State X i) ℂ}
    {B : Matrix (State X i) (State X j) ℂ}
    (h : SymmetricBetween K) (r : SymmetricBetween B) : SymmetricBetween (K * B) := by
  intro e s t
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (relabel i e)
    (fun z => K (relabel k e s) z * B z (relabel j e t))]
  apply sum_congr rfl
  intro z _
  rw [h,r]

theorem invariant_carry {P : Kernel X k} (p : Invariant P) (i : ℕ) :
    Invariant (carry i P) := by
  have q : SymmetricBetween (raise X k) := inc_symmetric
  have a : SymmetricBetween P := p
  intro e s t
  rw [carry,Matrix.smul_apply,Matrix.smul_apply,((q.mul a).mul q.adj) e]

theorem invariant_modes (X : Type*) [Fintype X] [DecidableEq X] (k i : ℕ) :
    Invariant (modes X k i) := by
  induction k generalizing i with
  | zero =>
    intro e s t
    simp only [modes,Matrix.one_apply,Equiv.apply_eq_iff_eq]
  | succ k ih =>
    by_cases l : i ≤ k
    · rw [modes_old l]; exact invariant_carry (ih i) i
    intro e s t
    simp only [modes,if_neg l,Matrix.sub_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
      Matrix.sum_apply]
    exact congrArg (fun z : ℂ => (if s = t then 1 else 0) - z)
      (sum_congr rfl fun j _ => invariant_carry (ih j) j e s t)

def mix (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (a : ℕ → ℂ) :=
  ∑ i ∈ range (k+1), a i • modes X k i

variable {a b : ℕ → ℂ} {M N : Kernel X k}

theorem invariant_mix : Invariant (mix X k a) := by
  intro e s t
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,invariant_modes _ _ _ e]

theorem mix_eval (m : 2*k ≤ Fintype.card X) (l : i ≤ k) (a : ℕ → ℂ) :
    mix X k a * modes X k i = a i • modes X k i := by
  rw [mix,Matrix.sum_mul,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le l)),
    Matrix.smul_mul,idempotent m l]
  intro j h n
  rw [Matrix.smul_mul,orthogonal m (Nat.le_of_lt_succ (mem_range.mp h)) l n,smul_zero]

theorem by_modes (h : ∀ i ≤ k, M * modes X k i = a i • modes X k i) : M = mix X k a := by
  calc
    _ = M * ∑ i ∈ range (k+1), modes X k i := by rw [resolution,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      exact sum_congr rfl fun _ g => h _ (Nat.le_of_lt_succ (mem_range.mp g))

theorem mix_eq (m : 2*k ≤ Fintype.card X) :
    mix X k a = mix X k b ↔ ∀ i ≤ k, a i = b i := by
  constructor
  · intro h i l
    have e := mix_eval m l a
    rw [h,mix_eval m l b] at e
    exact scalar_eq e.symm (modes_ne m l)
  intro h
  exact sum_congr rfl fun i g => by rw [h i (Nat.le_of_lt_succ (mem_range.mp g))]

theorem mix_one (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    mix X k (fun _ => 1) = 1 := by
  simp only [mix,one_smul,resolution]

theorem mix_mul (m : 2*k ≤ Fintype.card X) (a b : ℕ → ℂ) :
    mix X k a * mix X k b = mix X k (fun i => a i * b i) := by
  apply by_modes
  intro i l
  rw [Matrix.mul_assoc,mix_eval m l,Matrix.mul_smul,mix_eval m l,smul_smul,mul_comm]

theorem mix_add (a b : ℕ → ℂ) :
    mix X k a + mix X k b = mix X k (fun i => a i + b i) := by
  simp only [mix,add_smul,sum_add_distrib]

theorem mix_star (a : ℕ → ℂ) :
    (mix X k a)ᴴ = mix X k (fun i => star (a i)) := by
  simp only [mix,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,modes_star]

theorem mix_trace (m : 2*k ≤ Fintype.card X) (a : ℕ → ℂ) :
    (mix X k a).trace =
      ∑ i ∈ range (k+1), a i * (multiplicity (Fintype.card X) i : ℂ) := by
  rw [mix,Matrix.trace_sum]
  apply sum_congr rfl
  intro i h
  rw [Matrix.trace_smul,modes_trace m (Nat.le_of_lt_succ (mem_range.mp h)),smul_eq_mul]

#print axioms invariant_modes
#print axioms invariant_mix
#print axioms mix_eval
#print axioms by_modes
#print axioms mix_eq
#print axioms mix_mul
#print axioms mix_star
#print axioms mix_trace

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
