import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! # Determinant contraction for a paired word of Clifford generators -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section

variable {R : Type*} [Ring R] [Algebra ℝ R] {r : ℕ}

/-- Left fields in increasing order followed by right fields in reverse order. -/
def paired : {n : ℕ} → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => 1
  | _+1, p, q => p 0 * paired (p ∘ Fin.succ) (q ∘ Fin.succ) * q 0

omit [Algebra ℝ R] in
private theorem peel (B p q U : R) (hp : B * p = -(p * B)) :
    B * (p * U * q) + p * U * q * B =
      p * U * (B * q + q * B) - p * (B * U + U * B) * q := by
  rw [←mul_assoc B,←mul_assoc B,hp]
  noncomm_ring

/-- Moving a field through the word removes one right field with an
alternating sign. The other left fields have zero contraction. -/
theorem contract (B : R) (p : Fin r → R) (q : Fin (r+1) → R) (c : Fin (r+1) → ℝ)
    (hp : ∀ i, B * p i = -(p i * B))
    (hq : ∀ j, B * q j + q j * B = c j • (1:R)) :
    B * (paired p (q ∘ Fin.succ) * q 0) + paired p (q ∘ Fin.succ) * q 0 * B =
      ∑ j : Fin (r+1), ((-1:ℝ)^j.val * c j) • paired p (q ∘ j.succAbove) := by
  induction r with
  | zero => simpa [paired] using hq 0
  | succ r ih =>
    let u := p ∘ Fin.succ
    let v := q ∘ Fin.succ
    let U := paired u (v ∘ Fin.succ) * v 0
    have hu := ih u v (c ∘ Fin.succ) (fun i => hp i.succ) (fun i => hq i.succ)
    change B * U + U * B = _ at hu
    rw [Fin.sum_univ_succ,Fin.succAbove_zero]
    simp only [Fin.val_zero,pow_zero,one_mul]
    rw [paired,mul_assoc (p 0)]
    change B * (p 0 * U * q 0) + p 0 * U * q 0 * B = _
    rw [peel _ _ _ _ (hp 0),hq 0,mul_smul_comm,mul_one,hu,mul_sum,sum_mul,sub_eq_add_neg]
    congr 1
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    have hv : (q ∘ j.succ.succAbove) ∘ Fin.succ = v ∘ j.succAbove := by
      funext i
      simp only [Function.comp_apply,Fin.succ_succAbove_succ,v]
    rw [paired,hv]
    simp only [Fin.val_succ,pow_succ,Function.comp_apply,Fin.succ_succAbove_zero,
      mul_smul_comm,smul_mul_assoc,mul_neg_one,neg_mul,neg_smul,u]

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Op (I : Type*) := Matrix I I ℂ

/-- The two annihilation identities convert the anticommutator expansion
to the row expansion of a determinant. No normalization of E is needed. -/
theorem paired_trace (E : Op I) (p q B : Fin r → Op I) (C : Matrix (Fin r) (Fin r) ℝ)
    (hl : ∀ i, E * B i = E * p i) (hr : ∀ i, B i * E = 0)
    (hp : ∀ i j, i ≠ j → B i * p j = -(p j * B i))
    (hq : ∀ i j, B i * q j + q j * B i = C i j • (1 : Op I)) :
    trace (E * paired p q) = C.det • trace E := by
  induction r with
  | zero => simp [paired]
  | succ r ih =>
    let u := p ∘ Fin.succ
    let U := paired u (q ∘ Fin.succ) * q 0
    have he : trace (E * paired p q) = trace (E * (B 0 * U + U * B 0)) := by
      rw [Matrix.mul_add,trace_add,←Matrix.mul_assoc,hl,←Matrix.mul_assoc E U,trace_mul_cycle E U (B 0),
        hr,zero_mul,trace_zero,add_zero,paired,Matrix.mul_assoc (p 0),Matrix.mul_assoc E]
    have ht := contract (B 0) u q (C 0)
      (fun i => hp 0 i.succ (Fin.succ_ne_zero i).symm) (hq 0)
    change B 0 * U + U * B 0 = _ at ht
    rw [he,ht,Matrix.mul_sum,trace_sum,det_succ_row_zero,sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul,trace_smul,ih u (q ∘ j.succAbove) (B ∘ Fin.succ)
      (C.submatrix Fin.succ j.succAbove) (fun i => hl i.succ) (fun i => hr i.succ)
      (fun i k h => hp i.succ k.succ (fun e => h (Fin.succ_injective _ e)))
      (fun i k => hq i.succ (j.succAbove k)),smul_smul]

#print axioms paired_trace
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
