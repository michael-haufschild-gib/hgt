import GaloisForLFunctions.HilbertMetric.Kernels.FramePulse
import GaloisForLFunctions.Bottcher.MonodromyObstruction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite experiments spanning the memory

Each scalar test of a geometric input is a polynomial in the feedback
parameter. Its first coefficient tests the most recent letter, and
division by X passes the test to the preceding letter.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def previous (f : Dual ℝ (VectorPolys ι)) : Dual ℝ (VectorPolys ι) :=
  f.comp ((X:ℝ[X]) • (LinearMap.id : End ℝ (VectorPolys ι)))

def samplePoly : ℕ → Dual ℝ (VectorPolys ι) → (ι → ℝ) → ℝ[X]
  | 0,_,_ => 0
  | n+1,f,a => X * samplePoly n (previous f) a + C (f (letter a))

theorem sampled (n : ℕ) (f : Dual ℝ (VectorPolys ι)) (a : ι → ℝ) (t : ℝ) :
    eval t (samplePoly n f a) = f (pulse n t a) := by
  induction n generalizing f with
  | zero => rw [samplePoly,eval_zero,pulse,map_zero]
  | succ n ih =>
    rw [samplePoly,eval_add,eval_mul,eval_X,eval_C,ih,pulse,enter,map_add,smul_comm (X:ℝ[X]),
      map_smul,smul_eq_mul]
    rfl

theorem sample_degree (n : ℕ) (f : Dual ℝ (VectorPolys ι)) (a : ι → ℝ) :
    (samplePoly (n+1) f a).natDegree ≤ n := by
  induction n generalizing f with
  | zero => rw [samplePoly,samplePoly,mul_zero,zero_add,natDegree_C]
  | succ n ih =>
    rw [samplePoly]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X,add_comm]
      exact Nat.add_le_add_right (ih (previous f)) _
    rw [natDegree_C]
    exact Nat.zero_le _

theorem sample_zero (n : ℕ) (f : Dual ℝ (VectorPolys ι))
    (hd : ∀ v, f ((X:ℝ[X])^n • v) = 0) (hp : ∀ a, samplePoly n f a = 0) (v : VectorPolys ι) :
    f v = 0 := by
  induction n generalizing f v with
  | zero => simpa only [pow_zero,one_smul] using hd v
  | succ n ih =>
    have he (a : ι → ℝ) : f (letter a) = 0 := by
      have e := congrArg (eval 0) (hp a)
      rwa [samplePoly,eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_C,eval_zero] at e
    have hd' (w : VectorPolys ι) : previous f ((X:ℝ[X])^n • w) = 0 := by
      change f ((X:ℝ[X]) • (X:ℝ[X])^n • w) = _
      rw [← mul_smul,← pow_succ',hd]
    have hp' (a : ι → ℝ) : samplePoly n (previous f) a = 0 := by
      have hu := hp a
      rw [samplePoly,he,map_zero,add_zero] at hu
      exact (mul_eq_zero.mp hu).resolve_left X_ne_zero
    have hz : readAt 0 (v - letter (readAt 0 v)) = 0 := by
      rw [map_sub,read_letter,sub_self]
    obtain ⟨w,hw⟩ := (read_zero _).mp hz
    have ha := congrArg f hw
    rw [map_sub,he,sub_zero] at ha
    exact ha.trans (ih _ hd' hp' w)

/-- No combination of missing directions evades tests at N distinct controls. -/
theorem sample_span (h : Depth N L) (S : Finset ℝ) (hn : N ≤ S.card) :
    Submodule.span ℝ {x | ∃ t ∈ S, ∃ a, response h t a = x} = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff,Submodule.eq_bot_iff]
  intro φ hφ
  let f := φ.comp L.mkQ
  have hd (v : VectorPolys ι) : f ((X:ℝ[X])^N • v) = 0 := by
    have hz : L.mkQ ((X:ℝ[X])^N • v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h.2 v)
    rw [show f = φ.comp L.mkQ from rfl,LinearMap.comp_apply,hz,map_zero]
  have hv (a : ι → ℝ) (t : ℝ) (ht : t ∈ S) : eval t (samplePoly N f a) = 0 := by
    rw [sampled]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span ⟨t,ht,a,rfl⟩)
  have hp (a : ι → ℝ) : samplePoly N f a = 0 := by
    cases N with
    | zero => rfl
    | succ n =>
      exact Bottcher.eq_zero_of_card_roots_gt_natDegree _ S (hv a)
        (lt_of_le_of_lt (sample_degree _ _ _) hn)
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  exact sample_zero N f hd hp v

end Memory

end
end HilbertMetric.PolynomialFrame
