import GaloisForLFunctions.HTGeometry.UniformObservations.IntrinsicMetric
import Mathlib.Algebra.Polynomial.Roots

/-!
# Reality from a single acceptance set

Only inputs with real response in the unit interval are accepted.
On a single site all sufficiently small pulses are accepted. Closure
under taking midpoints extends this to every direction. Each imaginary
part along a radius is a polynomial, so local reality is global.
No common degree of the response is assumed.
-/

open Finset Complex Polynomial
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture

open Reality

/-- Information retained by one yes/no reading. -/
def accepted {V : Type*} (R : V → ℂ) : Set V :=
  {z | (R z).im = 0 ∧ 0 ≤ (R z).re ∧ (R z).re ≤ 1}

/-- The test only uses the subset and the additive midpoint relation. -/
def Mixes {V : Type*} [AddCommGroup V] (S : Set V) : Prop :=
  ∀ z w, z+w ∈ S → z-w ∈ S → z ∈ S

variable {E : Type*} [Fintype E] {N : Set (Set E)}

theorem single (N : Set (Set E)) (x : E) (c : ℂ) :
    returned N (c • indicator {x}) = ((normSq c ^ 2 : ℝ) : ℂ) := by
  rw [returned_eq,Fintype.sum_eq_single (x,x)]
  · have t : Touch N x x := .inl rfl
    simp only [signal,Matrix.of_apply,if_pos t,Pi.smul_apply,smul_eq_mul,indicator,
      Set.mem_singleton_iff,if_true,mul_one,mul_conj,normSq_mul,pow_two]
  rintro ⟨i,j⟩ n
  by_cases h : i = x
  · have k : j ≠ x := fun e => n (Prod.ext h e)
    simp only [Pi.smul_apply,smul_eq_mul,indicator,Set.mem_singleton_iff,if_neg k,
      mul_zero,map_zero]
  simp only [Pi.smul_apply,smul_eq_mul,indicator,Set.mem_singleton_iff,if_neg h,
    mul_zero,zero_mul,map_zero]

def ShortRay (S : Set (E → ℂ)) (z : E → ℂ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d → (r : ℂ) • z ∈ S

omit [Fintype E] in
theorem Mixes.add {S : Set (E → ℂ)} (h : Mixes S) {z w : E → ℂ}
    (a : ShortRay S z) (b : ShortRay S w) : ShortRay S (z+w) := by
  obtain ⟨u,p,f⟩ := a
  obtain ⟨v,q,g⟩ := b
  refine ⟨min u v / 2,half_pos (lt_min p q),fun r hr e => ?_⟩
  have l : r+r ≤ min u v := by rw [← two_mul]; linarith only [e]
  have k : 0 < r+r := add_pos hr hr
  apply h _ ((r : ℂ) • (z-w))
  · rw [← smul_add,show z+w+(z-w) = z+z by abel,smul_add,← add_smul,← ofReal_add]
    exact f _ k (l.trans (min_le_left _ _))
  rw [← smul_sub,show z+w-(z-w) = w+w by abel,smul_add,← add_smul,← ofReal_add]
  exact g _ k (l.trans (min_le_right _ _))

theorem short_probe (N : Set (Set E)) (x : E) (c : ℂ) (hc : normSq c ≤ 1) :
    ShortRay (accepted (returned N)) (c • indicator {x}) := by
  refine ⟨1,one_pos,fun r a b => ?_⟩
  rw [smul_smul]
  simp only [accepted,Set.mem_setOf_eq,single,ofReal_im,ofReal_re]
  have u : normSq ((r : ℂ)*c) ≤ 1 := by
    rw [normSq_mul,normSq_ofReal]
    exact mul_le_one₀ (mul_le_one₀ b a.le b) (normSq_nonneg _) hc
  exact ⟨trivial,sq_nonneg _,pow_le_one₀ (normSq_nonneg _) u⟩

theorem Mixes.short (h : Mixes (accepted (returned N))) (z : E → ℂ)
    (b : ∀ x, normSq (z x) ≤ 1) : ShortRay (accepted (returned N)) z := by
  rw [← Intrinsic.probe_sum z]
  apply sum_induction (fun x => z x • indicator {x}) (ShortRay (accepted (returned N)))
  · exact fun _ _ => h.add
  · refine ⟨1,one_pos,fun r _ _ => ?_⟩
    simp [accepted,returned]
  exact fun x _ => short_probe _ _ _ (b x)

/-- The power contributed by a compatible pair is two plus its number
of common blockers. A touching pair has zero imaginary contribution. -/
theorem scale_imaginary (N : Set (Set E)) (z : E → ℂ) (r : ℝ) (x y : E) :
    contribution N ((r : ℂ) • z) x y =
      r ^ ((neighbours N x y).card + 2) * contribution N z x y := by
  by_cases t : Touch N x y
  · rw [touching t,touching t,mul_zero]
  have eq : signal N ((r : ℂ) • z) x y =
      (r : ℂ)^(neighbours N x y).card * signal N z x y := by
    simp only [signal,Matrix.of_apply,if_neg t,Pi.smul_apply,smul_eq_mul,
      prod_mul_distrib,prod_const]
  rw [contribution,eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm (r : ℂ),map_mul,map_mul (conj : ℂ →+* ℂ) (r : ℂ),
    conj_ofReal,mul_mul_mul_comm,← pow_two,← pow_add,← Complex.ofReal_pow,
    mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  rfl

def imaginaryPoly (N : Set (Set E)) (z : E → ℂ) : ℝ[X] :=
  ∑ p : E × E, X ^ ((neighbours N p.1 p.2).card + 2) * C (contribution N z p.1 p.2)

theorem imaginary_eval (N : Set (Set E)) (z : E → ℂ) (r : ℝ) :
    (imaginaryPoly N z).eval r = (returned N ((r : ℂ) • z)).im := by
  simp only [imaginaryPoly,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,
    imaginary,scale_imaginary]

theorem Mixes.pulse_real (h : Mixes (accepted (returned N))) (S : Set E) (x : E) :
    (returned N (pulse S x)).im = 0 := by
  have small (t : E) : normSq (pulse S x t) ≤ 1 := by
    unfold pulse
    split_ifs <;> simp
  obtain ⟨d,p,f⟩ := h.short _ small
  have eq : imaginaryPoly N (pulse S x) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioc_infinite p).mono ?_
    intro r hr
    rw [Set.mem_setOf_eq,Polynomial.IsRoot.def,imaginary_eval]
    exact (f r hr.1 hr.2).1
  have v := imaginary_eval N (pulse S x) 1
  rwa [eq,eval_zero,ofReal_one,one_smul,eq_comm] at v

theorem Mixes.real (h : Mixes (accepted (returned N))) : RealReturn N := by
  apply (reality_iff N).mpr
  apply Tests.pairs
  exact ⟨fun _ _ _ => (h.pulse_real _ _).ge,by simp only [h.pulse_real,sum_const_zero,le_refl]⟩

#print axioms single
#print axioms Mixes.short
#print axioms imaginary_eval
#print axioms Mixes.pulse_real
#print axioms Mixes.real

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture
