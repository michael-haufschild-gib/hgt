import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Alternation on the left copies of a bipartite vector

A sample contains one input-output pair for each copy. Permuting
the copies on one group of wires gives an orthogonal test after
alternating over the symmetric group. -/

open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Reg (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
abbrev Pair (n : ℕ) := Bits n × Bits n
abbrev Sample (n r : ℕ) := Fin r → Pair n
abbrev Vec (n r : ℕ) := EuclideanSpace ℂ (Sample n r)
abbrev Symm (r : ℕ) := Equiv.Perm (Fin r)

def pick (S : Finset (Fin n)) (x y : Bits n) : Bits n :=
  fun i => if i ∈ S then x i else y i

def joint (S : Finset (Fin n)) (x y : Pair n) : Pair n :=
  (pick S x.1 y.1,pick S x.2 y.2)

theorem joint_self (S : Finset (Fin n)) (x : Pair n) : joint S x x=x := by
  apply Prod.ext <;> funext i <;> simp [joint,pick]

def blend (S : Finset (Fin n)) (x y : Sample n r) : Sample n r :=
  fun i => joint S (x i) (y i)

private theorem cancel (S : Finset (Fin n)) (x y : Sample n r) :
    blend S (blend S x y) (blend S y x) = x := by
  funext i
  apply Prod.ext <;> funext j <;>
    by_cases h : j ∈ S <;> simp only [blend,joint,pick,h,if_true,if_false]

def exchange (S : Finset (Fin n)) : Equiv.Perm (Sample n r × Sample n r) where
  toFun a := (blend S a.1 a.2,blend S a.2 a.1)
  invFun a := (blend S a.1 a.2,blend S a.2 a.1)
  left_inv a := Prod.ext (cancel S a.1 a.2) (cancel S a.2 a.1)
  right_inv a := Prod.ext (cancel S a.1 a.2) (cancel S a.2 a.1)

def rearrange (S : Finset (Fin n)) (σ : Symm r) (x : Sample n r) : Sample n r :=
  fun i => joint S (x (σ i)) (x i)

theorem rearrange_mul (S : Finset (Fin n)) (σ τ : Symm r) (x : Sample n r) :
    rearrange S τ (rearrange S σ x) = rearrange S (σ*τ) x := by
  funext i
  apply Prod.ext <;> funext j <;> by_cases h : j ∈ S <;>
    simp only [rearrange,joint,pick,h,if_true,if_false,Equiv.Perm.mul_apply]

theorem rearrange_one (S : Finset (Fin n)) (x : Sample n r) :
    rearrange S 1 x=x := funext fun _ => joint_self _ _

def shuffle (S : Finset (Fin n)) (σ : Symm r) : Equiv.Perm (Sample n r) where
  toFun := rearrange S σ
  invFun := rearrange S σ⁻¹
  left_inv x := by rw [rearrange_mul,mul_inv_cancel,rearrange_one]
  right_inv x := by rw [rearrange_mul,inv_mul_cancel,rearrange_one]

def move (S : Finset (Fin n)) (σ : Symm r) (v : Vec n r) : Vec n r :=
  WithLp.toLp 2 (fun x => v (rearrange S σ x))

theorem move_unit (S : Finset (Fin n)) (σ : Symm r) (v : Vec n r) :
    ‖move S σ v‖=‖v‖ := by
  have h : ‖move S σ v‖^2=‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (shuffle S σ) (fun i => ‖v i‖^2)
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _))
    (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem move_adj (S : Finset (Fin n)) (σ : Symm r) (v w : Vec n r) :
    inner ℂ (move S σ v) w = inner ℂ v (move S σ⁻¹ w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [←Equiv.sum_comp (shuffle S σ) (fun i => (move S σ⁻¹ w) i * (star v.ofLp) i)]
  apply sum_congr rfl
  intro i _
  change w i * star (v (rearrange S σ i)) =
    w (rearrange S σ⁻¹ (rearrange S σ i)) * star (v (rearrange S σ i))
  rw [rearrange_mul,mul_inv_cancel,rearrange_one]

def parity (σ : Symm r) : ℂ := (Equiv.Perm.sign σ).val

theorem parity_mul (σ τ : Symm r) : parity (σ*τ)=parity σ*parity τ := by
  rw [parity,parity,parity,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]

theorem parity_cases (σ : Symm r) : parity σ=1 ∨ parity σ= -1 := by
  unfold parity
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem parity_star (σ : Symm r) : conj (parity σ) = parity σ⁻¹ := by
  rw [show parity σ⁻¹=parity σ by unfold parity; rw [Equiv.Perm.sign_inv]]
  rcases parity_cases σ with h|h <;> simp [h]

def alt (S : Finset (Fin n)) (v : Vec n r) : Vec n r :=
  ∑ σ : Symm r, parity σ • move S σ v

theorem alt_apply (S : Finset (Fin n)) (v : Vec n r) (x : Sample n r) :
    alt S v x = ∑ σ : Symm r, parity σ * v (rearrange S σ x) := by
  simp only [alt,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  rfl

theorem alt_adj (S : Finset (Fin n)) (v w : Vec n r) :
    inner ℂ (alt S v) w = inner ℂ v (alt S w) := by
  rw [alt,alt,sum_inner,inner_sum,← Equiv.sum_comp (Equiv.inv (Symm r))
    (fun σ => inner ℂ v (parity σ • move S σ w))]
  apply sum_congr rfl
  intro σ _
  change inner ℂ (parity σ • move S σ v) w = inner ℂ v (parity σ⁻¹ • move S σ⁻¹ w)
  rw [inner_smul_left,inner_smul_right,move_adj,parity_star]

theorem alt_sub (S : Finset (Fin n)) (v w : Vec n r) :
    alt S (v-w) = alt S v-alt S w := by
  apply PiLp.ext
  intro x
  rw [PiLp.sub_apply,alt_apply,alt_apply,alt_apply]
  simp only [PiLp.sub_apply,mul_sub,sum_sub_distrib]

def price (r : ℕ) : ℝ := Fintype.card (Symm r)

theorem price_pos (r : ℕ) : 0 < price r := Nat.cast_pos.mpr Fintype.card_pos

theorem alt_le (S : Finset (Fin n)) (v : Vec n r) :
    ‖alt S v‖ ≤ price r * ‖v‖ := by
  apply (norm_sum_le _ _).trans_eq
  have h (σ : Symm r) : ‖parity σ • move S σ v‖ = ‖v‖ := by
    rw [norm_smul,move_unit]
    rcases parity_cases σ with h|h <;> simp [h]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,price]

theorem signed (S : Finset (Fin n)) (σ : Symm r) (v : Vec n r) :
    parity σ • move S σ (alt S v) = alt S v := by
  apply PiLp.ext
  intro x
  change parity σ * alt S v (rearrange S σ x) = alt S v x
  rw [alt_apply,alt_apply,mul_sum,← Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ => parity τ*v (rearrange S τ x))]
  apply sum_congr rfl
  intro τ _
  change parity σ * (parity τ * v (rearrange S τ (rearrange S σ x))) =
    parity (σ*τ)*v (rearrange S (σ*τ) x)
  rw [parity_mul,mul_assoc,rearrange_mul]

theorem alt_twice (S : Finset (Fin n)) (v : Vec n r) :
    alt S (alt S v) = (price r:ℂ) • alt S v := by
  rw [alt]
  simp only [signed,sum_const,card_univ,price,Complex.ofReal_natCast,Nat.cast_smul_eq_nsmul]

def signal (S : Finset (Fin n)) (v : Vec n r) := inner ℂ v (alt S v)

theorem signal_norm (S : Finset (Fin n)) (v : Vec n r) :
    (price r:ℂ)*signal S v = ((‖alt S v‖:ℝ):ℂ)^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (alt S v)
  rw [alt_adj S v (alt S v),alt_twice,inner_smul_right] at h
  exact h

theorem signal_real (S : Finset (Fin n)) (v : Vec n r) :
    ↑(signal S v).re = signal S v := by
  have h : (signal S v).im = 0 := by
    have he := congrArg Complex.im (signal_norm S v)
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      ←Complex.ofReal_pow] at he
    exact (mul_eq_zero.mp he).resolve_left (price_pos r).ne'
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im,h])

#print axioms alt_adj
#print axioms signal_norm

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Tests separated by an independent link

When the underlying vector factors across an intervening cut,
alternations on two nested prefixes have zero covariance. The
argument exchanges the two independent halves of a pair of samples. -/

open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}

variable {S J T : Finset (Fin n)} {v : Vec n r}

def ProductAcross (J : Finset (Fin n)) (v : Vec n r) :=
  (∀ x y, v x*v y=v (blend J x y)*v (blend J y x)) ∧
    ∀ (σ : Symm r) (x), v (x ∘ σ)=v x

private theorem below (h : S ⊆ J) (σ : Symm r) (x y : Sample n r) :
    blend J (rearrange S σ x) y = rearrange S σ (blend J x y) ∧
    blend J y (rearrange S σ x) = blend J y x := by
  constructor <;> funext i <;> apply Prod.ext <;> funext j
  all_goals
    by_cases hj : j ∈ S
    · simp only [blend,rearrange,joint,pick,h hj,hj,if_true]
    · by_cases hk : j ∈ J <;> simp only [blend,rearrange,joint,pick,hj,hk,if_false,if_true]

private theorem above (h : J ⊆ T) (σ : Symm r) (x y : Sample n r) :
    blend J (rearrange T σ x) (y ∘ σ) = blend J x y ∘ σ ∧
    blend J (y ∘ σ) (rearrange T σ x) = rearrange T σ (blend J y x) := by
  constructor <;> funext i <;> apply Prod.ext <;> funext j
  all_goals
    by_cases hj : j ∈ J
    · simp only [blend,rearrange,joint,pick,Function.comp_apply,h hj,hj,if_true]
    · by_cases hk : j ∈ T <;>
        simp only [blend,rearrange,joint,pick,Function.comp_apply,hj,hk,if_false,if_true]

theorem ProductAcross.pair (h : ProductAcross J v) (hs : S ⊆ J) (ht : J ⊆ T)
    (σ τ : Symm r) (x y : Sample n r) :
    move T τ v x * star (move S σ v x) * (v y * star (v y)) =
      v (blend J x y)*star (move S σ v (blend J x y)) *
        (move T τ v (blend J y x)*star (v (blend J y x))) := by
  have h₁ := h.1 (rearrange S σ x) y
  rw [(below hs σ x y).1,(below hs σ x y).2] at h₁
  have h₂ := h.1 (rearrange T τ x) (y ∘ τ)
  rw [(above ht τ x y).1,(above ht τ x y).2,h.2,h.2] at h₂
  change move S σ v x*v y=move S σ v (blend J x y)*v (blend J y x) at h₁
  change move T τ v x*v y=v (blend J x y)*move T τ v (blend J y x) at h₂
  have h₃ := congrArg star h₁
  rw [star_mul',star_mul'] at h₃
  rw [mul_mul_mul_comm,h₂,h₃,mul_mul_mul_comm]

private theorem pairing (v w u p : Vec n r) :
    inner ℂ v w * inner ℂ u p =
    ∑ z : Sample n r × Sample n r, w z.1 * star (v z.1) * (p z.2 * star (u z.2)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]

theorem ProductAcross.independent_move (h : ProductAcross J v) (hv : ‖v‖=1)
    (hs : S ⊆ J) (ht : J ⊆ T) (σ τ : Symm r) :
    inner ℂ (move S σ v) (move T τ v) =
      inner ℂ (move S σ v) v * inner ℂ v (move T τ v) := by
  have he : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  rw [← mul_one (inner ℂ (move S σ v) (move T τ v)),←he,pairing,pairing]
  exact Fintype.sum_equiv (exchange J) _ _ (fun z => h.pair hs ht σ τ z.1 z.2)

theorem ProductAcross.independent_alt (h : ProductAcross J v) (hv : ‖v‖=1)
    (hs : S ⊆ J) (ht : J ⊆ T) :
    inner ℂ (alt S v) (alt T v) = inner ℂ (alt S v) v * inner ℂ v (alt T v) := by
  simp only [alt,sum_inner,inner_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,h.independent_move hv hs ht]
  ring

def fluctuation (S : Finset (Fin n)) (v : Vec n r) := alt S v-signal S v • v

theorem ProductAcross.orthogonal (h : ProductAcross J v) (hv : ‖v‖=1)
    (hs : S ⊆ J) (ht : J ⊆ T) :
    inner ℂ (fluctuation S v) (fluctuation T v) = 0 := by
  have he : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  rw [fluctuation,fluctuation,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,he,
    h.independent_alt hv hs ht]
  unfold signal
  ring

theorem signal_le (hv : ‖v‖=1) (S : Finset (Fin n)) :
    ‖signal S v‖ ≤ price r := by
  apply (norm_inner_le_norm v (alt S v)).trans
  rw [hv,one_mul]
  exact (alt_le S v).trans_eq (by rw [hv,mul_one])

theorem fluctuation_le (hv : ‖v‖=1) (S : Finset (Fin n)) :
    ‖fluctuation S v‖ ≤ 2*price r := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,hv,mul_one,two_mul]
  exact add_le_add ((alt_le S v).trans_eq (by rw [hv,mul_one])) (signal_le hv S)

variable {w : Vec n r}

theorem signal_lipschitz (hv : ‖v‖=1) (hw : ‖w‖=1) (S : Finset (Fin n)) :
    ‖signal S v-signal S w‖ ≤ 2*price r * ‖v-w‖ := by
  have he : signal S v-signal S w = inner ℂ (v-w) (alt S v) + inner ℂ w (alt S (v-w)) := by
    rw [inner_sub_left,alt_sub,inner_sub_right,signal,signal]
    abel
  rw [he,two_mul,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_inner_le_norm ..).trans
    rw [mul_comm (price r)]
    exact mul_le_mul_of_nonneg_left ((alt_le S v).trans_eq (by rw [hv,mul_one])) (norm_nonneg _)
  apply (norm_inner_le_norm ..).trans
  rw [hw,one_mul]
  exact alt_le ..

theorem fluctuation_lipschitz (hv : ‖v‖=1) (hw : ‖w‖=1) (S : Finset (Fin n)) :
    ‖fluctuation S v-fluctuation S w‖ ≤ 4*price r * ‖v-w‖ := by
  have he : fluctuation S v-fluctuation S w =
      alt S (v-w) - (signal S v • (v-w)+(signal S v-signal S w) • w) := by
    rw [fluctuation,fluctuation,alt_sub,smul_sub,sub_smul]
    abel
  rw [he]
  apply (norm_sub_le ..).trans
  apply (add_le_add (alt_le ..) (norm_add_le ..)).trans
  rw [norm_smul,norm_smul,hw,mul_one]
  apply (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (signal_le hv S) (norm_nonneg _))
    (signal_lipschitz hv hw S))).trans_eq
  ring

/-- One nearby product vector suffices to control both tests. -/
theorem covariance (hv : ‖v‖=1) (hw : ‖w‖=1) (h : ProductAcross J w)
    (hs : S ⊆ J) (ht : J ⊆ T) :
    ‖inner ℂ (fluctuation S v) (fluctuation T v)‖ ≤
      16*(price r)^2 * ‖v-w‖ := by
  have he : inner ℂ (fluctuation S v) (fluctuation T v) =
      inner ℂ (fluctuation S v-fluctuation S w) (fluctuation T v) +
      inner ℂ (fluctuation S w) (fluctuation T v-fluctuation T w) := by
    rw [inner_sub_left,inner_sub_right,h.orthogonal hw hs ht]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_inner_le_norm ..) (norm_inner_le_norm ..)).trans
  have hp := price_pos r
  apply (add_le_add
    (mul_le_mul (fluctuation_lipschitz hv hw S) (fluctuation_le hv T) (norm_nonneg _) (by positivity))
    (mul_le_mul (fluctuation_le hw S) (fluctuation_lipschitz hv hw T)
      (norm_nonneg _) (by positivity))).trans_eq
  ring

#print axioms ProductAcross.independent_alt
#print axioms covariance

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## A bound on the number of failed tests

Each test kills the same circuit vector. If the covariance on
the target is small, a fixed positive overlap rules out many
simultaneous failures. The number of copies is fixed. -/

open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}

variable {I : Type} {S : Finset (Fin n)} {x y : Vec n r} {c b : ℝ}

theorem signal_nonneg (S : Finset (Fin n)) (v : Vec n r) : 0 ≤ (signal S v).re := by
  have h := congrArg Complex.re (signal_norm S v)
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ←Complex.ofReal_pow,Complex.ofReal_re] at h
  apply nonneg_of_mul_nonneg_right _ (price_pos r)
  exact (sq_nonneg _).trans h.ge

private theorem own (z : Vec n r) : ‖inner ℂ z z‖ = ‖z‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow]
  change ‖(‖z‖:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

private theorem variance [DecidableEq I] (s : Finset I) (A : I → Finset (Fin n))
    (hx : ‖x‖=1) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖inner ℂ (fluctuation (A i) x) (fluctuation (A j) x)‖ ≤ b) :
    ‖∑ i ∈ s, fluctuation (A i) x‖^2 ≤
      s.card*((2*price r)^2+s.card*b) := by
  let z (i) := fluctuation (A i) x
  let f i j := inner ℂ (z i) (z j)
  have h₁ (i) (hi : i ∈ s) :
      ‖∑ j ∈ s, f i j‖ ≤ (2*price r)^2+s.card*b := by
    rw [←add_sum_erase _ _ hi]
    apply (norm_add_le ..).trans
    apply add_le_add
    · unfold f
      rw [own]
      exact pow_le_pow_left₀ (norm_nonneg _) (fluctuation_le hx _) _
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun j hj => h i hi j (mem_erase.mp hj).2
      (mem_erase.mp hj).1.symm)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset ..))) hb
  change ‖∑ i ∈ s, z i‖^2 ≤ _
  rw [← own,sum_inner]
  simp_rw [inner_sum]
  exact (norm_sum_le ..).trans ((sum_le_sum h₁).trans_eq (by rw [sum_const,nsmul_eq_mul]))

private theorem response (s : Finset I) (A : I → Finset (Fin n))
    (hy : ‖y‖=1) (hc : 0 < c) (hs : ∀ i ∈ s, c ≤ (signal (A i) x).re)
    (ha : ∀ i ∈ s, alt (A i) y=0) :
    s.card*c*‖inner ℂ y x‖ ≤ ‖∑ i ∈ s, fluctuation (A i) x‖ := by
  let p (i) := (signal (A i) x).re
  have hsum : s.card*c ≤ ∑ i ∈ s, p i :=
    (by simpa only [sum_const,nsmul_eq_mul,p] using sum_le_sum hs)
  have he : inner ℂ y (∑ i ∈ s, fluctuation (A i) x) =
      -(↑(∑ i ∈ s, p i):ℂ) * inner ℂ y x := by
    rw [inner_sum,Complex.ofReal_sum,←sum_neg_distrib,sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold p
    rw [fluctuation,inner_sub_right,←alt_adj,ha i hi,inner_zero_left,inner_smul_right,
      signal_real,zero_sub,neg_mul]
  have hh := norm_inner_le_norm (𝕜:=ℂ) y (∑ i ∈ s, fluctuation (A i) x)
  rw [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hc.le).trans hsum),hy,one_mul] at hh
  exact (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans hh

theorem bounded_failures (s : Finset I) (A : I → Finset (Fin n))
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hc : 0 < c)
    (hs : ∀ i ∈ s, c ≤ (signal (A i) x).re)
    (ha : ∀ i ∈ s, alt (A i) y=0)
    (hb : 0 < b) (ho : b ≤ ‖inner ℂ y x‖)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖inner ℂ (fluctuation (A i) x) (fluctuation (A j) x)‖ ≤ (c*b)^2/2) :
    (s.card:ℝ) ≤ 2*(2*price r)^2/(c*b)^2 := by
  classical
  have hm : 0 ≤ (s.card:ℝ) := Nat.cast_nonneg _
  rcases hm.eq_or_lt with hm|hm
  · rw [←hm]
    positivity
  have hp : (s.card*c*b)^2 ≤ s.card*((2*price r)^2+s.card*((c*b)^2/2)) :=
    (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ (s.card:ℝ)*c)).trans
        (response s A hy hc hs ha)) _).trans (variance s A hx (by positivity) h)
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [hp]

#print axioms bounded_failures

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Exchanging a subregister with its own copy

A pure middle packet has the same alternating expectation on every
surrounding register. The proof exchanges its samples with a fresh
copy, so that the normalization cancels without any dimension factors. -/

open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
variable {k : ℕ} {S J M : Finset (Fin n)} {T : Finset (Fin k)}

def emptyPair (n : ℕ) : Pair n := (fun _ => false,fun _ => false)

def part (M : Finset (Fin n)) (x : Pair n) := joint M x (emptyPair n)

def takePair (e : Fin k ≃ M) (x : Pair n) : Pair k :=
  (fun i => x.1 (e i).val,fun i => x.2 (e i).val)

def insertPair (e : Fin k ≃ M) (x : Pair n) (y : Pair k) : Pair n :=
  (fun i => if h : i ∈ M then y.1 (e.symm ⟨i,h⟩) else x.1 i,
   fun i => if h : i ∈ M then y.2 (e.symm ⟨i,h⟩) else x.2 i)

theorem take_insert (e : Fin k ≃ M) (x : Pair n) (y : Pair k) :
    takePair e (insertPair e x y)=y := by
  apply Prod.ext <;> funext i <;> simp [insertPair,takePair]

private theorem undo_insert (e : Fin k ≃ M) (x : Pair n) (y : Pair k) :
    insertPair e (insertPair e x y) (takePair e x)=x := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ M <;> simp [insertPair,takePair,h]

def takeSample (e : Fin k ≃ M) (x : Sample n r) : Sample k r :=
  fun i => takePair e (x i)

def insertSample (e : Fin k ≃ M) (x : Sample n r) (y : Sample k r) : Sample n r :=
  fun i => insertPair e (x i) (y i)

private def interchange (e : Fin k ≃ M) : Equiv.Perm (Sample n r × Sample k r) where
  toFun z := (insertSample e z.1 z.2,takeSample e z.1)
  invFun z := (insertSample e z.1 z.2,takeSample e z.1)
  left_inv _ := Prod.ext (funext fun _ => undo_insert e _ _) (funext fun _ => take_insert e _ _)
  right_inv _ := Prod.ext (funext fun _ => undo_insert e _ _) (funext fun _ => take_insert e _ _)

theorem part_insert (e : Fin k ≃ M) (x : Pair n) (y : Pair k) :
    part Mᶜ (insertPair e x y)=part Mᶜ x := by
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ M <;> simp [part,joint,pick,insertPair,h]

theorem part_rearrange (h : J ⊆ M) (x y : Pair n) :
    part Mᶜ (joint J x y)=part Mᶜ y := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J
  all_goals first | (have := h hi; simp [part,joint,pick,this]) | simp [part,joint,pick,hi]

private theorem take_rearrange (e : Fin k ≃ M) (ht : ∀ i, (e i).val ∈ J ↔ i ∈ T)
    (σ : Symm r) (x : Sample n r) :
    takeSample e (rearrange J σ x)=rearrange T σ (takeSample e x) := by
  funext i
  apply Prod.ext <;> funext j <;> simp only [rearrange,joint,pick,takeSample,takePair,ht]

private theorem compare (v : Vec n r) (w : Vec k r) (u : Vec n r) (p : Vec k r) :
    inner ℂ v u * inner ℂ w p =
      ∑ z : Sample n r × Sample k r, (u z.1 * p z.2) * star (v z.1 * w z.2) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Fintype.sum_prod_type,sum_mul,mul_sum,star_mul']
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact mul_mul_mul_comm ..

/-- A common exterior factor, invariant under the interior permutation,
does not change its expectation. -/
theorem inside (e : Fin k ≃ M) (ht : ∀ i, (e i).val ∈ J ↔ i ∈ T)
    {v : Vec n r} {w : Vec k r} (hv : ‖v‖=1) (hw : ‖w‖=1)
    (f : Sample n r → ℂ) (h : ∀ x, v x=w (takeSample e x)*f x)
    (hf : ∀ x y, f (insertSample e x y)=f x)
    (hf' : ∀ σ x, f (rearrange J σ x)=f x) :
    signal J v = signal T w := by
  have h₁ : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have h₂ : inner ℂ w w=1 := by rw [inner_self_eq_norm_sq_to_K,hw]; norm_num
  have hc (x : Sample n r) (y : Sample k r) :
      v x * w y = v (insertSample e x y) * w (takeSample e x) := by
    have he : takeSample e (insertSample e x y)=y := funext fun _ => take_insert e _ _
    rw [h,h,he,hf]
    ring
  have hh (σ : Symm r) : inner ℂ v (move J σ v) = inner ℂ w (move T σ w) := by
    have aux (a b : ℂ) : a*inner ℂ w w = inner ℂ v v*b → a=b := by
      rw [h₁,h₂,mul_one,one_mul]; exact id
    apply aux
    rw [compare,compare]
    apply Fintype.sum_equiv (interchange e)
    rintro ⟨x,y⟩
    change v (rearrange J σ x)*w y*star (v x*w y)=
      v (insertSample e x y)*w (rearrange T σ (takeSample e x))*
        star (v (insertSample e x y)*w (takeSample e x))
    rw [←hc x y,h (rearrange J σ x),h (insertSample e x y),hf,hf',take_rearrange e ht]
    have he : takeSample e (insertSample e x y)=y := funext fun _ => take_insert e _ _
    rw [he]
    ring
  simp only [signal,alt,inner_sum,inner_smul_right,hh]

/-- Whole components on the left can be discarded. Their copy
permutation only reorders the identical factors. -/
theorem discard {v : Vec n r} (h : M ⊆ S)
    (a b : Pair n → ℂ) (hf : ∀ x, v x=∏ i, a (part M (x i))*b (part Mᶜ (x i))) :
    signal S v=signal (S \ M) v := by
  have hl (x y : Pair n) : part M (joint S x y) = part M x := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ M
    all_goals first | (have := h hi; simp [part,joint,pick,hi,this]) | simp [part,joint,pick,hi]
  have hr (x y : Pair n) : part M (joint (S \ M) x y) = part M y := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ M <;> simp [part,joint,pick,hi]
  have ho (x y : Pair n) : part Mᶜ (joint S x y)=part Mᶜ (joint (S \ M) x y) := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ M <;> simp [part,joint,pick,hi]
  have he (σ : Symm r) : move S σ v=move (S \ M) σ v := by
    apply PiLp.ext
    intro x
    change v (rearrange S σ x) = v (rearrange (S \ M) σ x)
    simp only [hf,rearrange,prod_mul_distrib,hl,hr,ho]
    rw [Equiv.prod_comp σ (fun i => a (part M (x i)))]
  simp only [signal,alt,he]

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
