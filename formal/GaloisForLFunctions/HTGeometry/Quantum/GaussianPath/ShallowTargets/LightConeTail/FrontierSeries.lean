import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.ConjugationTaylor
import Mathlib.Topology.Algebra.Order.Floor

/-!
# All orders of the frontier expansion

Let B y = y a - a y. Suppose there are levels S_0, …, S_R such that at each
level k the generator splits as

  a = (a - adv_k - out_k) + adv_k + out_k,

where the first part keeps S_k, adv_k maps S_k into S_{k+1} and out_k commutes
with S_k; x lies in S_0 and a detector q commutes with every level. Then
B^n x is a sum of terms at the levels 0, …, R, which q does not see, and a
front term F_n that has advanced R+1 times:

  F_n = 0 for n ≤ R,   F_{R+1} = [adv_R, … [adv_0, x] …],
  ‖F_n‖ ≤ C(n, R+1) Λ^(n-R-1) (2β)^(R+1) ‖x‖,   Λ = 2(M+β), ‖a‖ ≤ M, ‖adv_k‖ ≤ β.

Summing the Taylor series of x(t) = e^{-ta} x e^{ta} for skew-adjoint a:

  ‖[x(t), q]‖ ≥ t^(R+1)/(R+1)! · ‖[F_{R+1}, q]‖ - 2 (2βt)^(R+1)/(R+1)! · ‖x‖ (e^{Λt} - 1).

The signal at distance R+1 is its leading Taylor term up to a relative error
of order Λt, with no loss in R. The leading term is multilinear in the
advancing terms: changing each by δ changes it by (R+1)(2β)^(R+1) · 2δ ‖x‖.
-/

open NormedSpace Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open LocalPatches SpanningDensity.BondTransfer
open private iter_norm from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.RangeLocality
noncomputable section
variable {A : Type*} [CStarAlgebra A]

private theorem br_zero (a : A) : bracketStep a 0=0 := by
  rw [bracketStep,zero_mul,mul_zero,sub_zero]

private theorem br_add (a y z : A) : bracketStep a (y+z)=bracketStep a y+bracketStep a z := by
  simp only [bracketStep]
  noncomm_ring

private theorem br_sum (a : A) (s : Finset ℕ) (f : ℕ → A) :
    bracketStep a (∑ k ∈ s, f k)=∑ k ∈ s, bracketStep a (f k) := by
  rw [bracketStep,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  rfl

private theorem br_norm (a y : A) : ‖bracketStep a y‖ ≤ 2*‖a‖*‖y‖ :=
  ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq (by ring)

private theorem comm_norm (y q : A) (hq : ‖q‖ ≤ 1) : ‖y*q-q*y‖ ≤ 2*‖y‖ := by
  have h := (norm_sub_le (y*q) (q*y)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h2 := mul_le_mul_of_nonneg_left hq (norm_nonneg y)
  linarith only [h,h2]

section Defs
variable (a : A) (adv out : ℕ → A) (x : A)

/-- Nested brackets of x with the advancing terms adv_0, adv_1, …. -/
def advance : ℕ → A
  | 0 => x
  | k+1 => bracketStep (adv k) (advance k)

/-- The part of B^n x at the level k: it has advanced k times. -/
def level : ℕ → ℕ → A
  | 0, 0 => x
  | 0, _+1 => 0
  | n+1, 0 => bracketStep (a-adv 0-out 0) (level n 0)
  | n+1, k+1 => bracketStep (a-adv (k+1)-out (k+1)) (level n (k+1))+
      bracketStep (adv k) (level n k)

/-- The part of B^n x that has advanced R+1 times. -/
def front (R : ℕ) : ℕ → A
  | 0 => 0
  | n+1 => bracketStep a (front R n)+bracketStep (adv R) (level a adv out x n R)

theorem level_eq_zero : ∀ n k, n < k → level a adv out x n k=0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _+1, _ => rfl
  | _+1, 0, h => absurd h (Nat.not_lt_zero _)
  | n+1, k+1, h => by
    change bracketStep (a-adv (k+1)-out (k+1)) (level a adv out x n (k+1))+
      bracketStep (adv k) (level a adv out x n k)=0
    rw [level_eq_zero n (k+1) (by omega),level_eq_zero n k (by omega),br_zero,br_zero,add_zero]

theorem level_diag : ∀ k, level a adv out x k k=advance adv x k
  | 0 => rfl
  | k+1 => by
    change bracketStep (a-adv (k+1)-out (k+1)) (level a adv out x k (k+1))+
      bracketStep (adv k) (level a adv out x k k)=bracketStep (adv k) (advance adv x k)
    rw [level_eq_zero a adv out x k (k+1) (Nat.lt_succ_self k),br_zero,zero_add,level_diag k]

theorem front_eq_zero (R : ℕ) : ∀ n, n ≤ R → front a adv out x R n=0
  | 0, _ => rfl
  | n+1, h => by
    change bracketStep a (front a adv out x R n)+bracketStep (adv R) (level a adv out x n R)=0
    rw [front_eq_zero R n (by omega),level_eq_zero a adv out x n R (by omega),br_zero,br_zero,
      add_zero]

/-- The first front term is the nested bracket with the advancing terms. -/
theorem front_first (R : ℕ) : front a adv out x R (R+1)=advance adv x (R+1) := by
  change bracketStep a (front a adv out x R R)+bracketStep (adv R) (level a adv out x R R)=
    bracketStep (adv R) (advance adv x R)
  rw [front_eq_zero a adv out x R R le_rfl,br_zero,zero_add,level_diag]

end Defs

theorem advance_norm (adv : ℕ → A) (x : A) {β : ℝ} (m : ℕ) (hβ : ∀ k, k < m → ‖adv k‖ ≤ β) :
    ‖advance adv x m‖ ≤ (2*β)^m*‖x‖ := by
  induction m with
  | zero =>
    change ‖x‖ ≤ _
    rw [pow_zero,one_mul]
  | succ m ih =>
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ m (Nat.lt_succ_self m))
    have h1 := br_norm (adv m) (advance adv x m)
    have h2 := ih fun k hk => hβ k (Nat.lt_succ_of_lt hk)
    have h3 : 2*‖adv m‖*‖advance adv x m‖ ≤ 2*β*((2*β)^m*‖x‖) :=
      mul_le_mul (by linarith only [hβ m (Nat.lt_succ_self m)]) h2 (norm_nonneg _) (by positivity)
    change ‖bracketStep (adv m) (advance adv x m)‖ ≤ _
    rw [pow_succ]
    linarith only [h1,h3]

/-- **The leading term is multilinear in the advancing terms.** -/
theorem advance_sub_le (adv adv' : ℕ → A) (x : A) {β δ : ℝ} (hβ1 : 1 ≤ 2*β) (m : ℕ)
    (hβ : ∀ k, k < m → ‖adv k‖ ≤ β) (hβ' : ∀ k, k < m → ‖adv' k‖ ≤ β)
    (hδ : ∀ k, k < m → ‖adv k-adv' k‖ ≤ δ) :
    ‖advance adv x m-advance adv' x m‖ ≤ m*(2*β)^m*(2*δ)*‖x‖ := by
  induction m with
  | zero =>
    change ‖x-x‖ ≤ _
    rw [sub_self,norm_zero,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
  | succ m ih =>
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ m (Nat.lt_succ_self m))
    have hβ0 : 0 ≤ β := by linarith only [hβ1]
    obtain ⟨y,hy⟩ : ∃ y : A, y=advance adv x m := ⟨_,rfl⟩
    obtain ⟨y',hy'⟩ : ∃ y' : A, y'=advance adv' x m := ⟨_,rfl⟩
    have ih' := ih (fun k hk => hβ k (Nat.lt_succ_of_lt hk))
      (fun k hk => hβ' k (Nat.lt_succ_of_lt hk)) (fun k hk => hδ k (Nat.lt_succ_of_lt hk))
    rw [←hy,←hy'] at ih'
    have hn' : ‖y'‖ ≤ (2*β)^m*‖x‖ := by
      rw [hy']
      exact advance_norm adv' x m fun k hk => hβ' k (Nat.lt_succ_of_lt hk)
    change ‖bracketStep (adv m) (advance adv x m)-bracketStep (adv' m) (advance adv' x m)‖ ≤ _
    rw [←hy,←hy']
    have e : bracketStep (adv m) y-bracketStep (adv' m) y'=
        bracketStep (adv m) (y-y')+bracketStep (adv m-adv' m) y' := by
      simp only [bracketStep]
      noncomm_ring
    have h1 := br_norm (adv m) (y-y')
    have h2 := br_norm (adv m-adv' m) y'
    have h4 := norm_add_le (bracketStep (adv m) (y-y')) (bracketStep (adv m-adv' m) y')
    have h5 : 2*‖adv m‖*‖y-y'‖ ≤ 2*β*(m*(2*β)^m*(2*δ)*‖x‖) :=
      mul_le_mul (by linarith only [hβ m (Nat.lt_succ_self m)]) ih' (norm_nonneg _)
        (by positivity)
    have h6 : 2*‖adv m-adv' m‖*‖y'‖ ≤ 2*δ*((2*β)^m*‖x‖) :=
      mul_le_mul (by linarith only [hδ m (Nat.lt_succ_self m)]) hn' (norm_nonneg _)
        (by positivity)
    have hP : 0 ≤ (2*β)^m*(2*δ)*‖x‖ := by positivity
    have h7 : 2*β*(m*(2*β)^m*(2*δ)*‖x‖)+2*δ*((2*β)^m*‖x‖) ≤
        ((m:ℝ)+1)*(2*β)^(m+1)*(2*δ)*‖x‖ := by
      rw [pow_succ]
      nlinarith only [mul_nonneg hP (by linarith only [hβ1] : (0:ℝ) ≤ 2*β-1)]
    rw [e]
    push_cast
    linarith only [h1,h2,h4,h5,h6,h7]

/-- A frontier for the generator a: at each level k ≤ R the generator splits
into a part keeping the level, the advancing term adv k and a part out k
commuting with the level; the detector q commutes with every level. -/
structure IsFrontier (R : ℕ) (a : A) (adv out : ℕ → A) (S : ℕ → A → Prop) (x q : A) :
    Prop where
  zero : ∀ k, S k 0
  add : ∀ k y z, S k y → S k z → S k (y+z)
  start : S 0 x
  stay : ∀ k, k ≤ R → ∀ y, S k y → S k (bracketStep (a-adv k-out k) y)
  step : ∀ k, k < R → ∀ y, S k y → S (k+1) (bracketStep (adv k) y)
  far : ∀ k, k ≤ R → ∀ y, S k y → bracketStep (out k) y=0
  blind : ∀ k, k ≤ R → ∀ y, S k y → y*q=q*y

/-- Pascal's rule for the bounds of the levels. -/
private theorem choose_rec {Λ b c : ℝ} (n k : ℕ) :
    Λ*(((n.choose (k+1):ℕ):ℝ)*Λ^(n-(k+1))*b^(k+1)*c)+b*(((n.choose k:ℕ):ℝ)*Λ^(n-k)*b^k*c)=
      (((n+1).choose (k+1):ℕ):ℝ)*Λ^(n+1-(k+1))*b^(k+1)*c := by
  rw [Nat.choose_succ_succ',Nat.add_sub_add_right]
  rcases Nat.lt_or_ge n (k+1) with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]
    push_cast
    ring
  · have e : n-k=(n-(k+1))+1 := by omega
    rw [e]
    push_cast
    ring

private theorem term_eq (R j : ℕ) (t Λ b c : ℝ) :
    t^(R+1+(j+1))/((R+1+(j+1)).factorial:ℝ)*
      ((((R+1+(j+1)).choose (R+1):ℕ):ℝ)*Λ^(R+1+(j+1)-(R+1))*b^(R+1)*c)=
      (b*t)^(R+1)/((R+1).factorial:ℝ)*c*((Λ*t)^(j+1)/((j+1).factorial:ℝ)) := by
  have hc : (((R+1+(j+1)).choose (R+1):ℕ):ℝ)*((R+1).factorial:ℝ)*((j+1).factorial:ℝ)=
      ((R+1+(j+1)).factorial:ℝ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (R+1) (j+1)
    rw [←Nat.choose_symm_add] at h
    exact_mod_cast h
  have h1 : ((R+1).factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((j+1).factorial:ℝ) ≠ 0 := by positivity
  have h3 : (((R+1+(j+1)).choose (R+1):ℕ):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [Nat.add_sub_cancel_left,←hc]
  field_simp
  ring

namespace IsFrontier
variable {R : ℕ} {a : A} {adv out : ℕ → A} {S : ℕ → A → Prop} {x q : A}
  (h : IsFrontier R a adv out S x q)
include h

theorem level_mem : ∀ n k, k ≤ R → S k (level a adv out x n k)
  | 0, 0, _ => h.start
  | 0, _+1, _ => h.zero _
  | n+1, 0, hk => h.stay 0 hk _ (level_mem n 0 hk)
  | n+1, k+1, hk => h.add _ _ _ (h.stay (k+1) hk _ (level_mem n (k+1) hk))
      (h.step k (by omega) _ (level_mem n k (by omega)))

/-- The detector commutes with the levels. -/
theorem levels_blind (n : ℕ) :
    (∑ k ∈ range (R+1), level a adv out x n k)*q=
      q*∑ k ∈ range (R+1), level a adv out x n k := by
  rw [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun k hk => h.blind k (Nat.lt_succ_iff.mp (mem_range.mp hk)) _
    (h.level_mem n k (Nat.lt_succ_iff.mp (mem_range.mp hk)))

/-- **Levels of the nested brackets.** -/
theorem iterate_eq : ∀ n, (bracketStep a)^[n] x=
    ∑ k ∈ range (R+1), level a adv out x n k+front a adv out x R n
  | 0 => by
    rw [Function.iterate_zero,id_eq,sum_range_succ']
    have h0 : ∑ k ∈ range R, level a adv out x 0 (k+1)=0 := sum_eq_zero fun _ _ => rfl
    rw [h0,zero_add]
    exact (add_zero x).symm
  | n+1 => by
    have hB : ∀ k ∈ range (R+1), bracketStep a (level a adv out x n k)=
        bracketStep (a-adv k-out k) (level a adv out x n k)+
          bracketStep (adv k) (level a adv out x n k) := fun k hk => by
      have hk' : k ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h0 := h.far k hk' _ (h.level_mem n k hk')
      obtain ⟨y,hy⟩ : ∃ y : A, y=level a adv out x n k := ⟨_,rfl⟩
      rw [←hy] at h0 ⊢
      have e : bracketStep a y=
          bracketStep (a-adv k-out k) y+bracketStep (adv k) y+bracketStep (out k) y := by
        simp only [bracketStep]
        noncomm_ring
      rw [e,h0,add_zero]
    have e1 : ∑ k ∈ range (R+1), level a adv out x (n+1) k=
        ∑ k ∈ range (R+1), bracketStep (a-adv k-out k) (level a adv out x n k)+
          ∑ k ∈ range R, bracketStep (adv k) (level a adv out x n k) := by
      rw [sum_range_succ' (fun k => level a adv out x (n+1) k),
        sum_range_succ' (fun k => bracketStep (a-adv k-out k) (level a adv out x n k))]
      have e2 : ∑ k ∈ range R, level a adv out x (n+1) (k+1)=
          ∑ k ∈ range R, bracketStep (a-adv (k+1)-out (k+1)) (level a adv out x n (k+1))+
            ∑ k ∈ range R, bracketStep (adv k) (level a adv out x n k) := by
        rw [←sum_add_distrib]
        exact sum_congr rfl fun _ _ => rfl
      rw [e2]
      change _+bracketStep (a-adv 0-out 0) (level a adv out x n 0)=_
      abel
    rw [Function.iterate_succ_apply',iterate_eq n,br_add,br_sum,sum_congr rfl hB,
      sum_add_distrib,e1,sum_range_succ (fun k => bracketStep (adv k) (level a adv out x n k)) R]
    change _=_+(bracketStep a (front a adv out x R n)+
      bracketStep (adv R) (level a adv out x n R))
    abel

theorem stay_norm {M β : ℝ} (hM : ‖a‖ ≤ M) (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β) {k : ℕ}
    (hk : k ≤ R) {y : A} (hy : S k y) :
    ‖bracketStep (a-adv k-out k) y‖ ≤ 2*(M+β)*‖y‖ := by
  have h0 := h.far k hk y hy
  have e : bracketStep (a-adv k-out k) y=
      bracketStep a y-bracketStep (adv k) y-bracketStep (out k) y := by
    simp only [bracketStep]
    noncomm_ring
  rw [e,h0,sub_zero]
  have h1 := br_norm a y
  have h2 := br_norm (adv k) y
  have h3 := norm_sub_le (bracketStep a y) (bracketStep (adv k) y)
  have h4 := mul_le_mul_of_nonneg_right hM (norm_nonneg y)
  have h5 := mul_le_mul_of_nonneg_right (hβ k hk) (norm_nonneg y)
  linarith only [h1,h2,h3,h4,h5]

/-- A term at the level k of B^n x has advanced k times and stayed n-k times. -/
theorem level_norm {M β : ℝ} (hM : ‖a‖ ≤ M) (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β) :
    ∀ n k, k ≤ R → ‖level a adv out x n k‖ ≤
      ((n.choose k:ℕ):ℝ)*(2*(M+β))^(n-k)*(2*β)^k*‖x‖
  | 0, 0, _ => by
    change ‖x‖ ≤ _
    rw [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,pow_zero,one_mul,one_mul,one_mul]
  | 0, k+1, _ => by
    change ‖(0:A)‖ ≤ _
    rw [norm_zero,Nat.choose_zero_succ,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
  | n+1, 0, hk => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 (Nat.zero_le R))
    have h1 := h.stay_norm hM hβ hk (h.level_mem n 0 hk)
    have h2 := level_norm hM hβ n 0 hk
    rw [Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,pow_zero,one_mul,mul_one] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2*(M+β))
    change ‖bracketStep (a-adv 0-out 0) (level a adv out x n 0)‖ ≤ _
    rw [pow_succ]
    linarith only [h1,h3]
  | n+1, k+1, hk => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 (Nat.zero_le R))
    have h1 := h.stay_norm hM hβ hk (h.level_mem n (k+1) hk)
    have h2 := br_norm (adv k) (level a adv out x n k)
    have i1 := level_norm hM hβ n (k+1) hk
    have i2 := level_norm hM hβ n k (by omega)
    have h3 := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 2*(M+β))
    have h4 : 2*‖adv k‖*‖level a adv out x n k‖ ≤
        2*β*(((n.choose k:ℕ):ℝ)*(2*(M+β))^(n-k)*(2*β)^k*‖x‖) :=
      mul_le_mul (by linarith only [hβ k (by omega)]) i2 (norm_nonneg _) (by positivity)
    have h5 := norm_add_le (bracketStep (a-adv (k+1)-out (k+1)) (level a adv out x n (k+1)))
      (bracketStep (adv k) (level a adv out x n k))
    change ‖bracketStep (a-adv (k+1)-out (k+1)) (level a adv out x n (k+1))+
      bracketStep (adv k) (level a adv out x n k)‖ ≤ _
    rw [←choose_rec n k]
    linarith only [h1,h2,h3,h4,h5]

/-- **Size of the front terms.** -/
theorem front_norm {M β : ℝ} (hM : ‖a‖ ≤ M) (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β) :
    ∀ n, ‖front a adv out x R n‖ ≤
      ((n.choose (R+1):ℕ):ℝ)*(2*(M+β))^(n-(R+1))*(2*β)^(R+1)*‖x‖
  | 0 => by
    change ‖(0:A)‖ ≤ _
    rw [norm_zero,Nat.choose_zero_succ,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
  | n+1 => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 (Nat.zero_le R))
    have h1 := br_norm a (front a adv out x R n)
    have h2 := br_norm (adv R) (level a adv out x n R)
    have i1 := front_norm hM hβ n
    have i2 := h.level_norm hM hβ n R le_rfl
    have h3 : 2*‖a‖*‖front a adv out x R n‖ ≤
        2*(M+β)*(((n.choose (R+1):ℕ):ℝ)*(2*(M+β))^(n-(R+1))*(2*β)^(R+1)*‖x‖) :=
      mul_le_mul (by linarith only [hM,hβ0]) i1 (norm_nonneg _) (by positivity)
    have h4 : 2*‖adv R‖*‖level a adv out x n R‖ ≤
        2*β*(((n.choose R:ℕ):ℝ)*(2*(M+β))^(n-R)*(2*β)^R*‖x‖) :=
      mul_le_mul (by linarith only [hβ R le_rfl]) i2 (norm_nonneg _) (by positivity)
    have h5 := norm_add_le (bracketStep a (front a adv out x R n))
      (bracketStep (adv R) (level a adv out x n R))
    change ‖bracketStep a (front a adv out x R n)+
      bracketStep (adv R) (level a adv out x n R)‖ ≤ _
    rw [←choose_rec n R]
    linarith only [h1,h2,h3,h4,h5]

/-- **The signal at the front.** For skew-adjoint a, the commutator of the
evolved x with the detector is its leading Taylor term up to the relative
error e^{Λt} - 1, Λ = 2(M+β). -/
theorem signal_ge (ha : a ∈ skewAdjoint A) {M β : ℝ} (hM : ‖a‖ ≤ M)
    (hβ : ∀ k, k ≤ R → ‖adv k‖ ≤ β) (hq : ‖q‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t^(R+1)/((R+1).factorial:ℝ)*‖advance adv x (R+1)*q-q*advance adv x (R+1)‖-
        2*((2*β*t)^(R+1)/((R+1).factorial:ℝ)*‖x‖*(Real.exp (2*(M+β)*t)-1)) ≤
      ‖transported a t x*q-q*transported a t x‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 (Nat.zero_le R))
  obtain ⟨Λ,hΛ⟩ : ∃ Λ : ℝ, Λ=2*(M+β) := ⟨_,rfl⟩
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]
    positivity
  obtain ⟨N,hN⟩ : ∃ N : A, N=advance adv x (R+1) := ⟨_,rfl⟩
  obtain ⟨X,hX⟩ : ∃ X : A, X=transported a t x := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c=(2*β*t)^(R+1)/((R+1).factorial:ℝ)*‖x‖ := ⟨_,rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  rw [←hΛ,←hN,←hX,←hc]
  -- the Taylor polynomial of order R+2+J
  have key (J : ℕ) : t^(R+1)/((R+1).factorial:ℝ)*‖N*q-q*N‖-2*(c*(Real.exp (Λ*t)-1)) ≤
      ‖X*q-q*X‖+2*((2*M*t)^(R+2+J)/((R+2+J).factorial:ℝ)*‖x‖) := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, m=R+2+J := ⟨_,rfl⟩
    rw [←hm]
    have hT := conj_taylor_remainder a ha m x t ht
    obtain ⟨Rem,hRem⟩ : ∃ Rem : A, Rem=X-bracketTaylor a x m t := ⟨_,rfl⟩
    rw [←hX,←hRem] at hT
    have hRemn : ‖Rem‖ ≤ (2*M*t)^m/(m.factorial:ℝ)*‖x‖ := by
      have h1 : ‖(bracketStep a)^[m] x‖ ≤ (2*M)^m*‖x‖ :=
        (iter_norm a x m).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith only [hM]) m) (norm_nonneg _))
      have h2 := hT.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      calc ‖Rem‖ ≤ t^m/(m.factorial:ℝ)*((2*M)^m*‖x‖) := h2
        _ = _ := by
          rw [mul_pow]
          ring
    have hpoly : bracketTaylor a x m t*q-q*bracketTaylor a x m t=
        ∑ n ∈ range m, (t^n/(n.factorial:ℝ)) •
          (front a adv out x R n*q-q*front a adv out x R n) := by
      rw [bracketTaylor,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [h.iterate_eq n,smul_mul_assoc,mul_smul_comm,←smul_sub,add_mul,mul_add,
        h.levels_blind n]
      congr 1
      abel
    have hfront0 : ∀ n ∈ range (R+1), (t^n/(n.factorial:ℝ)) •
        (front a adv out x R n*q-q*front a adv out x R n)=0 := fun n hn => by
      rw [front_eq_zero a adv out x R n (Nat.lt_succ_iff.mp (mem_range.mp hn)),zero_mul,
        mul_zero,sub_zero,smul_zero]
    obtain ⟨T,hTd⟩ : ∃ T : A, T=∑ j ∈ range J, (t^(R+2+j)/((R+2+j).factorial:ℝ)) •
        (front a adv out x R (R+2+j)*q-q*front a adv out x R (R+2+j)) := ⟨_,rfl⟩
    have hsplit : X*q-q*X=(t^(R+1)/((R+1).factorial:ℝ)) • (N*q-q*N)+T+(Rem*q-q*Rem) := by
      have e : X*q-q*X=(bracketTaylor a x m t*q-q*bracketTaylor a x m t)+(Rem*q-q*Rem) := by
        rw [hRem]
        noncomm_ring
      rw [e,hpoly,hm,sum_range_add,sum_range_succ,sum_eq_zero hfront0,zero_add,front_first,
        ←hN,←hTd]
    have hTn : ‖T‖ ≤ 2*(c*(Real.exp (Λ*t)-1)) := by
      have hterm : ∀ j ∈ range J, ‖(t^(R+2+j)/((R+2+j).factorial:ℝ)) •
          (front a adv out x R (R+2+j)*q-q*front a adv out x R (R+2+j))‖ ≤
            2*(c*((Λ*t)^(j+1)/((j+1).factorial:ℝ))) := fun j _ => by
        have e : R+2+j=R+1+(j+1) := by ring
        rw [e,norm_smul,Real.norm_of_nonneg (by positivity)]
        have h1 := comm_norm (front a adv out x R (R+1+(j+1))) q hq
        have h2 := h.front_norm hM hβ (R+1+(j+1))
        rw [←hΛ] at h2
        have h3 := term_eq R j t Λ (2*β) ‖x‖
        have h4 := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
          (by positivity : (0:ℝ) ≤ t^(R+1+(j+1))/((R+1+(j+1)).factorial:ℝ))
        rw [hc]
        linarith only [h3,h4]
      have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hΛ0 ht) (J+1)
      rw [sum_range_succ'] at hexp
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hexp
      have hs : ∑ j ∈ range J, (Λ*t)^(j+1)/((j+1).factorial:ℝ) ≤ Real.exp (Λ*t)-1 := by
        linarith only [hexp]
      calc ‖T‖ ≤ ∑ j ∈ range J, 2*(c*((Λ*t)^(j+1)/((j+1).factorial:ℝ))) := by
            rw [hTd]
            exact (norm_sum_le _ _).trans (sum_le_sum hterm)
        _ = 2*(c*∑ j ∈ range J, (Λ*t)^(j+1)/((j+1).factorial:ℝ)) := by
            rw [←mul_sum,←mul_sum]
        _ ≤ 2*(c*(Real.exp (Λ*t)-1)) := by
            have h9 := mul_le_mul_of_nonneg_left hs hc0
            linarith only [h9]
    have hlead : ‖(t^(R+1)/((R+1).factorial:ℝ)) • (N*q-q*N)‖=
        t^(R+1)/((R+1).factorial:ℝ)*‖N*q-q*N‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have h1 : (t^(R+1)/((R+1).factorial:ℝ)) • (N*q-q*N)=(X*q-q*X)-T-(Rem*q-q*Rem) := by
      rw [hsplit]
      abel
    have h2 := norm_sub_le ((X*q-q*X)-T) (Rem*q-q*Rem)
    have h3 := norm_sub_le (X*q-q*X) T
    have h4 := comm_norm Rem q hq
    rw [←h1,hlead] at h2
    linarith only [h2,h3,h4,hTn,hRemn]
  have hlim : Tendsto (fun J : ℕ => ‖X*q-q*X‖+
      2*((2*M*t)^(R+2+J)/((R+2+J).factorial:ℝ)*‖x‖)) atTop (𝓝 (‖X*q-q*X‖+2*(0*‖x‖))) := by
    have h0 : Tendsto (fun J : ℕ => (2*M*t)^(R+2+J)/((R+2+J).factorial:ℝ)) atTop (𝓝 0) := by
      have hh := (tendsto_add_atTop_iff_nat (R+2)).mpr
        (FloorSemiring.tendsto_pow_div_factorial_atTop (2*M*t))
      refine hh.congr fun J => ?_
      rw [Nat.add_comm J (R+2)]
    exact tendsto_const_nhds.add ((h0.mul_const _).const_mul 2)
  have h9 := ge_of_tendsto' hlim key
  rw [zero_mul,mul_zero,add_zero] at h9
  exact h9

end IsFrontier

#print axioms IsFrontier.signal_ge
#print axioms advance_sub_le
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
