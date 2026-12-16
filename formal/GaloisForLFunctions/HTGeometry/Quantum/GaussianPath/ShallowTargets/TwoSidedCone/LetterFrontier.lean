import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.FrontierWord
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.SiteAverage

/-!
# Frontier words for bonds with any two letters, and two frontiers meeting

Let x_0, …, x_{R+1} be distinct sites, a ≠ b letters and
H = ∑_{j ≤ R} σ^a_{x_j} σ^b_{x_{j+1}}. Write B y = (-i)(y H - H y) = i[H, y] and
w_k = ∏_{i<k} σ^b_{x_i} σ^a_{x_i}. For k ≤ R+1

  B^k σ^b_{x_0} = (-2i)^k · w_k σ^b_{x_k} + (an operator behind k):

only the bond at the frontier acts, by σ^b σ^a - σ^a σ^b = 2 σ^b σ^a.

Run the path σ¹σ⁰ of 2r+2 bonds from both ends. Read backwards it is the path
σ⁰σ¹, so σ¹ enters from the right end as σ⁰ enters from the left. After r+1
brackets both frontiers stand at the middle site z, with the anticommuting
letters σ⁰ and σ¹; the remainders commute with the Pauli matrices of z, so the
parts acting at z are exactly the two frontier words, and

  ‖[Δ_z B^(r+1) σ⁰_{x_0}, Δ_z B^(r+1) σ¹_{x_{2r+2}}]‖ = 2^(2r+3).
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open UntouchedSites LocalPatches
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where

section Letters
variable {K : ℕ} (x : ℕ → Fin K) (R : ℕ) (a b : Fin 3)

/-- The bond σ^a σ^b from the j-th site of the path to the next. -/
def letterBond (j : ℕ) : Reg K := spin (x j) a * spin (x (j+1)) b

/-- The chain of the first R+1 bonds σ^a σ^b of the path. -/
def letterChain : Reg K := ∑ j ∈ range (R+1), letterBond x a b j

/-- The frontier word ∏_{i<k} σ^b_{x_i} σ^a_{x_i}. -/
def letterWord : ℕ → Reg K
  | 0 => 1
  | k+1 => letterWord k * (spin (x k) b * spin (x k) a)

variable {x R a b}

theorem letterWord_mem_unitary : ∀ k, letterWord x a b k ∈ unitary (Reg K)
  | 0 => one_mem _
  | k+1 => mul_mem (letterWord_mem_unitary k)
      (mul_mem (spin_mem_unitary _ _) (spin_mem_unitary _ _))

theorem commute_letterBond_of_behind {k j : ℕ} {Z : Reg K} (hZ : Z ∈ behind x R k)
    (hkj : k ≤ j) (hj : j ≤ R) : Commute Z (letterBond x a b j) :=
  (mem_behind.mp hZ j a hkj (by omega)).mul_right (mem_behind.mp hZ (j+1) b (by omega) (by omega))

private theorem bracket_letterChain (y : Reg K) :
    bracketStep ((-Complex.I) • letterChain x R a b) y =
      (-Complex.I) • ∑ j ∈ range (R+1), (y * letterBond x a b j - letterBond x a b j * y) := by
  rw [bracketStep, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, letterChain, Matrix.mul_sum,
    Matrix.sum_mul, ← sum_sub_distrib]

private theorem bracket_add (c y z : Reg K) :
    bracketStep c (y+z) = bracketStep c y + bracketStep c z := by
  simp only [bracketStep]
  noncomm_ring

private theorem bracket_smul (c y : Reg K) (w : ℂ) :
    bracketStep c (w • y) = w • bracketStep c y := by
  rw [bracketStep, bracketStep, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

section Distinct
variable (hx : ∀ i j, i ≤ R+1 → j ≤ R+1 → x i = x j → i = j)
include hx

theorem letterWord_mem_behind : ∀ k, k ≤ R+1 → letterWord x a b k ∈ behind x R k
  | 0, _ => Subalgebra.one_mem _
  | k+1, h => Subalgebra.mul_mem _
      (behind_mono (Nat.le_succ k) (letterWord_mem_behind k (by omega)))
      (Subalgebra.mul_mem _ (spin_mem_behind hx (Nat.lt_succ_self k) (by omega) b)
        (spin_mem_behind hx (Nat.lt_succ_self k) (by omega) a))

theorem letterBond_mem_behind {j k : ℕ} (hjk : j+1 < k) (hj : j+1 ≤ R+1) :
    letterBond x a b j ∈ behind x R k :=
  Subalgebra.mul_mem _ (spin_mem_behind hx (by omega) (by omega) a) (spin_mem_behind hx hjk hj b)

/-- The bracket moves an operator behind k to one behind k+1. -/
theorem bracket_letter_mem_behind {k : ℕ} {Z : Reg K} (hZ : Z ∈ behind x R k) :
    bracketStep ((-Complex.I) • letterChain x R a b) Z ∈ behind x R (k+1) := by
  rw [bracket_letterChain]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun j hj => ?_) _
  have hjR : j ≤ R := by
    have := mem_range.mp hj
    omega
  rcases Nat.lt_or_ge j k with h | h
  · have hb := letterBond_mem_behind (a := a) (b := b) hx (show j+1 < k+1 by omega)
      (show j+1 ≤ R+1 by omega)
    have hZ' := behind_mono (Nat.le_succ k) hZ
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hZ' hb) (Subalgebra.mul_mem _ hb hZ')
  · rw [(commute_letterBond_of_behind hZ h hjR).eq, sub_self]
    exact Subalgebra.zero_mem _

/-- **One step of the frontier.** -/
theorem bracket_letter_frontier (hab : a ≠ b) {k : ℕ} (hk : k ≤ R) {P : Reg K}
    (hP : P ∈ behind x R k) :
    ∃ Z ∈ behind x R (k+1),
      bracketStep ((-Complex.I) • letterChain x R a b) (P * spin (x k) b) =
        (-2*Complex.I) • (P * (spin (x k) b * spin (x k) a) * spin (x (k+1)) b) + Z := by
  have hW : P * spin (x k) b ∈ behind x R (k+1) :=
    Subalgebra.mul_mem _ (behind_mono (Nat.le_succ k) hP)
      (spin_mem_behind hx (Nat.lt_succ_self k) (by omega) b)
  refine ⟨(-Complex.I) • ∑ j ∈ (range (R+1)).erase k,
    (P * spin (x k) b * letterBond x a b j - letterBond x a b j * (P * spin (x k) b)), ?_, ?_⟩
  · refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun j hj => ?_) _
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hjR : j ≤ R := by
      have := mem_range.mp (mem_of_mem_erase hj)
      omega
    rcases Nat.lt_or_ge j k with h | h
    · have hb := letterBond_mem_behind (a := a) (b := b) hx (show j+1 < k+1 by omega)
        (show j+1 ≤ R+1 by omega)
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hW hb) (Subalgebra.mul_mem _ hb hW)
    · rw [(commute_letterBond_of_behind hW (show k+1 ≤ j by omega) hjR).eq, sub_self]
      exact Subalgebra.zero_mem _
  · rw [bracket_letterChain, ← add_sum_erase (range (R+1)) _ (mem_range.mpr (show k < R+1 by omega)),
      smul_add]
    congr 1
    have c1 : Commute P (spin (x k) a) := mem_behind.mp hP k a le_rfl (by omega)
    have c2 : Commute P (spin (x (k+1)) b) := mem_behind.mp hP (k+1) b (by omega) (by omega)
    have hne : x (k+1) ≠ x k := fun h => by
      have := hx (k+1) k (by omega) (by omega) h
      omega
    have c3 : Commute (spin (x (k+1)) b) (spin (x k) b) := spin_comm hne b b
    have ha := spin_anti (x k) hab
    have e : P * spin (x k) b * letterBond x a b k - letterBond x a b k * (P * spin (x k) b) =
        (2:ℂ) • (P * (spin (x k) b * spin (x k) a) * spin (x (k+1)) b) := by
      unfold letterBond
      calc P * spin (x k) b * (spin (x k) a * spin (x (k+1)) b) -
            spin (x k) a * spin (x (k+1)) b * (P * spin (x k) b)
          = P * spin (x k) b * spin (x k) a * spin (x (k+1)) b -
            spin (x k) a * (spin (x (k+1)) b * P) * spin (x k) b := by simp only [mul_assoc]
        _ = P * spin (x k) b * spin (x k) a * spin (x (k+1)) b -
            spin (x k) a * P * (spin (x (k+1)) b * spin (x k) b) := by
          rw [← c2.eq]
          simp only [mul_assoc]
        _ = P * spin (x k) b * spin (x k) a * spin (x (k+1)) b -
            P * (spin (x k) a * spin (x k) b) * spin (x (k+1)) b := by
          rw [c3.eq, ← c1.eq]
          simp only [mul_assoc]
        _ = (2:ℂ) • (P * (spin (x k) b * spin (x k) a) * spin (x (k+1)) b) := by
          rw [ha, two_smul]
          noncomm_ring
    rw [e, smul_smul]
    congr 1
    ring

/-- **Nested brackets along the path.** -/
theorem iter_bracket_letter_frontier (hab : a ≠ b) : ∀ k, k ≤ R+1 → ∃ Z ∈ behind x R k,
    (bracketStep ((-Complex.I) • letterChain x R a b))^[k] (spin (x 0) b) =
      (-2*Complex.I)^k • (letterWord x a b k * spin (x k) b) + Z
  | 0, _ => ⟨0, Subalgebra.zero_mem _, by
      rw [Function.iterate_zero, id_eq, pow_zero, one_smul, add_zero]
      exact (one_mul _).symm⟩
  | k+1, hk => by
    obtain ⟨Z, hZ, he⟩ := iter_bracket_letter_frontier hab k (by omega)
    obtain ⟨Z', hZ', he'⟩ := bracket_letter_frontier hx hab (show k ≤ R by omega)
      (letterWord_mem_behind hx k (by omega))
    refine ⟨(-2*Complex.I)^k • Z' + bracketStep ((-Complex.I) • letterChain x R a b) Z,
      Subalgebra.add_mem _ (Subalgebra.smul_mem _ hZ' _) (bracket_letter_mem_behind hx hZ), ?_⟩
    have hsucc : letterWord x a b (k+1) = letterWord x a b k * (spin (x k) b * spin (x k) a) := rfl
    rw [Function.iterate_succ_apply', he, bracket_add, bracket_smul, he', smul_add, smul_smul,
      pow_succ, hsucc]
    abel

end Distinct
end Letters

section Meeting
variable {K : ℕ} {x : ℕ → Fin K} {r : ℕ}

/-- The path read backwards from its site x_{2r+2}. -/
def reversePath (x : ℕ → Fin K) (r : ℕ) : ℕ → Fin K := fun i => x (2*r+2-i)

/-- Read backwards, the bonds σ¹σ⁰ of the path are bonds σ⁰σ¹. -/
theorem letterChain_reversePath (hx : ∀ i j, i ≤ 2*r+2 → j ≤ 2*r+2 → x i = x j → i = j) :
    letterChain (reversePath x r) (2*r+1) 0 1 = letterChain x (2*r+1) 1 0 := by
  simp only [letterChain]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [letterBond, reversePath]
  have e1 : 2*r+2-i = 2*r+1+1-1-i+1 := by omega
  have e2 : 2*r+2-(i+1) = 2*r+1+1-1-i := by omega
  rw [e1, e2]
  exact (spin_comm (fun h => by have := hx _ _ (by omega) (by omega) h; omega) 0 1).eq

/-- **Two frontiers meet at the middle site.** On a path of 2r+2 bonds σ¹σ⁰,
r+1 brackets carry σ⁰ from the left end and σ¹ from the right end to the middle
site; there the parts acting at that site are the two frontier words, with the
anticommuting letters σ⁰ and σ¹, and their commutator has norm 2^(2r+3). -/
theorem norm_meeting_commutator (hx : ∀ i j, i ≤ 2*r+2 → j ≤ 2*r+2 → x i = x j → i = j) :
    ‖siteActive (x (r+1))
        ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x 0) 0)) *
      siteActive (x (r+1))
        ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x (2*r+2)) 1)) -
      siteActive (x (r+1))
        ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x (2*r+2)) 1)) *
      siteActive (x (r+1))
        ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x 0) 0))‖ =
      2^(2*r+3) := by
  have hxR : ∀ i j, i ≤ 2*r+1+1 → j ≤ 2*r+1+1 → x i = x j → i = j :=
    fun i j hi hj h => hx i j (by omega) (by omega) h
  have hx' : ∀ i j, i ≤ 2*r+1+1 → j ≤ 2*r+1+1 →
      reversePath x r i = reversePath x r j → i = j := fun i j hi hj h => by
    have := hx (2*r+2-i) (2*r+2-j) (by omega) (by omega) h
    omega
  have hrev0 : reversePath x r 0 = x (2*r+2) := rfl
  have hrevz : reversePath x r (r+1) = x (r+1) := by
    show x (2*r+2-(r+1)) = x (r+1)
    exact congrArg x (by omega)
  -- the frontier from the left end, and from the right end along the reversed path
  obtain ⟨ZL, hZL, hL⟩ := iter_bracket_letter_frontier hxR (show (1:Fin 3) ≠ 0 by decide) (r+1)
    (by omega)
  obtain ⟨ZR, hZR, hR⟩ := iter_bracket_letter_frontier hx' (show (0:Fin 3) ≠ 1 by decide) (r+1)
    (by omega)
  rw [letterChain_reversePath hx, hrev0, hrevz] at hR
  obtain ⟨P, hPd⟩ : ∃ P : Reg K, P = letterWord x 1 0 (r+1) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : Reg K, Q = letterWord (reversePath x r) 0 1 (r+1) := ⟨_, rfl⟩
  have hPb : P ∈ behind x (2*r+1) (r+1) := by
    rw [hPd]
    exact letterWord_mem_behind hxR (r+1) (by omega)
  have hQb : Q ∈ behind (reversePath x r) (2*r+1) (r+1) := by
    rw [hQd]
    exact letterWord_mem_behind hx' (r+1) (by omega)
  have hPu : P ∈ unitary (Reg K) := by
    rw [hPd]
    exact letterWord_mem_unitary _
  have hQu : Q ∈ unitary (Reg K) := by
    rw [hQd]
    exact letterWord_mem_unitary _
  have cP (c : Fin 3) : Commute P (spin (x (r+1)) c) := mem_behind.mp hPb (r+1) c le_rfl (by omega)
  have cQ (c : Fin 3) : Commute Q (spin (x (r+1)) c) := by
    have h := mem_behind.mp hQb (r+1) c le_rfl (by omega)
    rwa [hrevz] at h
  have cZL (c : Fin 3) : Commute ZL (spin (x (r+1)) c) :=
    mem_behind.mp hZL (r+1) c le_rfl (by omega)
  have cZR (c : Fin 3) : Commute ZR (spin (x (r+1)) c) := by
    have h := mem_behind.mp hZR (r+1) c le_rfl (by omega)
    rwa [hrevz] at h
  -- the two frontier words act on disjoint halves of the path
  have hPQ : Commute P Q := by
    have key : ∀ k, k ≤ r+1 → Commute (letterWord x 1 0 k) Q := by
      intro k
      induction k with
      | zero => intro _; exact Commute.one_left Q
      | succ k ih =>
        intro hk
        have cs (c : Fin 3) : Commute (spin (x k) c) Q := by
          have h := mem_behind.mp hQb (2*r+2-k) c (by omega) (by omega)
          have e : reversePath x r (2*r+2-k) = x k := by
            show x (2*r+2-(2*r+2-k)) = x k
            exact congrArg x (by omega)
          rw [e] at h
          exact h.symm
        show Commute (letterWord x 1 0 k * (spin (x k) 0 * spin (x k) 1)) Q
        exact (ih (by omega)).mul_left ((cs 0).mul_left (cs 1))
    rw [hPd]
    exact key (r+1) le_rfl
  have hAL : siteActive (x (r+1))
      ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x 0) 0)) =
        (-2*Complex.I)^(r+1) • (P * spin (x (r+1)) 0) := by
    rw [hL, map_add, map_smul, ← hPd, siteActive_mul_spin (cP 0) (cP 2),
      siteActive_of_commute (cZL 0) (cZL 2), add_zero]
  have hAR : siteActive (x (r+1))
      ((bracketStep ((-Complex.I) • letterChain x (2*r+1) 1 0))^[r+1] (spin (x (2*r+2)) 1)) =
        (-2*Complex.I)^(r+1) • (Q * spin (x (r+1)) 1) := by
    rw [hR, map_add, map_smul, ← hQd, siteActive_mul_spin (cQ 0) (cQ 2),
      siteActive_of_commute (cZR 0) (cZR 2), add_zero]
  rw [hAL, hAR]
  obtain ⟨s0, hs0⟩ : ∃ s0 : Reg K, s0 = spin (x (r+1)) 0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : Reg K, s1 = spin (x (r+1)) 1 := ⟨_, rfl⟩
  have hs01 : s0 * s1 = -(s1 * s0) := by
    rw [hs0, hs1]
    exact spin_anti (x (r+1)) (show (0:Fin 3) ≠ 1 by decide)
  have cQ0 : Commute Q s0 := by rw [hs0]; exact cQ 0
  have cP1 : Commute P s1 := by rw [hs1]; exact cP 1
  have hu : P * Q * (s0 * s1) ∈ unitary (Reg K) := by
    rw [hs0, hs1]
    exact mul_mem (mul_mem hPu hQu) (mul_mem (spin_mem_unitary _ _) (spin_mem_unitary _ _))
  rw [← hs0, ← hs1]
  have h1 : P * s0 * (Q * s1) = P * Q * (s0 * s1) := by
    calc P * s0 * (Q * s1) = P * (s0 * Q) * s1 := by simp only [mul_assoc]
      _ = P * Q * (s0 * s1) := by
        rw [← cQ0.eq]
        simp only [mul_assoc]
  have h2 : Q * s1 * (P * s0) = -(P * Q * (s0 * s1)) := by
    calc Q * s1 * (P * s0) = Q * (s1 * P) * s0 := by simp only [mul_assoc]
      _ = P * Q * (s1 * s0) := by
        rw [← cP1.eq, ← mul_assoc Q P, ← hPQ.eq]
        simp only [mul_assoc]
      _ = -(P * Q * (s0 * s1)) := by rw [hs01, mul_neg, neg_neg]
  have e : ((-2*Complex.I)^(r+1) • (P * s0)) * ((-2*Complex.I)^(r+1) • (Q * s1)) -
      ((-2*Complex.I)^(r+1) • (Q * s1)) * ((-2*Complex.I)^(r+1) • (P * s0)) =
        (2*((-2*Complex.I)^(r+1))^2) • (P * Q * (s0 * s1)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      h1, h2, ← smul_sub, sub_neg_eq_add, ← two_smul ℂ (P * Q * (s0 * s1)), smul_smul]
    congr 1
    ring
  have hn : ‖(-2*Complex.I)‖ = 2 := by simp
  have h2n : ‖(2:ℂ)‖ = 2 := by simp
  rw [e, norm_smul, CStarRing.norm_of_mem_unitary hu, mul_one, norm_mul, norm_pow, norm_pow, hn,
    h2n]
  ring

end Meeting

#print axioms iter_bracket_letter_frontier
#print axioms norm_meeting_commutator
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
