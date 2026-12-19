import GaloisForLFunctions.HilbertMetric.Kernels.DirectedLag
import GaloisForLFunctions.HilbertMetric.Kernels.CyclicLength
import GaloisForLFunctions.HTGeometry.Thermofield.TreeProducts

/-!
# Comparing words of laws directly

A control is a polynomial multiplier sending every signal from a
source to a target. In a word the same source supplies each letter.
A comparison of words must carry the available control products
for every source. These requirements determine precisely the
orders in the simultaneous thermal experiment.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace SharedControl
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree

variable {A : κ → Family ι} {L H : Family ι} {n : ℕ} {p q : ℝ[X]}

def Carries (L H : Family ι) (p : ℝ[X]) := ∀ x ∈ H, p • x ∈ L

theorem witness (h : Depth N L) (H : Family ι) : ∃ x ∈ H, lateness L x = lag L H := by
  by_cases hz : lag L H = 0
  · exact ⟨0,H.zero_mem,((lateness_zero h _).mpr L.zero_mem).trans hz.symm⟩
  have hn : ¬ Absorbs L H (lag L H - 1) :=
    fun e => (show lag L H - 1 < lag L H by omega).not_ge (lag_le e)
  obtain ⟨x,hn⟩ := not_forall.mp hn
  obtain ⟨hx,hne⟩ := not_forall.mp hn
  have ha := lateness_le (absorbs_lag h H x hx)
  rw [← lateness_iff h] at hne
  exact ⟨x,hx,by omega⟩

theorem carries (h : Depth N L) (H : Family ι) (p : ℝ[X]) :
    Carries L H p ↔ X^(lag L H) ∣ p := by
  constructor
  · obtain ⟨x,hx,he⟩ := witness h H
    rw [← he,← lateness_dvd h]
    exact fun e => e x hx
  rintro ⟨q,rfl⟩ x hx
  rw [mul_comm,mul_smul]
  exact h.1 _ _ (absorbs_lag h H x hx)

/-- Polynomial multiples of products formed from the same source. -/
def Available (A : κ → Family ι) (a : κ) (u : Fin n → κ) (p : ℝ[X]) :=
  ∃ c : Fin n → ℝ[X], (∀ j, Carries (A (u j)) (A a) (c j)) ∧ (∏ j, c j) ∣ p

theorem available (h : ∀ i, Depth N (A i)) (a : κ) (u : Fin n → κ) (p : ℝ[X]) :
    Available A a u p ↔ X^(total (lags A) u a) ∣ p := by
  let c : Fin n → ℝ[X] := fun j => X^(lag (A (u j)) (A a))
  have hc : (∏ j, c j) = X^(total (lags A) u a) :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun j => lags A (u j) a) X
  rw [← hc]
  constructor
  · rintro ⟨b,hb,he⟩
    exact (Finset.prod_dvd_prod_of_dvd c b
      (fun j _ => (carries (h _) _ _).mp (hb j))).trans he
  exact fun he => ⟨c,fun j => (carries (h _) _ _).mpr dvd_rfl,he⟩

def Preserves (A : κ → Family ι) (u v : Fin n → κ) (p : ℝ[X]) :=
  ∀ a q, Available A a v q → Available A a u (p*q)

theorem preserves (h : ∀ i, Depth N (A i)) (u v : Fin n → κ) (p : ℝ[X]) :
    Preserves A u v p ↔
      ∀ a, X^(total (lags A) u a) ∣ p * X^(total (lags A) v a) := by
  simp only [Preserves,available h]
  refine ⟨fun e a => e a _ dvd_rfl,?_⟩
  rintro e a _ ⟨b,rfl⟩
  rw [← mul_assoc]
  exact dvd_mul_of_dvd_left (e a) b

theorem commutation (i j : ℕ) (p : ℝ[X]) :
    X^i ∣ p * X^j ↔ X^(i-j) ∣ p := by
  by_cases he : i ≤ j
  · rw [Nat.sub_eq_zero_of_le he,pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_right (pow_dvd_pow X he) _) (one_dvd _)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge he)
  rw [pow_add,Nat.add_sub_cancel_left,mul_comm p]
  constructor
  · rintro ⟨q,hq⟩
    rw [mul_assoc] at hq
    exact ⟨q,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hq⟩
  exact mul_dvd_mul_left _

variable [Fintype κ]

theorem principal (h : ∀ i, Depth N (A i)) (u v : Fin n → κ) (p : ℝ[X]) :
    Preserves A u v p ↔ X^(orders (lags A) n u v) ∣ p := by
  rw [preserves h]
  simp only [commutation]
  constructor
  · intro he
    rcases (presents_distance (together (Tree.row (lags A)) n) u v).2 with hz|⟨a,ha⟩
    · rw [orders,hz,pow_zero]
      exact one_dvd _
    have ht : total (lags A) u a = orders (lags A) n u v + total (lags A) v a := ha
    simpa only [ht,Nat.add_sub_cancel] using he a
  intro hp a
  exact (pow_dvd_pow X (show total (lags A) u a - total (lags A) v a ≤
    orders (lags A) n u v from Nat.sub_le_iff_le_add.mpr
      ((presents_distance (together (Tree.row (lags A)) n) u v).1 a))).trans hp

end SharedControl

end
end HilbertMetric.PolynomialFrame
