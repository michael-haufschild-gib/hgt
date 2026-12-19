import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PairColengths
import GaloisForLFunctions.HilbertMetric.Kernels.OneSensorLimit

/-!
# Colength and visibility on every level of the three-site tree

The first contact N and the extra contact k fix all three proper
images. The additional ideal X^h contributes h to the state dimension
and twice that amount to the optimal scalar rank. All N levels are
possible. Full scalar visibility means precisely h = N.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame HilbertMetric.PolynomialFrame.Memory
namespace Contacts
variable {N k h t : ℕ} {r s : ℝ[X]} {I J : Ideal ℝ[X]}

open HilbertMetric.PolynomialFrame.Deletion
variable {S : Finset (Fin 3)} {i j : Fin 3}
theorem third_site (g : good N k (power h) r) :
    level 2 (family g) = N + k + h := by
  have f (m : ℕ) : level 2 (family g) ≤ N+k+m ↔ h ≤ m := by
    have he : (X:ℝ[X])^(N+k+m) • mark (2:Fin 3) =
        (X:ℝ[X])^m • spike (X^N) (X^k) 1 := by
      rw [add_comm (N+k) m,pow_add,mul_smul,pow_add]
      congr 1
      apply ext3 <;> simp [mark_at,spike]
    rw [level,lateness_iff (depth g),he,spike_test,power,Ideal.mem_span_singleton,
      pow_dvd_pow_iff X_ne_zero not_isUnit_X]
  have hmin : N+k ≤ level 2 (family g) := by
    have hx := at_lateness (depth g) (mark 2)
    have e := (pair_second g _ _).mp ⟨_,hx,rfl,rfl⟩
    rw [Pi.smul_apply,Pi.smul_apply,mark_at,mark_at,if_pos rfl,if_neg (by decide : (2:Fin 3) ≠ 1),
      smul_zero,smul_eq_mul,mul_one,sub_zero,← pow_add,
      pow_dvd_pow_iff X_ne_zero not_isUnit_X] at e
    exact e
  exact le_antisymm ((f h).mpr le_rfl) (by
    have := (f (level 2 (family g)-(N+k))).mp (by omega)
    omega)

theorem colength (g : good N k (power h) r) : loss (family g) = 2*N + k + h := by
  have e := level_size (depth g) 2
  rw [(principal g).1,third_site] at e
  omega

theorem all_lengths (g : good N k (power h) r) :
    level 0 (family g) = N+h ∧ level 1 (family g) = N+k+h ∧ level 2 (family g) = N+k+h := by
  have x := level_size (depth g) 0
  have y := level_size (depth g) 1
  rw [(principal g).2.2,colength] at x
  rw [(principal g).2.1,colength] at y
  exact ⟨by omega,by omega,third_site g⟩

theorem optimum (g : good N k (power h) r) :
    relationCount (family g) = N + k + 2*h := by
  have e := state_balance (depth g)
  obtain ⟨h₀,h₁,h₂⟩ := all_lengths g
  change loss _ + _ = ∑ i, level i (family g) at e
  rw [Fin.sum_univ_three,colength,h₀,h₁,h₂] at e
  omega

theorem invisible (g : good N k (power h) r) : unseen (family g) = N - h := by
  rw [unseen,colength, optimum]
  omega

theorem exact_observation (g : good N k (power h) r) :
    (∃ z, Distinguishes (depth g) (algebra g) z) ↔ h = N := by
  rw [all_states,← state_balance (depth g),colength,optimum]
  omega

end Contacts

end
end HTGeometry.ConstraintRelativity.ThreeBranches
