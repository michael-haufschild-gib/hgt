import GaloisForLFunctions.HTGeometry.ConstraintRelativity.GhostChoice
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactOrTransfer

/-!
# Detecting the ghost image at precision p³

All p candidates have a single generator modulo p². The actual ghost
image is exactly the one failing modulo p³. Each competing order has
one generator that works through every finite power of p.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open GaloisForLFunctions.AbsoluteGeometryOfSpecZ

variable {p : ℕ+} {D : Subalgebra ℤ (Fin 3 → ℤ)}

theorem ghost_obstruction (hp : p.Prime) (h : Pairs ((p : ℕ) : ℤ) (p : ℕ) D) :
    D = (ghostMap p).range ↔ ¬ AtContact ((p : ℕ) : ℤ) (p : ℕ) D := by
  have hn : (p : ℕ).Prime := hp
  rw [transfer_selects hp h,ghost_transfer hp,
    single_or_transfer (maximal_prime hn) (sep_prime hn) h,not_not]

theorem ghost_threshold (hp : p.Prime) (h : Pairs ((p : ℕ) : ℤ) (p : ℕ) D) :
    (∃ z ∈ D, Approximates D z (((p : ℕ) : ℤ)^2)) ∧
    (D = (ghostMap p).range ↔ ¬ ∃ z ∈ D, Approximates D z (((p : ℕ) : ℤ)^3)) ∧
    (D ≠ (ghostMap p).range ↔ ∃ z ∈ D, ∀ n : ℕ, Approximates D z (((p : ℕ) : ℤ)^n)) := by
  refine ⟨by rw [pow_two];exact before_contact h,?_,?_⟩
  · rw [ghost_obstruction hp h,pow_succ,pow_two]
    rfl
  · rw [ne_eq,ghost_obstruction hp h,not_not]
    constructor
    · intro e
      obtain ⟨z,hz,hg⟩ := (contact_iff_all h).mp e
      refine ⟨z,hz,?_⟩
      intro n x hx
      obtain ⟨y,hy,he⟩ := hg n x hx
      exact ⟨y,hy,fun i => dvd_trans (dvd_mul_left _ _) (he i)⟩
    rintro ⟨z,hz,hg⟩
    exact ⟨z,hz,by rw [← pow_two,← pow_succ];exact hg 3⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
