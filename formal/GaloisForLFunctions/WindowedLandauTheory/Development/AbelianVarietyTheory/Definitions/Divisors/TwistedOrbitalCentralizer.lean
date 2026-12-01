import Mathlib

/-! Twisted conjugation fixes a subgroup. Averaging a function
over its right stabilizer uses the corresponding coset sum. -/

noncomputable section

namespace GlobalTheory.BCT

section Generic

variable {G : Type} [Group G]

def twCent (θ : G →* G) (δ : G) : Subgroup G where
  carrier := {g | g * δ = δ * θ g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_mul] at *
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, map_inv] at *
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right]

def TwCl (θ : G →* G) : Type := Quot fun x y : G => ∃ g, y = g⁻¹ * x * θ g

def TwCl.rep {θ : G →* G} (c : TwCl θ) : G := Quot.out c

def rStab {H : Type} [Group H] (u : H → ℂ) : Subgroup H where
  carrier := {k | ∀ x, u (x * k) = u x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    rw [← ha (x * a⁻¹), inv_mul_cancel_right]

def avg {H : Type} [Group H] (u : H → ℂ) : ℂ := ((rStab u).index : ℂ)⁻¹ * ∑ᶠ q : H ⧸ rStab u, u q.out

end Generic

end GlobalTheory.BCT

#print axioms GlobalTheory.BCT.twCent
