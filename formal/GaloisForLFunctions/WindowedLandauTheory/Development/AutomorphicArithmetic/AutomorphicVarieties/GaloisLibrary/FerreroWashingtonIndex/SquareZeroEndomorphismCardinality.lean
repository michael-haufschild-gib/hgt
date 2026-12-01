import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The kernel of a square-zero endomorphism contains its image.
A section over the image embeds the full group into two copies
of the kernel. -/

noncomputable section

namespace UpperTheory.V.FW

theorem finite_card_of_squareZero_additiveEnd {M : Type*} [AddCommGroup M]
    (f : M →+ M) (hsquare : ∀ x, f (f x) = 0) (b : ℕ) (hb : Finite f.ker ∧ Nat.card f.ker ≤ b) :
    Finite M ∧ Nat.card M ≤ b ^ 2 := by
  letI := hb.1
  let s := Function.invFun f
  have hs (x : M) : f (s (f x)) = f x := Function.invFun_eq ⟨x, rfl⟩
  let i (x : M) : f.ker × f.ker :=
    (⟨f x, hsquare x⟩, ⟨x - s (f x), by change f (x - s (f x)) = 0; rw [map_sub, hs, sub_self]⟩)
  have hi : Function.Injective i := by
    intro x y he
    have hxy : f x = f y := congrArg (fun t : f.ker × f.ker => t.1.val) he
    have hsub : x - s (f x) = y - s (f y) := congrArg (fun t : f.ker × f.ker => t.2.val) he
    rw [hxy] at hsub
    exact sub_left_inj.mp hsub
  refine ⟨Finite.of_injective i hi, (Nat.card_le_card_of_injective i hi).trans ?_⟩
  rw [Nat.card_prod, pow_two]
  exact Nat.mul_le_mul hb.2 hb.2

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.finite_card_of_squareZero_additiveEnd
