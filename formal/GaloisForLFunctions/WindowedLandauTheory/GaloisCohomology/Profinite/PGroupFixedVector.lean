import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Invariants

/-! A finite representation in characteristic \(p\) of a \(p\)-group
has a nonzero fixed vector as soon as its space is nonzero. -/

namespace Representation

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]

theorem exists_ne_zero_mem_invariants_of_isPGroup
    (ρ : Representation (ZMod p) G V) (hG : IsPGroup p G) :
    ∃ x : V, x ≠ 0 ∧ x ∈ ρ.invariants := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : MulAction G V :=
    { smul := fun g x => ρ g x
      one_smul := fun x => congrArg (fun f : Module.End (ZMod p) V => f x) ρ.map_one
      mul_smul := fun g h x => congrArg (fun f : Module.End (ZMod p) V => f x) (ρ.map_mul g h) }
  have hcard : p ∣ Nat.card V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos : 0 < Module.finrank (ZMod p) V).ne'
  have hzero : (0 : V) ∈ MulAction.fixedPoints G V := fun g => (ρ g).map_zero
  obtain ⟨x, hx, hne⟩ :=
    hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hcard hzero
  exact ⟨x, hne.symm, hx⟩

end Representation

#print axioms Representation.exists_ne_zero_mem_invariants_of_isPGroup
