import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! The Herbrand quotient compares the two kernel-mod-image cardinalities of a periodic complex. -/

namespace GroundTheory.GroupCoh

section Card

theorem natCard_eq_ker_mul_range {X Y : Type*} [AddGroup X] [AddGroup Y] (φ : X →+ Y) :
    Nat.card X = Nat.card φ.ker * Nat.card φ.range := by
  rw [← AddSubgroup.index_ker φ, AddSubgroup.card_mul_index]

theorem finite_of_exact {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]
    (d : X →+ Y) (e : Y →+ Z) (h : e.ker = d.range) [Finite X] [Finite Z] : Finite Y := by
  have h1 : Finite d.range := Finite.of_surjective _ d.rangeRestrict_surjective
  have h2 : Finite e.ker := by rw [h]; exact h1
  apply Nat.finite_of_card_ne_zero
  rw [natCard_eq_ker_mul_range e]
  exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

theorem natCard_hexagon {X₁ X₂ X₃ X₄ X₅ X₆ : Type*} [AddGroup X₁] [AddGroup X₂] [AddGroup X₃]
    [AddGroup X₄] [AddGroup X₅] [AddGroup X₆]
    (d₁ : X₁ →+ X₂) (d₂ : X₂ →+ X₃) (d₃ : X₃ →+ X₄) (d₄ : X₄ →+ X₅) (d₅ : X₅ →+ X₆)
    (d₆ : X₆ →+ X₁) (e₁ : d₁.ker = d₆.range) (e₂ : d₂.ker = d₁.range) (e₃ : d₃.ker = d₂.range)
    (e₄ : d₄.ker = d₃.range) (e₅ : d₅.ker = d₄.range) (e₆ : d₆.ker = d₅.range) :
    Nat.card X₁ * Nat.card X₃ * Nat.card X₅ = Nat.card X₂ * Nat.card X₄ * Nat.card X₆ := by
  rw [natCard_eq_ker_mul_range d₁, natCard_eq_ker_mul_range d₂, natCard_eq_ker_mul_range d₃,
    natCard_eq_ker_mul_range d₄, natCard_eq_ker_mul_range d₅, natCard_eq_ker_mul_range d₆,
    e₁, e₂, e₃, e₄, e₅, e₆]
  ring

end Card

section Defs

variable {A : Type*} [AddCommGroup A]

abbrev KerModRange (f g : A →+ A) : Type _ :=
  f.ker ⧸ g.range.addSubgroupOf f.ker

def HasHerbrandQuotient (f g : A →+ A) : Prop :=
  Finite (KerModRange f g) ∧ Finite (KerModRange g f)

noncomputable def herbrandQuotient (f g : A →+ A) : ℚ :=
  (Nat.card (KerModRange f g) : ℚ) / Nat.card (KerModRange g f)

theorem range_le_ker {f g : A →+ A} (hfg : ∀ x, f (g x) = 0) : g.range ≤ f.ker := by
  intro y hy
  obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.1 hy
  exact AddMonoidHom.mem_ker.2 (hfg x)

theorem KerModRange.mk_eq_zero_iff {f g : A →+ A} (x : f.ker) :
    (QuotientAddGroup.mk x : KerModRange f g) = 0 ↔ (x : A) ∈ g.range := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem KerModRange.mk_eq_mk_iff {f g : A →+ A} (x y : f.ker) :
    (QuotientAddGroup.mk x : KerModRange f g) = QuotientAddGroup.mk y ↔
      (x : A) - y ∈ g.range := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

theorem natCard_ker_eq {f g : A →+ A} (hfg : ∀ x, f (g x) = 0) :
    Nat.card f.ker = Nat.card (KerModRange f g) * Nat.card g.range := by
  have h1 := AddSubgroup.card_mul_index (g.range.addSubgroupOf f.ker)
  have h2 : Nat.card (g.range.addSubgroupOf f.ker) = Nat.card g.range :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (range_le_ker hfg)).toEquiv
  rw [← h1, h2, mul_comm]
  rfl

theorem hasHerbrandQuotient_of_finite [Finite A] (f g : A →+ A) : HasHerbrandQuotient f g :=
  ⟨inferInstance, inferInstance⟩

theorem natCard_kerModRange_eq_of_finite [Finite A] {f g : A →+ A} (hfg : ∀ x, f (g x) = 0)
    (hgf : ∀ x, g (f x) = 0) : Nat.card (KerModRange f g) = Nat.card (KerModRange g f) := by
  have h1 := natCard_ker_eq hfg
  have h2 := natCard_ker_eq hgf
  have h3 := natCard_eq_ker_mul_range f
  have h4 := natCard_eq_ker_mul_range g
  have hf : 0 < Nat.card f.range := Nat.card_pos
  have hg : 0 < Nat.card g.range := Nat.card_pos
  have key : Nat.card (KerModRange f g) * (Nat.card g.range * Nat.card f.range) =
      Nat.card (KerModRange g f) * (Nat.card g.range * Nat.card f.range) := by
    calc _ = Nat.card f.ker * Nat.card f.range := by rw [h1]; ring
      _ = Nat.card g.ker * Nat.card g.range := by rw [← h3, ← h4]
      _ = _ := by rw [h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg hf) key

theorem herbrandQuotient_eq_one_of_finite [Finite A] {f g : A →+ A} (hfg : ∀ x, f (g x) = 0)
    (hgf : ∀ x, g (f x) = 0) : herbrandQuotient f g = 1 := by
  have hq : 0 < Nat.card (KerModRange g f) := Nat.card_pos
  rw [herbrandQuotient, natCard_kerModRange_eq_of_finite hfg hgf, div_self]
  exact_mod_cast hq.ne'

end Defs

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.herbrandQuotient_eq_one_of_finite
