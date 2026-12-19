import GaloisForLFunctions.HTGeometry.Distinctions.FreePrescription
import Mathlib.Data.ZMod.Basic

/-!
# Exact dimension test for independent measurements

One all-absent measurement for each shattered set determines the
weights. Counting functions to the group with two elements gives
the upper shattering bound, and complementation its dual. Equality
in either bound characterises simultaneous interpolation over
every abelian group.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I]

theorem sample_size (C : Set (Set I)) : Nat.card (C → Fin 2) = 2 ^ C.ncard := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_coe_set_eq]

theorem upper_shattering (C : Set (Set I)) : C.ncard ≤ (shattered C).ncard := by
  have w := Nat.card_le_card_of_injective _ (samples_injective (R := Fin 2) (C := C))
  rwa [sample_size,sample_size,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at w

theorem exact_upper : C.ncard = (shattered C).ncard ↔ Independent C := by
  constructor
  · intro e
    apply (free_iff_independent (R := Fin 2)).mp
    have g := (Fintype.bijective_iff_injective_and_card (samples (R := Fin 2) (C := C))).mpr
      ⟨samples_injective,by
        rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,sample_size,sample_size,e]⟩
    exact g.2
  intro h
  have e := Nat.card_congr (Equiv.ofBijective _ (free_samples (R := Fin 2) h))
  rw [sample_size,sample_size] at e
  exact le_antisymm (upper_shattering C)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e.ge)

omit [Fintype I] in
theorem complementary : compl '' fixedOutside C = (shattered Cᶜ)ᶜ := by
  ext A
  constructor
  · rintro ⟨T,t,rfl⟩
    exact opposite.mp t
  intro n
  exact ⟨Aᶜ,opposite.mpr (by rw [compl_compl]; exact n),compl_compl A⟩

omit [Fintype I] in
theorem Independent.flip (k : Independent C) : Independent Cᶜ := by
  intro A a
  apply opposite.mpr
  rw [compl_compl]
  intro t
  have w := opposite.mp (k t)
  rw [compl_compl] at w
  exact w a

omit [Fintype I] in
theorem dual_test : Independent Cᶜ ↔ Independent C :=
  ⟨fun t => compl_compl C ▸ t.flip,Independent.flip⟩

theorem opposite_sum (C : Set (Set I)) :
    (fixedOutside C).ncard + (shattered Cᶜ).ncard = Nat.card (Set I) := by
  rw [← Set.ncard_image_of_injective (fixedOutside C) compl_injective,complementary,
    add_comm,Set.ncard_add_ncard_compl]

theorem sandwich (C : Set (Set I)) :
    (fixedOutside C).ncard ≤ C.ncard ∧ C.ncard ≤ (shattered C).ncard := by
  have w := upper_shattering Cᶜ
  have t := opposite_sum C
  have v := Set.ncard_add_ncard_compl C
  exact ⟨by omega,upper_shattering C⟩

theorem exact_lower : (fixedOutside C).ncard = C.ncard ↔ Independent C := by
  have t := opposite_sum C
  have v := Set.ncard_add_ncard_compl C
  rw [← dual_test,← exact_upper]
  omega

theorem exact_test : (fixedOutside C).ncard = (shattered C).ncard ↔ Independent C := by
  have t := sandwich C
  exact ⟨fun e => exact_upper.mp (by omega),
    fun k => (exact_lower.mpr k).trans (exact_upper.mpr k)⟩

theorem two_defects (C : Set (Set I)) :
    (shattered C).ncard - (fixedOutside C).ncard =
      ((shattered C).ncard - C.ncard) + ((shattered Cᶜ).ncard - Cᶜ.ncard) := by
  have t := sandwich C
  have w := sandwich Cᶜ
  have g := opposite_sum C
  have z := Set.ncard_add_ncard_compl C
  omega

#print axioms upper_shattering
#print axioms exact_upper
#print axioms complementary
#print axioms dual_test
#print axioms opposite_sum
#print axioms sandwich
#print axioms exact_lower
#print axioms exact_test
#print axioms two_defects

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
