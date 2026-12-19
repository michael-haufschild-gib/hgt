import GaloisForLFunctions.HTGeometry.Distinctions.TranslatedQuestions

/-!
# Only five group elements can remain

Any moved point of a normalized map is inverted. Test that
point and any third point together with the identity. The
third point must be the square of the moved point or a
square root. Applying the same test to its inverse bounds
the whole group by five powers of the moved element.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

namespace Regular

variable {G : Type*} [Group G] {a b c d : G} {φ ψ : G → G} {A : Set G}

theorem Uniform.triple (h : Uniform φ) (k : φ 1 = 1) (p : φ a = a⁻¹)
    (n : a⁻¹ ≠ a) (b₁ : b ≠ 1) (b₂ : b ≠ a) (b₃ : b ≠ a⁻¹) :
    φ b = b⁻¹ ∧ (b = a * a ∨ b * b = a) := by
  have a₁ : a ≠ 1 := fun e => n (by rw [e,inv_one])
  obtain ⟨x,m,t⟩ := h.at_subset k (show 1 ∈ ({1,a,b} : Set G) from .inl rfl)
  rw [Set.image_insert_eq,Set.image_pair,k,p] at t
  have u := (t 1).mp (.inl rfl)
  have v := (t a).mp (.inr (.inl rfl))
  have w := (t b).mp (.inr (.inr rfl))
  rcases (show x = 1 ∨ x = a ∨ x = b from m) with l|l|l
  · have r := (t a⁻¹).mpr (by rw [l,inv_one,one_mul]; exact .inr (.inl rfl))
    exact (Or.elim r (mt inv_eq_one.mp a₁)
      (fun j => Or.elim j n (Ne.symm b₃))).elim
  · rw [l] at w
    have e : a⁻¹ * b = φ b := by
      rcases w with j|j|j
      · exact (b₂ (inv_mul_eq_one.mp j).symm).elim
      · exact (b₁ (mul_left_cancel ((show a⁻¹ * b = a⁻¹ from j).trans
          (mul_one _).symm))).elim
      exact j
    have c := (h.pair k b).resolve_left (fun r =>
      a₁ (inv_eq_one.mp (mul_right_cancel ((e.trans r).trans (one_mul _).symm))))
    have d := inv_mul_eq_iff_eq_mul.mp (e.trans c)
    exact ⟨c,.inr ((congrArg (fun z => z * b) d).trans (inv_mul_cancel_right a b))⟩
  rw [l,mul_one] at u
  have e : φ b = b⁻¹ := by
    rcases u with j|j|j
    · exact (b₁ (inv_eq_one.mp j)).elim
    · exact (b₂ (inv_injective j)).elim
    exact (show b⁻¹ = φ b from j).symm
  rw [l,e] at v
  have z : b⁻¹ * a = a⁻¹ := by
    rcases v with j|j|j
    · exact (b₂ (inv_mul_eq_one.mp j)).elim
    · exact j
    exact (a₁ (mul_left_cancel ((show b⁻¹ * a = b⁻¹ from j).trans
      (mul_one _).symm))).elim
  have d := inv_mul_eq_iff_eq_mul.mp z
  exact ⟨e,.inl ((congrArg (fun y => y * a) d).trans (inv_mul_cancel_right b a)).symm⟩

def Five (a : G) := ∀ b, b = 1 ∨ b = a ∨ b = a⁻¹ ∨ b = a * a ∨ b = a⁻¹ * a⁻¹

theorem Uniform.five (h : Uniform φ) (k : φ 1 = 1) (p : φ a = a⁻¹) (n : a⁻¹ ≠ a) :
    Five a := by
  intro b
  by_cases b₁ : b = 1
  · exact .inl b₁
  right
  by_cases b₂ : b = a
  · exact .inl b₂
  right
  by_cases b₃ : b = a⁻¹
  · exact .inl b₃
  right
  rcases (h.triple k p n b₁ b₂ b₃).2 with r|r
  · exact .inl r
  rcases (h.triple (b := b⁻¹) k p n (mt inv_eq_one.mp b₁)
    (mt inv_eq_iff_eq_inv.mp b₃) (fun u => b₂ (inv_injective u))).2 with t|t
  · exact .inr (by simpa only [inv_inv,mul_inv_rev] using congrArg Inv.inv t)
  exact (n (by rw [← r,mul_inv_rev,t,r])).elim

#print axioms Uniform.triple
#print axioms Uniform.five

end Regular

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
