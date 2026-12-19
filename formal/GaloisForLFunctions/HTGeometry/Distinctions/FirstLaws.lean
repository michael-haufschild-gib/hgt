import GaloisForLFunctions.HTGeometry.Distinctions.LawSeparation

/-!
# Laws with minimal output resolution

A law always giving at most one distinction forgets all unrestricted
inputs. On first inputs its kernel is a character of the group of
disagreements, recorded as the class of zero. Every such character
gives a law. No requirement of linearity enters the output test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I : Type u} {B : Set I} {F : Operation B} {K : Set (Set I)}

def Small (F : Operation B) : Prop := ∀ (X : Type u) (a : Family B X), Narrow (F X a)

/-- The accepted differences are the zero class of a binary character.
The trivial character is allowed. -/
def Character (K : Set (Set I)) : Prop :=
  ∀ D E, toggle D E ∈ K ↔ (D ∈ K ↔ E ∈ K)

theorem Character.linear (k : Character K) : Linear K := by
  have z := (k ∅ ∅).mpr Iff.rfl
  rw [toggle_zero] at z
  exact ⟨z,fun _ _ p q => (k _ _).mpr (iff_of_true p q)⟩

theorem Small.forgets (h : Natural F) (w : Small F) {D : Set I} (o : D ⊆ Bᶜ) :
    D ∈ kernel F := by
  let a := refineAt (fork B ∅ ∅) D o
  have t := w _ a left middle right
  rw [h.formula,h.formula,h.formula] at t
  have l : diff a left middle = D := by rw [diff_refine _ _ _ lm,fork_left,Set.empty_union]
  have m : diff a middle right = D := by rw [diff_refine _ _ _ mr,fork_right,Set.empty_union]
  have r : diff a left right = D := by
    rw [diff_refine _ _ _ lr,fork_ends,toggle_zero,Set.empty_union]
  rw [l,m,r] at t
  exact t.elim id (fun k => k.elim id id)

theorem small_iff (h : Natural F) : Small F ↔ Character (kernel F) ∧ (∀ S ⊆ Bᶜ, S ∈ kernel F) := by
  constructor
  · intro w
    refine ⟨?_,fun _ => Small.forgets h w⟩
    intro D E
    by_cases i : D ∈ kernel F
    · rw [h.valid.1.shift i]
      tauto
    by_cases j : E ∈ kernel F
    · rw [toggle_commute,h.valid.1.shift j]
      tauto
    have t := w _ (fork B D E) left middle right
    rw [h.formula,h.formula,h.formula,fork_left,fork_right,fork_ends] at t
    exact iff_of_true ((t.resolve_left i).resolve_left j) (iff_of_false i j)
  rintro ⟨k,m⟩ X a x y z
  rw [h.formula,h.formula,h.formula]
  by_cases i : diff a x y ∈ kernel F
  · exact .inl i
  by_cases j : diff a y z ∈ kernel F
  · exact .inr (.inl j)
  right; right
  rw [triangle_diff,k]
  have g := (k _ _).mpr (iff_of_false i j)
  exact iff_of_true g (m _ (three_outside _ _ _ _))

theorem ignores (h : Natural F) (w : Small F) (D : Set I) :
    D ∈ kernel F ↔ D ∩ B ∈ kernel F := by
  refine ⟨fun i => h.valid.inner i,fun i => ?_⟩
  have t := Small.forgets h w (D := D \ B) (fun _ v => v.2)
  exact toggle_parts D B ▸ h.valid.1.2 i t

theorem no_small {F : Operation (∅ : Set I)} (h : Natural F) (w : Small F)
    (X : Type u) (a : Family ∅ X) (x y : X) : (F X a) x y :=
  (h.formula a x y).mpr (Small.forgets h w (fun _ _ k => k.elim))

theorem character_valid (c : Character K) (k : ∀ S ⊆ Bᶜ, S ∈ K) : Valid B K :=
  ⟨c.linear,fun _ _ _ _ w => k _ w⟩

def smallClassification (B : Set I) :
    {F : Operation B // Natural F ∧ Small F} ≃
      {K : Set (Set I) // Character K ∧ ∀ S ⊆ Bᶜ, S ∈ K} where
  toFun F := ⟨kernel F.val,(small_iff F.property.1).mp F.property.2⟩
  invFun K := by
    let v := character_valid K.property.1 K.property.2
    exact ⟨v.law,v.natural,(small_iff v.natural).mpr (by rw [v.exact_kernel]; exact K.property)⟩
  left_inv F := by
    let v := character_valid ((small_iff F.property.1).mp F.property.2).1
      (fun S => Small.forgets F.property.1 F.property.2 (D := S))
    exact Subtype.ext (Natural.ext v.natural F.property.1 v.exact_kernel)
  right_inv K := Subtype.ext (character_valid K.property.1 K.property.2).exact_kernel

#print axioms Character.linear
#print axioms small_iff
#print axioms Small.forgets
#print axioms ignores
#print axioms no_small
#print axioms smallClassification

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
