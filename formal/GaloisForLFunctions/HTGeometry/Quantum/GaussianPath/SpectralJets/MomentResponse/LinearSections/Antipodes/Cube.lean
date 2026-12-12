import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Words
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Antipodal paths with a missing digit

Turn each coordinate over in order. Away from the moving coordinate,
a record determines the starting word. If there are too few records,
some entire path avoids them. -/

open Finset Filter Topology MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates
variable {K : ℕ}
variable {S : Finset (Fin K)}

abbrev Digit := Option Bool
abbrev Code (S : Finset (Fin K)) := Kept S → Digit

def flipDigit (d : Digit) := d.map (!·)

theorem flip_twice (d : Digit) : flipDigit (flipDigit d) = d := by
  cases d <;> simp [flipDigit]

def stage (u : Code S) (r : ℕ) (j : Kept S) :=
  if j.val.val < r then flipDigit (u j) else u j

theorem stage_zero (u : Code S) (j : Kept S) : stage u 0 j = u j := by simp [stage]

theorem stage_last (u : Code S) (j : Kept S) : stage u K j = flipDigit (u j) :=
  if_pos j.val.isLt

theorem stage_same (u : Code S) (i : Fin K) (j : Kept S) (hne : j.val ≠ i) :
    stage u (i.val+1) j = stage u i.val j := by
  have h : j.val.val ≠ i.val := fun he => hne (Fin.ext he)
  simp only [stage,show j.val.val < i.val+1 ↔ j.val.val < i.val by omega]

private theorem decode {u v : Code S} (i : Fin K) (j : Kept S)
    (h : stage u i.val j = stage v i.val j) : u j = v j := by
  unfold stage at h
  split at h
  · simpa only [flip_twice] using congrArg flipDigit h
  exact h

/-- One record per edge would encode all starting words by appending
the index of the edge and one missing digit. -/
theorem avoid {P : Type} [Fintype P] (R : P → Kept S → Digit → Prop)
    (hu : ∀ p j d e, R p j d → R p j e → d=e)
    (hc : K*(3*Fintype.card P) < 3^Fintype.card (Kept S)) :
    ∃ u : Code S, ∀ i : Fin K, ∀ p, ¬∀ j : Kept S, j.val ≠ i → R p j (stage u i.val j) := by
  classical
  by_contra h
  have hex (u : Code S) : ∃ i : Fin K, ∃ p, ∀ j : Kept S, j.val ≠ i → R p j (stage u i.val j) := by
    by_contra hh
    exact h ⟨u,fun i p he => hh ⟨i,p,he⟩⟩
  choose i p hp using hex
  let extra (u : Code S) (k : Fin K) := if h : k ∉ S then u ⟨k,h⟩ else none
  let lab (u : Code S) := (i u,extra u (i u),p u)
  have hin : Function.Injective lab := by
    intro u v he
    obtain ⟨hi,h'⟩ := Prod.mk.inj he
    obtain ⟨hd,he'⟩ := Prod.mk.inj h'
    funext j
    by_cases hj : j.val = i u
    · rw [←hi,←hj] at hd
      simpa only [extra,dif_pos j.property,Subtype.coe_eta] using hd
    apply decode (i u) j
    apply hu (p u) j _ _ (hp u j hj)
    rw [hi,he']
    exact hp v j (hi ▸ hj)
  apply hc.not_ge
  simpa only [Code,Digit,Fintype.card_fun,Fintype.card_option,Fintype.card_bool,
    Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective lab hin

def angle : Digit → ℝ
  | none => 0
  | some true => Real.pi / 3
  | some false => -(Real.pi / 3)

theorem angle_flip (d : Digit) : angle (flipDigit d) = -angle d := by
  rcases d with _|(_|_) <;> simp [flipDigit,angle]

theorem angle_bound (d : Digit) : |angle d| ≤ 2 := by
  have h : |Real.pi / 3| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_lt_four]⟩
  rcases d with _|(_|_)
  · simp [angle]
  · exact (abs_neg _).le.trans h
  exact h

def blend (u : Code S) (i : Fin K) (a : ℝ) (j : Kept S) :=
  (1-a)*angle (stage u i.val j)+a*angle (stage u (i.val+1) j)

theorem fixed_blend (u : Code S) (i : Fin K) (a : ℝ) (j : Kept S) (hne : j.val ≠ i) :
    blend u i a j = angle (stage u i.val j) := by
  rw [blend,stage_same u i j hne]
  ring

theorem blend_bound (u : Code S) (i : Fin K) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (j : Kept S) :
    |blend u i a j| ≤ 2 := by
  have hp := sub_nonneg.mpr ha.2
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg ha.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (angle_bound _) hp)
    (mul_le_mul_of_nonneg_left (angle_bound _) ha.1)).trans_eq (by ring)

#print axioms avoid

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
