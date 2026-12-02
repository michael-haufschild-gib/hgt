import Mathlib

/-! Rational circle coordinates express the carry of a character as a coboundary of its rational lifts. -/

namespace GroundTheory.ProfCoh



section Formula

variable {G : Type} [Group G]

noncomputable def reprIco (u : AddCircle (1 : ℚ)) : ℚ :=
  (AddCircle.equivIco 1 0 u : ℚ)

theorem reprIco_mem (u : AddCircle (1 : ℚ)) : reprIco u ∈ Set.Ico (0 : ℚ) 1 := by
  unfold reprIco
  simpa using (AddCircle.equivIco (1 : ℚ) 0 u).2

theorem coe_reprIco (u : AddCircle (1 : ℚ)) : ((reprIco u : ℚ) : AddCircle (1 : ℚ)) = u :=
  (AddCircle.equivIco (1 : ℚ) 0).symm_apply_apply u

theorem reprIco_coe {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    reprIco (q : AddCircle (1 : ℚ)) = q := by
  unfold reprIco
  rw [AddCircle.equivIco_coe_eq (by simpa using hq)]

noncomputable def charCocycle (χ : Additive G →+ AddCircle (1 : ℚ)) (p : G × G) : ℤ :=
  ⌊reprIco (χ (Additive.ofMul p.1)) + reprIco (χ (Additive.ofMul p.2))⌋

theorem charCocycle_cast (χ : Additive G →+ AddCircle (1 : ℚ)) (x x' : G) :
    (charCocycle χ (x, x') : ℚ) = reprIco (χ (Additive.ofMul x)) + reprIco (χ (Additive.ofMul x'))
      - reprIco (χ (Additive.ofMul (x * x'))) := by
  have h1 := reprIco_mem (χ (Additive.ofMul x))
  have h2 := reprIco_mem (χ (Additive.ofMul x'))
  have h3 := reprIco_mem (χ (Additive.ofMul (x * x')))
  have hc : ((reprIco (χ (Additive.ofMul x)) + reprIco (χ (Additive.ofMul x'))
      - reprIco (χ (Additive.ofMul (x * x'))) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, coe_reprIco, coe_reprIco, coe_reprIco, ofMul_mul,
      map_add, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 hc
  rw [zsmul_one] at hn
  have hfl : charCocycle χ (x, x') = n := by
    unfold charCocycle
    rw [Int.floor_eq_iff]
    simp only [Set.mem_Ico] at h1 h2 h3
    constructor <;> linarith
  rw [hfl, hn]

end Formula

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.charCocycle_cast
