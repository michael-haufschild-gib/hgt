import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Stability of a two-outcome probability measured against a fixed half-survival step -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration

open Set

abbrev interior := Ioo (0:ℝ) 1

/-- Appending a half-survival step tests this error at each initial survival share. -/
def referenceError (Q : ℝ → ℝ) (x : ℝ) := |Q (x/2)-Q x/2|

/-- Complementary outcomes turn the lower-half estimate into a bound on the whole interval.
Taking the supremum yields the sharp factor two without any regularity of the readings. -/
theorem stability {Q : ℝ → ℝ} (prob : ∀ x ∈ interior, Q x ∈ Icc (0:ℝ) 1)
    (swap : ∀ x ∈ interior, Q (1-x)=1-Q x) {ε : ℝ} (nonneg : 0≤ε)
    (test : ∀ x ∈ interior, referenceError Q x ≤ ε) (x : ℝ) (hx : x∈interior) :
    |Q x-x| ≤ 2*ε := by
  let D (y : ℝ) := |Q y-y|
  let values := D '' interior
  have every {y : ℝ} (hy : y∈interior) : D y ∈ values := ⟨y,hy,rfl⟩
  have bounded : BddAbove values := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change |Q y-y|≤1
    have h := prob y hy
    exact abs_le.mpr ⟨by linarith only [h.1,hy.2],by linarith only [h.2,hy.1]⟩
  let M := sSup values
  have bound {y : ℝ} (hy : y∈interior) : D y≤M := le_csSup bounded (every hy)
  have half : (1/2:ℝ)∈interior := ⟨by norm_num,by norm_num⟩
  have Mpos : 0≤M := (abs_nonneg _).trans (bound half)
  have lower {y : ℝ} (hy : 0<y) (small : y<1/2) : D y≤ε+M/2 := by
    have inside : 2*y∈interior := ⟨by linarith only [hy],by linarith only [small]⟩
    have step := test (2*y) inside
    have b := bound inside
    change |Q (2*y)-2*y|≤M at b
    change |Q (2*y/2)-Q (2*y)/2|≤ε at step
    rw [show 2*y/2=y by ring] at step
    change |Q y-y|≤_
    obtain ⟨bl,bu⟩ := abs_le.mp b
    obtain ⟨el,eu⟩ := abs_le.mp step
    exact abs_le.mpr ⟨by linarith only [bl,el],by linarith only [bu,eu]⟩
  have upper : M≤ε+M/2 := by
    apply csSup_le ⟨D x,every hx⟩
    rintro _ ⟨y,hy,rfl⟩
    rcases lt_trichotomy y (1/2) with lt|eqn|gt
    · exact lower hy.1 lt
    · subst y
      have fix := swap (1/2) half
      rw [show (1:ℝ)-1/2=1/2 by norm_num] at fix
      change |Q (1/2)-1/2|≤_
      rw [show Q (1/2)=1/2 by linarith only [fix],sub_self,abs_zero]
      linarith only [nonneg,Mpos]
    · have other := lower (sub_pos.mpr hy.2) (show 1-y<1/2 by linarith only [gt])
      change |Q (1-y)-(1-y)|≤_ at other
      rwa [swap y hy,show 1-Q y-(1-y) = -(Q y-y) by ring,abs_neg] at other
  change D x≤2*ε
  linarith only [bound hx,upper]

/-- Constant unit amplitudes give probability one half at every share.
Their error is one quarter and their worst deviation approaches one half. -/
theorem optimal_factor (C : ℝ) :
    (∀ x ∈ interior, |(1/2:ℝ)-x|≤C*referenceError (fun _ => 1/2) x) ↔ 2≤C := by
  have quarter (x : ℝ) : referenceError (fun _ => 1/2) x=1/4 := by norm_num [referenceError]
  simp only [quarter]
  constructor
  · intro h
    by_contra! small
    let x := min (1/4) ((2-C)/8)
    have hx : x∈interior := ⟨lt_min (by norm_num) (by linarith only [small]),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    have b := (le_abs_self (1/2-x)).trans (h x hx)
    have u : x≤(2-C)/8 := min_le_right _ _
    linarith only [b,u,small]
  · intro large x hx
    exact abs_le.mpr ⟨by linarith only [hx.2,large],by linarith only [hx.1,large]⟩

#print axioms stability
#print axioms optimal_factor

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration
