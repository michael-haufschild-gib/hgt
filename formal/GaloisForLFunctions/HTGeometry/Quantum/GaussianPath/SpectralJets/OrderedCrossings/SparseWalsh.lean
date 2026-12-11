import GaloisForLFunctions.HTGeometry.PauliZSetLabels

/-! # Support cost of cancelling all low-order Walsh moments -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings.SparseWalsh
noncomputable section
open Finset
open scoped Classical
variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [CharZero R]

/-- Integer sign of a diagonal Pauli string on a spin configuration. -/
def character (S : Finset I) (x : I → Bool) : ℤ :=
  ∏ i ∈ S, if x i then -1 else 1

theorem character_real {K : ℕ} (S : Finset (Fin K)) (x : Fin K → Bool) :
    (character S x : ℝ) = zSetSign S x := by
  simp only [character,zSetSign,Int.cast_prod]
  apply prod_congr rfl
  intro i _
  cases x i <;> simp

def moment (c : (I → Bool) → R) (S : Finset I) := ∑ x, c x * (character S x:R)

def support (c : (I → Bool) → R) := univ.filter fun x => c x ≠ 0

private def slice (c : (I → Bool) → R) (i : I) (b : Bool) (x : I → Bool) :=
  if x i=b then c x else 0

private def toggle (i : I) (S : Finset I) := if i∈S then S.erase i else insert i S

omit [Fintype I] in
private theorem toggle_card (i : I) (S : Finset I) : (toggle i S).card ≤ S.card+1 := by
  by_cases hi : i∈S
  · rw [toggle,if_pos hi]
    exact (card_le_card (erase_subset i S)).trans (Nat.le_succ _)
  · simp [toggle,hi]

omit [Fintype I] in
private theorem character_toggle (i : I) (S : Finset I) (x : I → Bool) :
    character (toggle i S) x=(if x i then (-1:ℤ) else 1)*character S x := by
  by_cases hi : i∈S
  · rw [toggle,if_pos hi]
    have h : (if x i then (-1:ℤ) else 1)*character (S.erase i) x=character S x :=
      mul_prod_erase S (fun j => if x j then (-1:ℤ) else 1) hi
    rw [←h]
    cases x i <;> simp
  · simp [toggle,hi,character,prod_insert]

omit [IsDomain R] [CharZero R] in
/-- Fixing one spin uses the original moment and the moment with that spin toggled. -/
private theorem twice_slice (c : (I → Bool) → R) (i : I) (b : Bool) (S : Finset I) :
    2*moment (slice c i b) S = moment c S+(if b then (-1:R) else 1)*moment c (toggle i S) := by
  simp only [moment,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [character_toggle,Int.cast_mul]
  cases b <;> cases h : x i <;> simp [slice,h] <;> ring

omit [IsDomain R] [CharZero R] in
private theorem two_points (c : (I → Bool) → R) (hc : c ≠ 0) (hbal : ∑ x, c x=0) :
    ∃ x y, c x≠0 ∧ c y≠0 ∧ x≠y := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hc
  change c x≠0 at hx
  by_contra! hn
  have hsingle : ∑ y, c y=c x := sum_eq_single x
    (fun y _ hy => by
      by_contra hy'
      exact hy (hn x y hx hy').symm) (by simp)
  exact hx (hsingle.symm.trans hbal)

/-- Each additionally cancelled order doubles the minimum possible support.
Both sections at a separating spin are nonzero and lose just one vanishing order. -/
theorem support_lower (r : ℕ) (c : (I → Bool) → R) (hc : c≠0)
    (h : ∀ S : Finset I, S.card ≤ r → moment c S=0) :
    2^(r+1) ≤ (support c).card := by
  induction r generalizing c with
  | zero =>
    obtain ⟨x,y,hx,hy,hne⟩ := two_points c hc (by simpa [moment,character] using h ∅ (by simp))
    exact (one_lt_card.mpr ⟨x,by simpa [support] using hx,y,by simpa [support] using hy,hne⟩ :
      1 < (support c).card)
  | succ r ih =>
    obtain ⟨x,y,hx,hy,hne⟩ := two_points c hc (by simpa [moment,character] using h ∅ (by simp))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hpart (z : I → Bool) (hz : c z≠0) : 2^(r+1) ≤ (support (slice c i (z i))).card := by
      apply ih (slice c i (z i))
      · intro he
        exact hz (by simpa [slice] using congrFun he z)
      · intro S hS
        have hh := twice_slice c i (z i) S
        rw [h S (Nat.le_succ_of_le hS),h _ ((toggle_card i S).trans (Nat.succ_le_succ hS)),
          mul_zero,add_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
    have hsub (b : Bool) : support (slice c i b) ⊆ support c := by
      intro z hz
      have hv : slice c i b z≠0 := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,fun hh => hv (by simp [slice,hh])⟩
    have hdis : Disjoint (support (slice c i (x i))) (support (slice c i (y i))) := by
      apply disjoint_left.mpr
      intro z hz hz'
      have h₁ : z i=x i := by
        by_contra he
        simp [support,slice,he] at hz
      have h₂ : z i=y i := by
        by_contra he
        simp [support,slice,he] at hz'
      exact hi (h₁.symm.trans h₂)
    have hun := card_le_card (union_subset (hsub (x i)) (hsub (y i)))
    rw [card_union_of_disjoint hdis] at hun
    rw [pow_succ]
    have h₁ := hpart x hx
    have h₂ := hpart y hy
    omega

omit [Fintype I] in
private theorem character_cases (S : Finset I) (x : I → Bool) :
    character S x=1 ∨ character S x= -1 := by
  induction S using Finset.induction_on with
  | empty => simp [character]
  | @insert i S hi ih =>
    simp only [character,prod_insert hi] at *
    rcases ih with h|h <;> cases x i <;> simp [h]

/-- A balanced integer charge has an even reading on every sign character. -/
theorem balanced_even (c : (I → Bool) → ℤ) (hbal : ∑ x,c x=0) (S : Finset I) : Even (moment c S) := by
  let f (x : I → Bool) := if character S x= -1 then c x else 0
  have he (x) : c x*character S x=c x-2*f x := by
    rcases character_cases S x with h|h
    · simp [f,h]
    · simp [f,h]
      ring
  have h := sum_congr (s₁:=univ) rfl (fun x _ => he x)
  simp only [sum_sub_distrib,←mul_sum,hbal,zero_sub] at h
  refine ⟨-(∑ x,f x),?_⟩
  change (∑ x,c x*character S x)=_
  rw [h]
  ring

/-- Among at most seven charged configurations, one singleton or pair has an
even integer response of magnitude at least two. -/
theorem balanced_seven (c : (I → Bool) → ℤ) (hc : c≠0) (hbal : ∑ x,c x=0)
    (hs : (support c).card ≤ 7) :
    ∃ S : Finset I, S.Nonempty ∧ S.card ≤ 2 ∧ Even (moment c S) ∧ 2 ≤ |moment c S| := by
  have h : ¬ ∀ S : Finset I, S.card ≤ 2 → moment c S=0 := by
    intro hz
    have hh := support_lower 2 c hc hz
    omega
  push Not at h
  obtain ⟨S,hS,hn⟩ := h
  have hne : S≠∅ := fun he => hn (by simpa [he,moment,character] using hbal)
  have hev := balanced_even c hbal S
  refine ⟨S,nonempty_iff_ne_empty.mpr hne,hS,hev,?_⟩
  obtain ⟨j,hj⟩ := hev
  by_contra! hl
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  omega

#print axioms support_lower
#print axioms balanced_seven
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings.SparseWalsh
