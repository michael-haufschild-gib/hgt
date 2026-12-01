import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Log

/-! A p-adic centre lies within distance smaller than
ℓ^(-log_ℓ Z) of at most one integer between zero and Z. -/

noncomputable section

namespace UpperTheory.V.PropA

theorem nat_eq_of_padicInt_sub_norm_lt {l : ℕ} [Fact l.Prime] {Z a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Z)
    (h : ‖(b : ℤ_[l]) - (a : ℤ_[l])‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ))) : a = b := by
  let B := Nat.log l Z
  let d := b - a
  have he : (b : ℤ_[l]) - (a : ℤ_[l]) = (d : ℤ_[l]) := (Nat.cast_sub hab).symm
  rw [he] at h
  have hle := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (d : ℤ_[l]) (-(B : ℤ))).mp h
  have hcast : -(B : ℤ) - 1 = -((B + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hle
  have hdiv : l ^ (B + 1) ∣ d := by
    have hZ := (PadicInt.norm_int_le_pow_iff_dvd (p := l) (k := (d : ℤ)) (n := B + 1)).mp
      (by simpa only [Int.cast_natCast] using hle)
    exact_mod_cast hZ
  by_contra hne
  have hd : 0 < d := Nat.sub_pos_of_lt (lt_of_le_of_ne hab hne)
  have hz := Nat.lt_pow_succ_log_self (Fact.out : l.Prime).one_lt Z
  exact (not_lt_of_ge ((Nat.le_of_dvd hd hdiv).trans ((Nat.sub_le _ _).trans hb))) hz

private theorem eq_of_close_to_same_centre_of_le {l : ℕ} [Fact l.Prime] (s : ℤ_[l])
    {Z a b : ℕ} (hab : a ≤ b) (hb : b ≤ Z)
    (ha : ‖s - (a : ℤ_[l])‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ)))
    (hb' : ‖s - (b : ℤ_[l])‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ))) : a = b := by
  let B := Nat.log l Z
  have h : ‖(b : ℤ_[l]) - (a : ℤ_[l])‖ < (l : ℝ) ^ (-(B : ℤ)) := by
    have hdiff : (b : ℤ_[l]) - (a : ℤ_[l]) = (s - (a : ℤ_[l])) + -(s - (b : ℤ_[l])) := by
      abel
    rw [hdiff]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    rw [norm_neg, max_lt_iff]
    exact ⟨ha, hb'⟩
  exact nat_eq_of_padicInt_sub_norm_lt hab hb h

theorem padicCentres_finite_exception {l R : ℕ} [Fact l.Prime]
    (s : Fin R → ℤ_[l]) (Z : ℕ) :
    ∃ Exc : Finset ℕ, Exc.card ≤ R ∧
      ∀ e ≤ Z, e ∉ Exc → ∀ i,
        (l : ℝ) ^ (-(Nat.log l Z : ℤ)) ≤ ‖s i - (e : ℤ_[l])‖ := by
  classical
  let Bad (i : Fin R) (e : ℕ) := e ≤ Z ∧
    ‖s i - (e : ℤ_[l])‖ < (l : ℝ) ^ (-(Nat.log l Z : ℤ))
  let b (i : Fin R) := if h : ∃ e, Bad i e then h.choose else 0
  let E := Finset.univ.image b
  refine ⟨E, Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]), ?_⟩
  intro e he hE i
  apply le_of_not_gt
  intro h
  have hb : ∃ n, Bad i n := ⟨e, he, h⟩
  have hi : Bad i (b i) := by
    simpa only [b, dif_pos hb] using hb.choose_spec
  have heq : e = b i := by
    rcases le_total e (b i) with hle | hle
    · exact eq_of_close_to_same_centre_of_le (s i) hle hi.1 h hi.2
    · exact (eq_of_close_to_same_centre_of_le (s i) hle he hi.2 h).symm
  exact hE (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.padicCentres_finite_exception
