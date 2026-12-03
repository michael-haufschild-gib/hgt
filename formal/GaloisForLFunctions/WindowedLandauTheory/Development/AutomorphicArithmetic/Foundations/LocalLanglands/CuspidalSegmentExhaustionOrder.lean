import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CuspidalSegmentOrder

/-! A singleton linked to a segment extends it at one endpoint. The real
central exponent also selects a minimal cuspidal class in a finite word. -/

noncomputable section

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.GLp GlobalTheory.WeilDeligne GlobalTheory.Reciprocity

namespace GlobalTheory.LocLanglands

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

namespace Segment

private theorem term_exponent {α : Weil h →* Fvˣ}
    (hα : IsLocalArtin E Ω (h := h) α) (D : Segment Fv) (i : Fin D.len) :
    IrrGL.centralNormExponent (h := h) α (D.term i) =
      IrrGL.centralNormExponent (h := h) α D.first + (i.val : ℝ) :=
  IrrGL.centralNormExponent_unramifiedTwist (h := h) hα D.first D.isCusp_first.1 i.val

private theorem term_shift (D : Segment Fv) (i j : Fin D.len) (r : ℕ)
    (he : j.val = i.val + r) :
    D.term j = (D.term i).unramifiedTwist v r := by
  simp only [term, IrrGL.unramifiedTwist_add, ← Nat.cast_add, he]

theorem linked_single_endpoints {α : Weil h →* Fvˣ}
    (hα : IsLocalArtin E Ω (h := h) α) (ρ : IrrGL Fv) (hρ : ρ.IsCusp) (Δ : Segment Fv)
    (hl : (single ρ hρ).Linked Δ) :
    Δ.first = ρ.unramifiedTwist v 1 ∨ ρ = Δ.first.unramifiedTwist v Δ.len := by
  obtain ⟨D, hD⟩ := hl.1
  have hρD : ρ ∈ D.carrier := by
    rw [hD]
    exact Or.inl ⟨⟨0, Nat.one_pos⟩, term_single ρ hρ _⟩
  have hΔD : Δ.first ∈ D.carrier := by
    rw [hD]
    exact Or.inr ⟨⟨0, Δ.len_pos⟩, by simp [term, IrrGL.unramifiedTwist_zero]⟩
  obtain ⟨i, hi⟩ := hρD
  obtain ⟨j, hj⟩ := hΔD
  have hρ_not_mem : ρ ∉ Δ.carrier := by
    intro hρmem
    apply hl.2.1
    rintro _ ⟨k, rfl⟩
    simpa only [term_single] using hρmem
  -- The first index of `Δ` determines its interval in the union segment.
  have hindex (k : Fin D.len) (n : Fin Δ.len) (he : D.term k = Δ.term n) :
      k.val = j.val + n.val := by
    have hex := congrArg (IrrGL.centralNormExponent (h := h) α) he
    rw [term_exponent (h := h) hα D k, term_exponent (h := h) hα Δ n, ← hj, term_exponent (h := h) hα D j] at hex
    have hcast : (k.val : ℝ) = (j.val : ℝ) + (n.val : ℝ) := by linarith
    exact_mod_cast hcast
  have hout (k : Fin D.len) (hk : k.val < j.val ∨ j.val + Δ.len ≤ k.val) :
      k.val = i.val := by
    have hmem : D.term k ∈ D.carrier := ⟨k, rfl⟩
    rw [hD] at hmem
    rcases hmem with ⟨m, hm⟩ | ⟨n, hn⟩
    · have hex := congrArg (IrrGL.centralNormExponent (h := h) α) (hm.symm.trans ((term_single ρ hρ m).trans hi.symm))
      rw [term_exponent (h := h) hα D k, term_exponent (h := h) hα D i] at hex
      have hcast : (k.val : ℝ) = (i.val : ℝ) := add_left_cancel hex
      exact_mod_cast hcast
    · have he := hindex k n hn.symm
      have := n.isLt
      omega
  have hi_out : i.val < j.val ∨ j.val + Δ.len ≤ i.val := by
    by_contra! hmid
    let n : Fin Δ.len := ⟨i.val - j.val, by omega⟩
    have he : i.val = j.val + n.val := by dsimp [n]; omega
    apply hρ_not_mem
    refine ⟨n, ?_⟩
    rw [term, ← hj, ← term_shift D j i n.val he, hi]
  rcases hi_out with hleft | hright
  · let k : Fin D.len := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hk := hout k (Or.inl (by dsimp [k]; omega))
    have he : j.val = i.val + 1 := by dsimp [k] at hk; omega
    left
    calc
      Δ.first = D.term j := hj.symm
      _ = (D.term i).unramifiedTwist v (1 : ℕ) := term_shift D i j 1 he
      _ = ρ.unramifiedTwist v 1 := by rw [hi, Nat.cast_one]
  · let k : Fin D.len := ⟨j.val + Δ.len, hright.trans_lt i.isLt⟩
    have hk := hout k (Or.inr le_rfl)
    have he : i.val = j.val + Δ.len := hk.symm
    right
    calc
      ρ = D.term i := hi.symm
      _ = (D.term j).unramifiedTwist v Δ.len := term_shift D j i Δ.len he
      _ = Δ.first.unramifiedTwist v Δ.len := by rw [hj]

end Segment

theorem exists_minimal_cuspidal_twist {α : Weil h →* Fvˣ}
    (hα : IsLocalArtin E Ω (h := h) α) (l : List (IrrGL Fv)) (hl : l ≠ [])
    (hc : ∀ x ∈ l, x.IsCusp) :
    ∃ x ∈ l, ∀ y ∈ l, ∀ j : ℕ, 0 < j → x ≠ y.unramifiedTwist v j := by
  let e := IrrGL.centralNormExponent (h := h) α
  have hmin : ∀ xs : List (IrrGL Fv), xs ≠ [] →
      ∃ x ∈ xs, ∀ y ∈ xs, e x ≤ e y := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro _
      by_cases he : xs = []
      · subst xs
        exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, hm, hmmin⟩ := ih he
        by_cases ham : e a ≤ e m
        · refine ⟨a, by simp, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · exact ham.trans (hmmin y hy)
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_of_not_ge ham
          · exact hmmin y hy
  obtain ⟨x, hx, hxle⟩ := hmin l hl
  refine ⟨x, hx, fun y hy j hj he => ?_⟩
  have hle := hxle y hy
  change IrrGL.centralNormExponent (h := h) α x ≤ IrrGL.centralNormExponent (h := h) α y at hle
  rw [he, IrrGL.centralNormExponent_unramifiedTwist (h := h) hα y (hc y hy).1] at hle
  have hj' : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  linarith

end GlobalTheory.LocLanglands

#print axioms GlobalTheory.LocLanglands.Segment.linked_single_endpoints
#print axioms GlobalTheory.LocLanglands.exists_minimal_cuspidal_twist
