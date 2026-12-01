import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Within a block the Cartan exponents either have a large gap
or have bounded spread. This controls the diagonal translates
which can survive cuspidal averaging. -/

namespace GlobalTheory.GLp

variable {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem gap_or_bounded (μ : Fin n → ℤ) {C : ℤ} (hC : 0 < C) :
    (∃ θ : ℤ, ∃ b : α, (∃ j, β j = b ∧ θ ≤ μ j) ∧ (∃ k, β k = b ∧ μ k < θ) ∧
      ∀ k, β k = b → μ k < θ → μ k + C ≤ θ) ∨
    (∀ i j, β i = β j → μ i < μ j + n * C) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  push Not at hB
  obtain ⟨i, j, hij, hbig⟩ := hB
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => β k = β j) μ
    ⟨j, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hmin
  have hj₀j : μ j₀ ≤ μ j := hmin j rfl
  have hk : ∀ t : Fin n, ∃ k, β k = β j ∧ μ k < μ j₀ + ((t : ℕ) + 1 : ℤ) * C ∧
      μ j₀ + ((t : ℕ) + 1 : ℤ) * C < μ k + C := by
    intro t
    by_contra hne
    push Not at hne
    apply hA
    refine ⟨μ j₀ + ((t : ℕ) + 1 : ℤ) * C, β j, ⟨i, hij, ?_⟩, ⟨j₀, hj₀, ?_⟩, fun k hk hlt => hne k hk hlt⟩
    · have ht : ((t : ℕ) + 1 : ℤ) ≤ n := by have := t.2; omega
      nlinarith
    · nlinarith
  choose k hkb hk1 hk2 using hk
  have hinj : Function.Injective k := by
    intro s t hst
    have h1 := hk1 s
    have h2 := hk2 s
    have h3 := hk1 t
    have h4 := hk2 t
    rw [hst] at h1 h2
    have hs : ((s : ℕ) : ℤ) < (t : ℕ) + 1 := by
      by_contra h
      push Not at h
      nlinarith
    have ht : ((t : ℕ) : ℤ) < (s : ℕ) + 1 := by
      by_contra h
      push Not at h
      nlinarith
    exact Fin.ext (by omega)
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.1 hinj) j₀
  have h1 := hk2 t
  rw [ht] at h1
  have : (0 : ℤ) ≤ ((t : ℕ) : ℤ) * C := by positivity
  nlinarith

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.gap_or_bounded
