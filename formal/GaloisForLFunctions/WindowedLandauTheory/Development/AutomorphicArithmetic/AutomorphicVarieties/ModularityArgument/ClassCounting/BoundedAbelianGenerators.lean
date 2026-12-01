import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A bounded number of abelian generators yields a relation with a prime-to-coefficient entry. -/

noncomputable section

namespace LateralTheory.Q.SRelT

def Gen (M : Type) [AddCommGroup M] (r : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F), Module.Free ℤ F ∧ Module.Finite ℤ F ∧ Module.finrank ℤ F ≤ r ∧
    ∃ f : F →+ M, Function.Surjective f

theorem Gen.surj {M N : Type} [AddCommGroup M] [AddCommGroup N] {r : ℕ} (h : Gen M r) (g : M →+ N)
    (hg : Function.Surjective g) : Gen N r := by
  obtain ⟨F, _, h1, h2, h3, f, hf⟩ := h
  exact ⟨F, inferInstance, h1, h2, h3, g.comp f, hg.comp hf⟩

theorem Gen.mono {M : Type} [AddCommGroup M] {r s : ℕ} (h : Gen M r) (hs : r ≤ s) : Gen M s := by
  obtain ⟨F, _, h1, h2, h3, f, hf⟩ := h
  exact ⟨F, inferInstance, h1, h2, h3.trans hs, f, hf⟩

theorem gen_zero {M : Type} [AddCommGroup M] [Subsingleton M] : Gen M 0 :=
  ⟨PUnit, inferInstance, inferInstance, inferInstance, (Module.finrank_zero_of_subsingleton).le, 0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem gen_zmod (q : ℕ) : Gen (ZMod q) 1 :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, by simp, Int.castAddHom _, ZMod.intCast_surjective⟩

theorem Gen.ext {M1 M2 M3 : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M3] {a b : ℕ}
    (f : M1 →+ M2) (g : M2 →+ M3) (hfg : ∀ x, g x = 0 → ∃ y, f y = x) (h1 : Gen M1 a) (h3 : Gen M3 b) :
    Gen M2 (a + b) := by
  obtain ⟨F, _, a1, a2, a3, φ, hφ⟩ := h1
  obtain ⟨E, _, b1, b2, b3, ψ, hψ⟩ := h3
  let g' := g.toIntLinearMap
  let E' : Submodule ℤ E := (LinearMap.range g').comap ψ.toIntLinearMap
  let u : E' →ₗ[ℤ] LinearMap.range g' :=
    LinearMap.codRestrict _ (ψ.toIntLinearMap ∘ₗ E'.subtype) fun x => x.2
  obtain ⟨w, hw⟩ := Module.projective_lifting_property g'.rangeRestrict u g'.surjective_rangeRestrict
  refine ⟨F × E', inferInstance, inferInstance, inferInstance, ?_, (f.comp φ).coprod w.toAddMonoidHom, ?_⟩
  · rw [Module.finrank_prod]
    have := Submodule.finrank_le E'
    omega
  · intro m
    obtain ⟨x, hx⟩ := hψ (g m)
    have hx' : x ∈ E' := ⟨m, hx.symm⟩
    have e : g (w ⟨x, hx'⟩) = ψ x := congrArg Subtype.val (LinearMap.congr_fun hw ⟨x, hx'⟩)
    obtain ⟨y, hy⟩ := hfg (m - w ⟨x, hx'⟩) (by rw [map_sub, e, hx, sub_self])
    obtain ⟨z, rfl⟩ := hφ y
    exact ⟨(z, ⟨x, hx'⟩), by simp [hy]⟩

theorem Gen.rel {M : Type} [AddCommGroup M] {r : ℕ} (h : Gen M r) (l : ℕ) (hl : 2 ≤ l) (x : Fin (r + 1) → M) :
    ∃ (n : Fin (r + 1) → ℤ) (t : Fin (r + 1)), ¬ (l : ℤ) ∣ n t ∧ ∑ i, n i • x i = 0 := by
  obtain ⟨F, _, h1, h2, h3, f, hf⟩ := h
  choose y hy using fun i => hf (x i)
  have hn : ¬ LinearIndependent ℤ y := fun hi => by
    have := hi.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨n, hn, t, ht⟩ := hn
  have key : ∀ (s : ℕ) (n : Fin (r + 1) → ℤ), (n t).natAbs = s → n t ≠ 0 → ∑ i, n i • y i = 0 →
      ∃ (n : Fin (r + 1) → ℤ) (t : Fin (r + 1)), ¬ (l : ℤ) ∣ n t ∧ ∑ i, n i • y i = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro n hs h0 hn
      by_cases hd : ∀ i, (l : ℤ) ∣ n i
      · choose m hm using hd
        have hm0 : m t ≠ 0 := fun h => h0 (by rw [hm, h, mul_zero])
        refine ih (m t).natAbs ?_ m rfl hm0 ?_
        · rw [← hs, hm, Int.natAbs_mul, Int.natAbs_natCast]
          have := Int.natAbs_pos.2 hm0
          nlinarith
        · have : (l : ℤ) • ∑ i, m i • y i = 0 := by
            rw [Finset.smul_sum, ← hn]
            exact Finset.sum_congr rfl fun i _ => by rw [hm, mul_smul]
          exact (smul_eq_zero.1 this).resolve_left (by omega)
      · push Not at hd
        obtain ⟨i, hi⟩ := hd
        exact ⟨n, i, hi, hn⟩
  obtain ⟨m, t, h1, h2⟩ := key _ n rfl ht hn
  refine ⟨m, t, h1, ?_⟩
  have := congrArg f h2
  simpa [map_sum, hy] using this

end LateralTheory.Q.SRelT

#print axioms LateralTheory.Q.SRelT.Gen.rel
