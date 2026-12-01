import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanContraction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjection

/-! Cuspidality expresses each vector as a finite sum of unipotent
differences. After a sufficiently large Cartan gap those differences
are killed by congruence averaging. -/

noncomputable section

open Matrix Representation ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) K) V}

private def splitLabel (S : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ S then 0 else 1

private theorem cuspidal_finite_span (hρ : IsSmoothCuspidal ρ) (S : Finset (Fin n))
    (hS : ∃ i j, i ∈ S ∧ j ∉ S) (v : V) :
    ∃ U : Finset (GL (Fin n) K), (∀ u ∈ U, u ∈ blockUnipotentRadical K (splitLabel S)) ∧
      v ∈ Submodule.span ℂ {x | ∃ u ∈ U, ∃ w, x = ρ u w - w} := by
  classical
  let N := blockUnipotentRadical K (splitLabel S)
  obtain ⟨i, j, hi, hj⟩ := hS
  have htop := hρ.2 (splitLabel S) ⟨i, j, by simp [splitLabel, hi, hj]⟩
  have hv : v ∈ Coinvariants.ker (ρ.comp N.subtype) := htop.symm ▸ Submodule.mem_top
  obtain ⟨T, hT, hvT⟩ := Submodule.mem_span_finite_of_mem_span hv
  have hpre (x : V) (hx : x ∈ T) : ∃ t : N × V, ρ t.1.val t.2 - t.2 = x := hT hx
  choose! t ht using hpre
  refine ⟨T.image fun x => (t x).1.val, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    exact (t x).1.2
  · refine Submodule.span_mono ?_ hvT
    intro x hx
    exact ⟨(t x).1.val, Finset.mem_image_of_mem _ hx, (t x).2, (ht x hx).symm⟩

private theorem localDiagPow_gap_of_radical {a : Fin n → ℤ} {θ C : ℤ}
    (hgap : ∀ j, a j < θ → a j + C ≤ θ) {u : GL (Fin n) K}
    (hu : u ∈ blockUnipotentRadical K (splitLabel (Finset.univ.filter fun i => θ ≤ a i)))
    (i j : Fin n) (hij : (u.val - 1) i j ≠ 0) : C ≤ a i - a j := by
  have he := lt_of_not_ge (fun h => hij (mem_blockUnipotentRadical.mp hu i j h))
  simp only [splitLabel, Finset.mem_filter, Finset.mem_univ, true_and] at he
  by_cases hi : θ ≤ a i <;> by_cases hj : θ ≤ a j <;> simp [hi, hj] at he
  have h := hgap j (lt_of_not_ge hj)
  omega

theorem exists_gap_vanishes_compactFixedProjection (hρ : IsSmoothCuspidal ρ)
    {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) (Vs : Finset V) :
    ∃ C : ℤ, 0 < C ∧ ∀ (a : Fin n → ℤ) (θ : ℤ),
      (∃ i, θ ≤ a i) → (∃ j, a j < θ) → (∀ j, a j < θ → a j + C ≤ θ) →
      ∀ v ∈ Vs, compactFixedProjection ρ hρ.1 (localCongruence K hr)
        (isCompact_localCongruence K hr hr₀) (ρ (localDiagPow K a) v) = 0 := by
  classical
  let Q := localCongruence (n := Fin n) K hr
  let P := compactFixedProjection ρ hρ.1 Q (isCompact_localCongruence K hr hr₀)
  have aux (S : Finset (Fin n)) (v : V) :
      ∃ U : Finset (GL (Fin n) K), (∃ i j, i ∈ S ∧ j ∉ S) →
        (∀ u ∈ U, u ∈ blockUnipotentRadical K (splitLabel S)) ∧
          v ∈ Submodule.span ℂ {x | ∃ u ∈ U, ∃ w, x = ρ u w - w} := by
    by_cases hS : ∃ i j, i ∈ S ∧ j ∉ S
    · obtain ⟨U, hU⟩ := cuspidal_finite_span hρ S hS v
      exact ⟨U, fun _ => hU⟩
    · exact ⟨∅, fun hx => (hS hx).elim⟩
  choose U hU using aux
  let A := Finset.univ.biUnion (fun S : Finset (Fin n) => Vs.biUnion (U S))
  let B := A ∪ A.image Inv.inv
  obtain ⟨s, hs⟩ := exists_uniformizer_pow_mul_integral K
    (fun x : B × Fin n × Fin n => ((x.1.val : GL (Fin n) K).val - 1) x.2.1 x.2.2)
  obtain ⟨t, ht⟩ := exists_uniformizer_pow_val_le K hr₀
  refine ⟨((s + t : ℕ) : ℤ) + 1, by positivity, fun a θ hhigh hlow hgap v hv => ?_⟩
  let S := Finset.univ.filter fun i => θ ≤ a i
  obtain ⟨i, hi⟩ := hhigh
  obtain ⟨j, hj⟩ := hlow
  have hS : ∃ i j, i ∈ S ∧ j ∉ S := ⟨i, j, by simp [S, hi], by simp [S, not_le.mpr hj]⟩
  obtain ⟨hN, hspan⟩ := hU S v hS
  let d := localDiagPow K a
  let QP := P.comp (ρ d)
  have hker : Submodule.span ℂ {x | ∃ u ∈ U S v, ∃ w, x = ρ u w - w} ≤ LinearMap.ker QP := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, w, rfl⟩
    have huA : u ∈ A := Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v, hv, hu⟩⟩
    have hb : u ∈ B := Finset.mem_union_left _ huA
    have hb' : u⁻¹ ∈ B := Finset.mem_union_right _
      (Finset.mem_image_of_mem Inv.inv huA)
    have hN' := hN u hu
    have hstep : ((s + t : ℕ) : ℤ) ≤ ((s + t : ℕ) : ℤ) + 1 := by omega
    have hconj : d * u * d⁻¹ ∈ Q :=
      localDiagPow_conj_mem_congruence K hr a u s t ht
        (fun i j => hs (⟨u, hb⟩, i, j)) (fun i j => hs (⟨u⁻¹, hb'⟩, i, j))
        (fun i j hx => hstep.trans (localDiagPow_gap_of_radical hgap hN' i j hx))
        (fun i j hx => hstep.trans (localDiagPow_gap_of_radical hgap
          ((blockUnipotentRadical K (splitLabel S)).inv_mem hN') i j hx))
    change P (ρ d (ρ u w - w)) = 0
    have he : ρ d (ρ u w) = ρ (d * u * d⁻¹) (ρ d w) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    rw [map_sub, map_sub, he, sub_eq_zero]
    exact compactFixedProjection_act ρ hρ.1 Q (isCompact_localCongruence K hr hr₀)
      ⟨_, hconj⟩ (ρ d w)
  exact hker hspan

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_gap_vanishes_compactFixedProjection
