import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviDiagonals
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLabelRefinement
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ClosedSubgroupCongruence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjection

/-! A cuspidal Levi representation has zero congruence average on
Cartan translates with a large gap inside any single block. -/

noncomputable section

open Matrix Representation ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

local notation "β" => parabolicLabel d e
local notation "L" => BlockLeviGroup (K := K) e

def blockLeviRadical (c : Fin n → ℕ) : Subgroup L :=
  (blockUnipotentRadical K (refineBlockLabels β c)).subgroupOf L

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (BlockLeviGroup (K := K) e) V}

def IsSmoothLeviCuspidal (ρ : Representation ℂ (BlockLeviGroup (K := K) e) V) : Prop :=
  (∀ v : V, IsOpen {g : L | ρ g v = v}) ∧
    ∀ c : Fin n → ℕ, (∃ i j, β i = β j ∧ c i ≠ c j) →
      Coinvariants.ker (ρ.comp (blockLeviRadical e c).subtype) = ⊤

private def blockSplitLabel (b : Fin m) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  if β i = b.val ∧ i ∉ S then 1 else 0

private theorem finite_radical_differences (hρ : IsSmoothLeviCuspidal (K := K) e ρ)
    (b : Fin m) (S : Finset (Fin n)) (v : V)
    (hS : ∃ i j, β i = b.val ∧ β j = b.val ∧ i ∈ S ∧ j ∉ S) :
    ∃ U : Finset L, (∀ u ∈ U, u ∈ blockLeviRadical e (blockSplitLabel e b S)) ∧
      v ∈ Submodule.span ℂ {x | ∃ u ∈ U, ∃ w, x = ρ u w - w} := by
  classical
  let c := blockSplitLabel e b S
  let N := blockLeviRadical (K := K) e c
  obtain ⟨i, j, hi, hj, hiS, hjS⟩ := hS
  have htop := hρ.2 c ⟨i, j, hi.trans hj.symm, by simp [c, blockSplitLabel, hi, hj, hiS, hjS]⟩
  have hv : v ∈ Coinvariants.ker (ρ.comp N.subtype) := htop.symm ▸ Submodule.mem_top
  obtain ⟨T, hT, hvT⟩ := Submodule.mem_span_finite_of_mem_span hv
  have hpre (x : V) (hx : x ∈ T) : ∃ t : N × V, ρ t.1.val t.2 - t.2 = x := hT hx
  choose! t ht using hpre
  refine ⟨T.image fun x => (t x).1.val, ?_, Submodule.span_mono ?_ hvT⟩
  · intro u hu
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    exact (t x).1.2
  · intro x hx
    exact ⟨(t x).1.val, Finset.mem_image_of_mem _ hx, (t x).2, (ht x hx).symm⟩

private theorem gap_of_block_radical {a : Fin n → ℤ} {θ C : ℤ} (b : Fin m)
    (hgap : ∀ j, β j = b.val → a j < θ → a j + C ≤ θ) {u : L}
    (hu : u ∈ blockLeviRadical e (blockSplitLabel e b (Finset.univ.filter fun i => θ ≤ a i)))
    (i j : Fin n) (hij : (u.val.val - 1) i j ≠ 0) : C ≤ a i - a j := by
  let S := Finset.univ.filter fun i => θ ≤ a i
  let c := blockSplitLabel e b S
  have hβ : β i = β j := by
    by_contra h
    have h₀ := (mem_blockDiagonalGL_range_iff e u.val).mp u.2 i j h
    have hne : i ≠ j := fun e => h (congrArg β e)
    exact hij (by rw [Matrix.sub_apply, h₀, Matrix.one_apply_ne hne, sub_zero])
  have hlt : refineBlockLabels β c i < refineBlockLabels β c j := lt_of_not_ge
    (fun h => hij (mem_blockUnipotentRadical.mp (show u.val ∈ _ from hu) i j h))
  have hc : c i < c j := (refineBlockLabels_lt_iff_of_eq hβ).mp hlt
  have hj : β j = b.val ∧ a j < θ := by
    by_contra h
    have hz : c j = 0 := if_neg (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using h)
    omega
  have hi : θ ≤ a i := by
    by_contra h
    have ho : c i = 1 := if_pos ⟨hβ.trans hj.1, by simpa only
      [S, Finset.mem_filter, Finset.mem_univ, true_and] using h⟩
    have ht : c j = 1 := if_pos ⟨hj.1, by simpa [S] using hj.2⟩
    omega
  have he := hgap j hj.1 hj.2
  omega

theorem exists_leviGap_vanishes_compactFixedProjection (hρ : IsSmoothLeviCuspidal (K := K) e ρ)
    {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) (Vs : Finset V) :
    ∃ C : ℤ, 0 < C ∧ ∀ (a : Fin n → ℤ) (θ : ℤ) (b : Fin m),
      (∃ i, β i = b.val ∧ θ ≤ a i) → (∃ j, β j = b.val ∧ a j < θ) →
      (∀ j, β j = b.val → a j < θ → a j + C ≤ θ) →
      ∀ v ∈ Vs, compactFixedProjection ρ hρ.1 ((localCongruence K hr).subgroupOf L)
        (isCompact_localCongruence_subgroupOf L (isClosed_blockLeviGroup e) hr hr₀)
        (ρ (leviDiagPow e a) v) = 0 := by
  classical
  let Q := (localCongruence (n := Fin n) K hr).subgroupOf L
  let hQc := isCompact_localCongruence_subgroupOf L (isClosed_blockLeviGroup e) hr hr₀
  let P := compactFixedProjection ρ hρ.1 Q hQc
  have aux (b : Fin m) (S : Finset (Fin n)) (v : V) : ∃ U : Finset L,
      (∃ i j, β i = b.val ∧ β j = b.val ∧ i ∈ S ∧ j ∉ S) →
        (∀ u ∈ U, u ∈ blockLeviRadical e (blockSplitLabel e b S)) ∧
          v ∈ Submodule.span ℂ {x | ∃ u ∈ U, ∃ w, x = ρ u w - w} := by
    by_cases hS : ∃ i j, β i = b.val ∧ β j = b.val ∧ i ∈ S ∧ j ∉ S
    · obtain ⟨U, hU⟩ := finite_radical_differences e hρ b S v hS
      exact ⟨U, fun _ => hU⟩
    · exact ⟨∅, fun h => (hS h).elim⟩
  choose U hU using aux
  let A := Finset.univ.biUnion (fun b : Fin m =>
    Finset.univ.biUnion fun S : Finset (Fin n) => Vs.biUnion (U b S))
  let B := A ∪ A.image Inv.inv
  obtain ⟨s, hs⟩ := exists_uniformizer_pow_mul_integral K
    (fun x : B × Fin n × Fin n => ((x.1.val : L).val.val - 1) x.2.1 x.2.2)
  obtain ⟨t, ht⟩ := exists_uniformizer_pow_val_le K hr₀
  refine ⟨((s + t : ℕ) : ℤ) + 1, by positivity, fun a θ b hhigh hlow hgap v hv => ?_⟩
  let S := Finset.univ.filter fun i => θ ≤ a i
  obtain ⟨i, hi, hiθ⟩ := hhigh
  obtain ⟨j, hj, hjθ⟩ := hlow
  have hS : ∃ i j, β i = b.val ∧ β j = b.val ∧ i ∈ S ∧ j ∉ S :=
    ⟨i, j, hi, hj, by simp [S, hiθ], by simp [S, not_le.mpr hjθ]⟩
  obtain ⟨hN, hspan⟩ := hU b S v hS
  let g := leviDiagPow (K := K) e a
  let P' := P.comp (ρ g)
  have hker : Submodule.span ℂ {x | ∃ u ∈ U b S v, ∃ w, x = ρ u w - w} ≤ LinearMap.ker P' := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, w, rfl⟩
    have huA : u ∈ A := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v, hv, hu⟩⟩⟩
    have hb : u ∈ B := Finset.mem_union_left _ huA
    have hb' : u⁻¹ ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv huA)
    have huN := hN u hu
    have hstep : ((s + t : ℕ) : ℤ) ≤ ((s + t : ℕ) : ℤ) + 1 := by omega
    have hconj : g * u * g⁻¹ ∈ Q :=
      localDiagPow_conj_mem_congruence K hr a u.val s t ht
        (fun i j => hs (⟨u, hb⟩, i, j)) (fun i j => hs (⟨u⁻¹, hb'⟩, i, j))
        (fun i j hx => hstep.trans (gap_of_block_radical e b hgap huN i j hx))
        (fun i j hx => hstep.trans (gap_of_block_radical e b hgap
          ((blockLeviRadical e (blockSplitLabel e b S)).inv_mem huN) i j hx))
    change P (ρ g (ρ u w - w)) = 0
    have he : ρ g (ρ u w) = ρ (g * u * g⁻¹) (ρ g w) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    rw [map_sub, map_sub, he, sub_eq_zero]
    exact compactFixedProjection_act ρ hρ.1 Q hQc ⟨_, hconj⟩ (ρ g w)
  exact hker hspan

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_leviGap_vanishes_compactFixedProjection
