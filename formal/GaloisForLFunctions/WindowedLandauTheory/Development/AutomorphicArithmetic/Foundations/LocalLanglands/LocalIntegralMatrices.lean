import GaloisForLFunctions.WindowedLandauTheory.SatakeDualWeyl.AdelicIwasawaHecke.Cartan
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-! Integral invertible matrices over a nonarchimedean local field
form a compact group. Entry bounds control products through the ultrametric inequality. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K] {n : Type} [Fintype n] [DecidableEq n]

def MatrixValBound (M : Matrix n n K) (r : ValueGroupWithZero K) : Prop :=
  ∀ i j, valuation K (M i j) ≤ r

theorem MatrixValBound.mono {M : Matrix n n K} {r s : ValueGroupWithZero K}
    (hM : MatrixValBound K M r) (h : r ≤ s) : MatrixValBound K M s :=
  fun i j => (hM i j).trans h

theorem MatrixValBound.add {M N : Matrix n n K} {r : ValueGroupWithZero K}
    (hM : MatrixValBound K M r) (hN : MatrixValBound K N r) :
    MatrixValBound K (M + N) r :=
  fun i j => (valuation K).map_add_le (hM i j) (hN i j)

theorem MatrixValBound.mul {M N : Matrix n n K} {r s : ValueGroupWithZero K}
    (hM : MatrixValBound K M r) (hN : MatrixValBound K N s) :
    MatrixValBound K (M * N) (r * s) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (valuation K).map_sum_le
  intro k _
  rw [map_mul]
  exact mul_le_mul' (hM i k) (hN k j)

theorem matrixValBound_one : MatrixValBound K (1 : Matrix n n K) 1 := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne h, map_zero]
    exact zero_le'

def localIntegralGL : Subgroup (GL n K) where
  carrier := {g | MatrixValBound K g.val 1 ∧ MatrixValBound K (g⁻¹).val 1}
  one_mem' := by
    change MatrixValBound K (1 : Matrix n n K) 1 ∧ MatrixValBound K (1 : Matrix n n K) 1
    exact ⟨matrixValBound_one K, matrixValBound_one K⟩
  mul_mem' := fun {g h} hg hh => by
    change MatrixValBound K (g.val * h.val) 1 ∧ MatrixValBound K ((h⁻¹).val * (g⁻¹).val) 1
    exact ⟨by simpa only [one_mul] using MatrixValBound.mul K hg.1 hh.1,
      by simpa only [one_mul] using MatrixValBound.mul K hh.2 hg.2⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by simpa only [inv_inv] using hg.1⟩

theorem localIntegralGL_eq_range :
    localIntegralGL (n := n) K = (GeneralLinearGroup.map (algebraMap 𝒪[K] K)).range := by
  change localIntegralGL K = WindowedLandauTheory.UG.GLint n 𝒪[K]
  ext g
  constructor
  · rintro ⟨hg, hg'⟩
    exact WindowedLandauTheory.UG.P.cartan_mem_of_entries 𝒪[K] g hg hg'
  · intro hg
    exact ⟨WindowedLandauTheory.UG.P.cartan_entries_of_mem 𝒪[K] g hg,
      WindowedLandauTheory.UG.P.cartan_entries_of_mem 𝒪[K] g⁻¹ (Subgroup.inv_mem _ hg)⟩

theorem isCompact_localIntegralGL [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    IsCompact (localIntegralGL (n := n) K : Set (GL n K)) := by
  rw [localIntegralGL_eq_range]
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  letI : CompactSpace (Matrix n n 𝒪[K]) := inferInstanceAs (CompactSpace (n → n → 𝒪[K]))
  letI : T1Space (Matrix n n 𝒪[K]) := inferInstanceAs (T1Space (n → n → 𝒪[K]))
  letI : CompactSpace (GL n 𝒪[K]) := inferInstanceAs (CompactSpace (Matrix n n 𝒪[K])ˣ)
  exact isCompact_range (Units.continuous_map (continuous_id.matrix_map continuous_subtype_val))

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isCompact_localIntegralGL
