import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternTranslation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralMatrices

/-! The integral subgroup of a patterned unipotent group corresponds to
the product of the valuation rings in the free matrix entries. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] {n : ℕ}
    {b : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
    (hT : ∀ i j, T i j → b i < b j)
    {U : Subgroup (GL (Fin n) K)} (hU : IsPatternGroup (F := K) (T := T) U)

include hT hU

private theorem matrixValBound_inv_of_mem_pattern {g : GL (Fin n) K} (hg : g ∈ U)
    (hint : MatrixValBound K g.val 1) :
    MatrixValBound K (g⁻¹).val 1 := by
  have hdet : g.val.det = 1 := by
    rw [← patUnip_patCoord hT hU hg, coe_patUnip, det_one_add_patMat hT]
  have hinv : (g⁻¹).val = g.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  let M : Matrix (Fin n) (Fin n) 𝒪[K] := fun i j => ⟨g.val i j, hint i j⟩
  have hM : (𝒪[K]).subtype.mapMatrix M = g.val := by
    ext i j
    rfl
  intro i j
  rw [hinv, ← hM, ← RingHom.map_adjugate]
  exact (M.adjugate i j).2

theorem mem_localIntegralGL_iff_patCoord {g : GL (Fin n) K} (hg : g ∈ U) :
    g ∈ localIntegralGL K ↔ ∀ p : PatIdx T, patCoord T g p ∈ 𝒪[K] := by
  constructor
  · intro h p
    exact h.1 p.val.1 p.val.2
  · intro h
    have hint : MatrixValBound K g.val 1 := by
      intro i j
      by_cases hij : T i j
      · exact h ⟨(i, j), hij⟩
      · rw [(hU g).1 hg i j hij]
        exact matrixValBound_one K i j
    exact ⟨hint, matrixValBound_inv_of_mem_pattern hT hU hg hint⟩

theorem patCoord_image_integralGL :
    patCoord T '' (↑(U ⊓ localIntegralGL K) : Set (GL (Fin n) K)) =
      {x | ∀ p : PatIdx T, x p ∈ 𝒪[K]} := by
  ext x
  constructor
  · rintro ⟨g, ⟨hg, h⟩, rfl⟩
    exact (mem_localIntegralGL_iff_patCoord hT hU hg).1 h
  · intro hx
    let g := patUnip K hT x
    have hg : g ∈ U := patUnip_mem hT hU x
    have he : patCoord T g = x := patCoord_patUnip hT x
    refine ⟨g, ⟨hg, (mem_localIntegralGL_iff_patCoord hT hU hg).2 ?_⟩, he⟩
    rw [he]
    exact hx

omit hT hU in
theorem patLeft_mapsTo_integralBox {k : GL (Fin n) K} (hk : k ∈ localIntegralGL K)
    {x : PatIdx T → K} (hx : ∀ p, x p ∈ 𝒪[K]) (p : PatIdx T) :
    patLeft T k x p ∈ 𝒪[K] := by
  change (k.val * patMat K T x) p.val.1 p.val.2 ∈ 𝒪[K]
  rw [Matrix.mul_apply]
  refine sum_mem fun i _ => mul_mem (hk.1 p.val.1 i) ?_
  by_cases h : T i p.val.2
  · rw [patMat_apply_of_mem T h]
    exact hx ⟨_, h⟩
  · rw [patMat_apply_of_not T h]
    exact zero_mem _

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.patCoord_image_integralGL
