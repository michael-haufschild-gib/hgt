import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternIntegralBox
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! Haar measure in the free matrix entries computes indices in the
integral subgroup of a patterned unipotent group. Left translation
there is affine and its linear part preserves the integral box. -/

noncomputable section

open Matrix MeasureTheory Measure Set ValuativeRel
open scoped ValuativeRel Pointwise ENNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} {b : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
    (hT : ∀ i j, T i j → b i < b j)
    {U : Subgroup (GL (Fin n) K)} (hU : IsPatternGroup (F := K) (T := T) U)
    (hTt : ∀ i j k, T i j → T j k → T i k)

private theorem continuous_linearMap_pi {ι : Type*} [Fintype ι] (L : (ι → K) →ₗ[K] (ι → K)) :
    Continuous L := by
  classical
  let v := Pi.basisFun K ι
  have h (x : ι → K) : L x = ∑ i, x i • L (v i) := by
    conv_lhs => rw [← v.sum_repr x]
    simp only [_root_.map_sum, map_smul, v, Pi.basisFun_repr]
  change Continuous (fun x => L x)
  rw [funext h]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

local instance : ContinuousConstSMul ((PatIdx T → K) ≃ₗ[K] (PatIdx T → K)) (PatIdx T → K) :=
  ⟨fun L => continuous_linearMap_pi L.toLinearMap⟩

variable [MeasurableSpace (PatIdx T → K)] [BorelSpace (PatIdx T → K)]
    (μ : Measure (PatIdx T → K)) [μ.IsAddHaarMeasure] [μ.Regular]

include μ in
private theorem patLeft_haarChar_eq_one {k : GL (Fin n) K} (hk : k ∈ U ⊓ localIntegralGL K) :
    distribHaarChar (PatIdx T → K) (patLeftEquiv T hT hU hTt hk.1) = 1 := by
  let D : Set (PatIdx T → K) := Set.univ.pi fun _ => (𝒪[K] : Set K)
  let L := patLeftEquiv T hT hU hTt hk.1
  have hDo : IsOpen D := isOpen_set_pi Set.finite_univ fun _ _ => (valuation K).isOpen_valuationSubring
  have hDc : IsCompact D :=
    isCompact_univ_pi fun _ => isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace 𝒪[K]))
  have hDz : (0 : PatIdx T → K) ∈ D := fun _ _ => zero_mem _
  have he : L • D = D := by
    change L '' D = D
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ i _
      exact patLeft_mapsTo_integralBox hk.2 (fun j => hx j (Set.mem_univ _)) i
    · intro x hx
      have hL : L.symm x ∈ D := fun i _ =>
        patLeft_mapsTo_integralBox ((localIntegralGL K).inv_mem hk.2)
          (fun j => hx j (Set.mem_univ _)) i
      exact ⟨L.symm x, hL, L.apply_symm_apply x⟩
  apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := D)
    (hDo.measure_ne_zero μ ⟨0, hDz⟩) hDc.measure_lt_top.ne
  rw [he, ENNReal.coe_one, one_mul]

theorem continuous_patCoord : Continuous (patCoord (F := K) T) := by
  exact continuous_pi fun p => Units.continuous_val.matrix_elem p.val.1 p.val.2

include hT hU hTt in
/-- A compact subgroup of finite relative index occupies the reciprocal
fraction of the integral box in the entry coordinates. -/
theorem measure_patCoord_integralGL_eq_relIndex_mul {L : Subgroup (GL (Fin n) K)}
    (hL : L ≤ U ⊓ localIntegralGL K) (hLc : IsCompact (L : Set (GL (Fin n) K)))
    (hfin : L.relIndex (U ⊓ localIntegralGL K) ≠ 0) :
    μ (patCoord T '' (↑(U ⊓ localIntegralGL K) : Set (GL (Fin n) K))) =
      (L.relIndex (U ⊓ localIntegralGL K) : ℝ≥0∞) * μ (patCoord T '' (L : Set (GL (Fin n) K))) := by
  classical
  let U₀ := U ⊓ localIntegralGL K
  let S : Subgroup U₀ := L.subgroupOf U₀
  have hSi : S.index = L.relIndex U₀ := rfl
  letI : S.FiniteIndex := ⟨hSi.symm ▸ hfin⟩
  letI := Fintype.ofFinite (U₀ ⧸ S)
  let k (q : U₀ ⧸ S) : GL (Fin n) K := (Quotient.out q : U₀).val
  have hk (q : U₀ ⧸ S) : k q ∈ U₀ := (Quotient.out q : U₀).2
  let piece (q : U₀ ⧸ S) := patCoord T '' ((fun l => k q * l) '' (L : Set (GL (Fin n) K)))
  have hcover : patCoord T '' (U₀ : Set (GL (Fin n) K)) = ⋃ q, piece q := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      let g₀ : U₀ := ⟨g, hg⟩
      let q : U₀ ⧸ S := QuotientGroup.mk g₀
      have hq : (Quotient.out q : U₀)⁻¹ * g₀ ∈ S :=
        QuotientGroup.eq.mp (Quotient.out_eq q)
      refine Set.mem_iUnion.mpr ⟨q, g, ⟨(k q)⁻¹ * g, hq, ?_⟩, rfl⟩
      exact mul_inv_cancel_left _ _
    · intro hx
      obtain ⟨q, _, ⟨l, hl, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨_, U₀.mul_mem (hk q) (hL hl), rfl⟩
  have hpiece (q : U₀ ⧸ S) : μ (piece q) = μ (patCoord T '' (L : Set (GL (Fin n) K))) := by
    let E := patLeftEquiv T hT hU hTt (hk q).1
    have he : piece q = (fun x => patCoord T (k q) + x) '' (E • (patCoord T '' (L : Set (GL (Fin n) K)))) := by
      change piece q = (fun x => patCoord T (k q) + x) '' (E '' (patCoord T '' (L : Set (GL (Fin n) K))))
      ext x
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, (patCoord_mul hT hU hTt (hL hl).1).symm⟩
      · rintro ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, patCoord_mul hT hU hTt (hL hl).1⟩
    rw [he, Set.image_add_left, measure_preimage_add, ← distribHaarChar_mul μ E,
      patLeft_haarChar_eq_one hT hU hTt μ (hk q), ENNReal.coe_one, one_mul]
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro q q' hqq'
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ ⟨_, ⟨l', hl', rfl⟩, he⟩
    apply hqq'
    have h₁ := patUnip_patCoord hT hU (U₀.mul_mem (hk q) (hL hl)).1
    have h₂ := patUnip_patCoord hT hU (U₀.mul_mem (hk q') (hL hl')).1
    have hmul : k q' * l' = k q * l := h₂.symm.trans ((congrArg (patUnip K hT) he).trans h₁)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    apply Subgroup.mem_subgroupOf.mpr
    have h : (((Quotient.out q : U₀)⁻¹ * Quotient.out q' : U₀) : GL (Fin n) K) = l * l'⁻¹ := by
      change (k q)⁻¹ * k q' = l * l'⁻¹
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, hmul, inv_mul_cancel_left]
    rw [h]
    exact L.mul_mem hl (L.inv_mem hl')
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  have hmeas (q : U₀ ⧸ S) : MeasurableSet (piece q) :=
    ((hLc.image (continuous_const_mul (k q))).image (continuous_patCoord (T := T))).isClosed.measurableSet
  rw [hcover, measure_iUnion hdisj hmeas, tsum_fintype]
  simp only [hpiece, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hSi, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.measure_patCoord_integralGL_eq_relIndex_mul
