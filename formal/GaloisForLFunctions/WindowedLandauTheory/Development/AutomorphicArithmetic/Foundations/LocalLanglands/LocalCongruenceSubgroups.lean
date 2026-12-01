import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralMatrices
import Mathlib.Order.Filter.Pi

/-! Closed valuation balls around the identity give compact open congruence
subgroups normalized by the integral group. These subgroups form a
neighborhood basis in the general linear group. -/

noncomputable section

open Matrix ValuativeRel Topology Filter
open scoped Valued

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K] {n : Type} [Fintype n] [DecidableEq n]

private theorem integral_of_sub_one_bound {M : Matrix n n K} {r : ValueGroupWithZero K}
    (hr : r ≤ 1) (h : MatrixValBound K (M - 1) r) : MatrixValBound K M 1 := by
  rw [← sub_add_cancel M (1 : Matrix n n K)]
  exact MatrixValBound.add K (MatrixValBound.mono K h hr) (matrixValBound_one K)

private theorem mul_sub_one_bound {A B : Matrix n n K} {r : ValueGroupWithZero K} (hr : r ≤ 1)
    (hA : MatrixValBound K (A - 1) r) (hB : MatrixValBound K (B - 1) r) :
    MatrixValBound K (A * B - 1) r := by
  have h : MatrixValBound K (A * (B - 1)) r := by
    simpa only [one_mul] using MatrixValBound.mul K (integral_of_sub_one_bound K hr hA) hB
  rw [show A * B - 1 = A * (B - 1) + (A - 1) by rw [mul_sub, mul_one]; abel]
  exact MatrixValBound.add K h hA

def localCongruence {r : ValueGroupWithZero K} (hr : r ≤ 1) : Subgroup (GL n K) where
  carrier := {g | MatrixValBound K (g.val - 1) r ∧ MatrixValBound K ((g⁻¹).val - 1) r}
  one_mem' := by
    change MatrixValBound K (1 - 1 : Matrix n n K) r ∧
      MatrixValBound K (((1 : GL n K)⁻¹).val - 1) r
    simp [MatrixValBound]
  mul_mem' := fun {g h} hg hh => by
    change MatrixValBound K (g.val * h.val - 1) r ∧
      MatrixValBound K ((h⁻¹).val * (g⁻¹).val - 1) r
    exact ⟨mul_sub_one_bound K hr hg.1 hh.1, mul_sub_one_bound K hr hh.2 hg.2⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by simpa only [inv_inv] using hg.1⟩

theorem localCongruence_le_integral {r : ValueGroupWithZero K} (hr : r ≤ 1) :
    localCongruence (n := n) K hr ≤ localIntegralGL K :=
  fun _ h => ⟨integral_of_sub_one_bound K hr h.1, integral_of_sub_one_bound K hr h.2⟩

theorem integral_conj_mem_localCongruence {r : ValueGroupWithZero K} {hr : r ≤ 1}
    {g k : GL n K} (hk : k ∈ localIntegralGL K) (hg : g ∈ localCongruence K hr) :
    k * g * k⁻¹ ∈ localCongruence K hr := by
  have key (A B : GL n K) (hA : A ∈ localIntegralGL K)
      (hB : MatrixValBound K (B.val - 1) r) :
      MatrixValBound K ((A * B * A⁻¹).val - 1) r := by
    change MatrixValBound K (A.val * B.val * (A⁻¹).val - 1) r
    rw [show A.val * B.val * (A⁻¹).val - 1 =
        A.val * (B.val - 1) * (A⁻¹).val by rw [mul_sub, mul_one, sub_mul, A.mul_inv]]
    have h := MatrixValBound.mul K (MatrixValBound.mul K hA.1 hB) hA.2
    simpa only [one_mul, mul_one] using h
  have h : (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ := by rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨key k g hk hg.1, ?_⟩
  change MatrixValBound K (((k * g * k⁻¹)⁻¹).val - 1) r
  rw [h]
  exact key k g⁻¹ hk hg.2

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem isOpen_valuation_closedBall {r : ValueGroupWithZero K} (hr : 0 < r) :
    IsOpen {x : K | valuation K x ≤ r} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine (IsValuativeTopology.hasBasis_nhds' x).mem_iff.mpr ⟨r, hr.ne', fun y hy => ?_⟩
  exact (sub_add_cancel y x) ▸ (valuation K).map_add_le (le_of_lt hy) hx

theorem isOpen_localCongruence {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) :
    IsOpen (localCongruence (n := n) K hr : Set (GL n K)) := by
  change IsOpen ({g : GL n K | ∀ i j, valuation K (g.val i j - (1 : Matrix n n K) i j) ≤ r} ∩
    {g : GL n K | ∀ i j, valuation K ((g⁻¹).val i j - (1 : Matrix n n K) i j) ≤ r})
  have h : IsOpen {g : GL n K | ∀ i j, valuation K (g.val i j - (1 : Matrix n n K) i j) ≤ r} := by
    simp only [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (isOpen_valuation_closedBall K hr₀).preimage
      ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  exact h.inter (h.preimage continuous_inv)

theorem isCompact_localCongruence {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) :
    IsCompact (localCongruence (n := n) K hr : Set (GL n K)) :=
  (isCompact_localIntegralGL K).of_isClosed_subset
    ((localCongruence K hr).isClosed_of_isOpen (isOpen_localCongruence K hr hr₀))
    (localCongruence_le_integral K hr)

private theorem exists_radius_matrixValBound {U : Set (Matrix n n K)}
    (hU : U ∈ 𝓝 (1 : Matrix n n K)) :
    ∃ r : ValueGroupWithZero K, 0 < r ∧ r ≤ 1 ∧
      ∀ M : Matrix n n K, MatrixValBound K (M - 1) r → M ∈ U := by
  classical
  let e : (n × n → K) ≃ₜ Matrix n n K := Homeomorph.piCurry
  let x := e.symm (1 : Matrix n n K)
  have h : e ⁻¹' U ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds (by simpa [x])
  rw [nhds_pi] at h
  obtain ⟨I, _, V, hV, hsub⟩ := Filter.mem_pi.mp h
  have hcoord (i : n × n) := (IsValuativeTopology.hasBasis_nhds' (x i)).mem_iff.mp (hV i)
  choose ri hri hriV using hcoord
  let S := insert 1 (Finset.univ.image ri)
  have hSn : S.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let t := S.min' hSn
  have ht_mem : t ∈ S := Finset.min'_mem S hSn
  have hpos : 0 < t := by
    rcases Finset.mem_insert.mp ht_mem with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp he
      exact hi ▸ (zero_lt_iff.mpr (hri i))
  obtain ⟨u, hu, hu₁⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  let r := valuation K u * t
  have hrt : r < t := mul_lt_of_lt_one_left hpos hu₁
  refine ⟨r, mul_pos (zero_lt_iff.mpr (by simpa only [ne_eq, map_eq_zero] using hu)) hpos,
    hrt.le.trans (Finset.min'_le _ _ (Finset.mem_insert_self ..)), fun M hM => ?_⟩
  have hM' : e.symm M ∈ Set.pi I V := by
    rintro ⟨i, j⟩ _
    apply hriV (i, j)
    exact (hM i j).trans_lt (hrt.trans_le (Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))))
  have hm := hsub hM'
  simpa only [Set.mem_preimage, e.apply_symm_apply] using hm

theorem exists_localCongruence_subset {U : Set (GL n K)} (hU : U ∈ 𝓝 (1 : GL n K)) :
    ∃ (r : ValueGroupWithZero K) (hr : r ≤ 1), 0 < r ∧
      (localCongruence (n := n) K hr : Set (GL n K)) ⊆ U := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  change V ∈ 𝓝 ((1 : Matrix n n K), MulOpposite.op (1 : Matrix n n K)) at hV
  rw [nhds_prod_eq] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := Filter.mem_prod_iff.mp hV
  have hV₂' : MulOpposite.op ⁻¹' V₂ ∈ 𝓝 (1 : Matrix n n K) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hV₂
  obtain ⟨r₁, hr₁, hr₁', h₁⟩ := exists_radius_matrixValBound K hV₁
  obtain ⟨r₂, hr₂, _, h₂⟩ := exists_radius_matrixValBound K hV₂'
  let r := min r₁ r₂
  refine ⟨r, (min_le_left _ _).trans hr₁', lt_min hr₁ hr₂, fun g hg => ?_⟩
  refine hVU (hsub ⟨h₁ g.val (MatrixValBound.mono K hg.1 (min_le_left _ _)),
    h₂ (g⁻¹).val (MatrixValBound.mono K hg.2 (min_le_right _ _))⟩)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localCongruence_subset
#print axioms GlobalTheory.GLp.isCompact_localCongruence
