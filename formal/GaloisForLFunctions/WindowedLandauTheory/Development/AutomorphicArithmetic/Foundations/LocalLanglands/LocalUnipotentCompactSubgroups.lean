import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockUnipotentRadicals
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanContraction

/-! Any compact set in a block unipotent radical lies in a compact open
subgroup. A diagonal with exponents decreasing by block contracts every
entry of the given matrices into an integral congruence subgroup. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (b : Fin n → ℕ)

theorem isClosed_localBlockUnipotentRadical :
    IsClosed (blockUnipotentRadical K b : Set (GL (Fin n) K)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  have h : (blockUnipotentRadical K b : Set (GL (Fin n) K)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : b j ≤ b i, {g : GL (Fin n) K | (g.val - 1) i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_blockUnipotentRadical, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((Units.continuous_val.matrix_elem i j).sub continuous_const) continuous_const

private theorem exists_uniformizer_pow_mul_integral_of_isCompact {S : Set K} (hS : IsCompact S) :
    ∃ s : ℕ, ∀ x ∈ S, localUniformizer K ^ s * x ∈ 𝒪[K] := by
  classical
  let U (r : ℕ) := {x : K | localUniformizer K ^ r * x ∈ 𝒪[K]}
  have hU (r : ℕ) : IsOpen (U r) :=
    ((valuation K).isOpen_valuationSubring).preimage (continuous_const.mul continuous_id)
  have hcov : S ⊆ ⋃ r : ℕ, U r := by
    intro x _
    obtain ⟨r, hr⟩ := exists_uniformizer_pow_mul_integral K (fun _ : Unit => x)
    exact Set.mem_iUnion.mpr ⟨r, hr ()⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover U hU hcov
  let m := F.sup id
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp (hF hx)
  have hrm : r ≤ m := Finset.le_sup (f := id) hr
  change localUniformizer K ^ r * x ∈ 𝒪[K] at hxr
  have hπ : localUniformizer K ∈ 𝒪[K] := (val_localUniformizer_lt_one K).le
  have hm : m = (m - r) + r := (Nat.sub_add_cancel hrm).symm
  rw [hm, pow_add, mul_assoc]
  exact mul_mem (pow_mem hπ _) hxr

theorem exists_compactOpen_subgroup_of_compact_unipotent {S : Set (blockUnipotentRadical K b)}
    (hS : IsCompact S) :
    ∃ H : Subgroup (blockUnipotentRadical K b), IsCompact (H : Set (blockUnipotentRadical K b)) ∧
      IsOpen (H : Set (blockUnipotentRadical K b)) ∧ S ⊆ H := by
  let U := blockUnipotentRadical K b
  let T := S ∪ Inv.inv '' S
  have hT : IsCompact T := hS.union (hS.image continuous_inv)
  let entry (ij : Fin n × Fin n) (u : U) := (u.val.val - 1) ij.1 ij.2
  let B := ⋃ ij : Fin n × Fin n, entry ij '' T
  have hB : IsCompact B := isCompact_iUnion fun ij =>
    hT.image (((Units.continuous_val.matrix_elem ij.1 ij.2).comp continuous_subtype_val).sub continuous_const)
  obtain ⟨s, hs⟩ := exists_uniformizer_pow_mul_integral_of_isCompact hB
  have he (u : U) (hu : u ∈ T) (i j : Fin n) :
      localUniformizer K ^ s * (u.val.val - 1) i j ∈ 𝒪[K] :=
    hs _ (Set.mem_iUnion.mpr ⟨(i, j), u, hu, rfl⟩)
  let a (i : Fin n) : ℤ := -(s : ℤ) * b i
  let g := localDiagPow K a
  let Q := localCongruence (n := Fin n) K (r := 1) le_rfl
  let e : GL (Fin n) K ≃ₜ GL (Fin n) K :=
    (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  let C := Q.comap (MulAut.conj g).toMonoidHom
  let H := C.subgroupOf U
  have hC : (C : Set (GL (Fin n) K)) = e ⁻¹' (Q : Set (GL (Fin n) K)) := rfl
  refine ⟨H, ?_, ?_, fun v hv => ?_⟩
  · change IsCompact (Subtype.val ⁻¹' (C : Set (GL (Fin n) K)) : Set U)
    apply (isClosed_localBlockUnipotentRadical b).isClosedEmbedding_subtypeVal.isCompact_preimage
    rw [hC]
    exact e.isCompact_preimage.mpr (isCompact_localCongruence K le_rfl zero_lt_one)
  · exact ((isOpen_localCongruence K le_rfl zero_lt_one).preimage e.continuous).preimage continuous_subtype_val
  · have hx : v ∈ T := Or.inl hv
    have hxi : v⁻¹ ∈ T := Or.inr ⟨v, hv, rfl⟩
    have hgap (u : U) (i j : Fin n) (hu : (u.val.val - 1) i j ≠ 0) :
        (s : ℤ) ≤ a i - a j := by
      have hij : b i < b j := lt_of_not_ge fun h => hu (u.2 i j h)
      have hj : (1 : ℤ) ≤ (b j : ℤ) - b i := by omega
      show (s : ℤ) ≤ a i - a j
      calc
        (s : ℤ) = (s : ℤ) * 1 := (mul_one _).symm
        _ ≤ (s : ℤ) * ((b j : ℤ) - b i) := mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg _)
        _ = _ := by simp only [a]; ring
    change g * v.val * g⁻¹ ∈ Q
    refine localDiagPow_conj_mem_congruence K (r := 1) le_rfl a v.val s 0 (by simp)
      (he v hx) (he v⁻¹ hxi) ?_ ?_
    · intro i j h
      simpa only [Nat.add_zero] using hgap v i j h
    · intro i j h
      simpa only [Nat.add_zero] using hgap v⁻¹ i j h

theorem exists_compactOpen_subgroup_of_finset_unipotent (S : Finset (blockUnipotentRadical K b)) :
    ∃ H : Subgroup (blockUnipotentRadical K b), IsCompact (H : Set (blockUnipotentRadical K b)) ∧
      IsOpen (H : Set (blockUnipotentRadical K b)) ∧ ∀ v ∈ S, v ∈ H :=
  exists_compactOpen_subgroup_of_compact_unipotent b S.finite_toSet.isCompact

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_compactOpen_subgroup_of_compact_unipotent
