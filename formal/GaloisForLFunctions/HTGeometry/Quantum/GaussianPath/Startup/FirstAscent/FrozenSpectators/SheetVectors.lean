import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.RestrictedEvolution

/-! # Isometric inclusion of the active register into an exterior sheet -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
variable {K : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

private theorem restrict_fill (S : Finset (Fin K)) (b : Bits K) (x : S→Bool) :
    restrictLocalConfiguration S (fill S b x)=x := by
  funext i
  simp [restrictLocalConfiguration,fill,i.property]

private theorem fill_mem_sheet (S : Finset (Fin K)) (b : Bits K) (x : S→Bool) :
    fill S b x∈sheet Sᶜ b := mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [fill,mem_compl.mp hi]⟩

private theorem sheet_sum {M : Type*} [AddCommMonoid M] (S : Finset (Fin K)) (b : Bits K) (f : Bits K→M) :
    ∑ x∈sheet Sᶜ b, f x=∑ x, f (fill S b x) := by
  classical
  symm
  apply sum_nbij' (fill S b) (restrictLocalConfiguration S)
  · exact fun x _ => fill_mem_sheet S b x
  · exact fun _ _ => mem_univ _
  · exact fun x _ => restrict_fill S b x
  · intro x hx
    funext i
    by_cases h : i∈S
    · simp [fill,h,restrictLocalConfiguration]
    · simpa only [fill,dif_neg h] using ((mem_filter.mp hx).2 i (mem_compl.mpr h)).symm
  · exact fun _ _ => rfl

/-- A register vector on the sheet, with zero coordinates elsewhere. -/
def embed (S : Finset (Fin K)) (b : Bits K) (v : EuclideanSpace ℂ (S→Bool)) :
    EuclideanSpace ℂ (Bits K) := WithLp.toLp 2 fun x =>
      if x∈sheet Sᶜ b then v (restrictLocalConfiguration S x) else 0

theorem norm_embed (S : Finset (Fin K)) (b : Bits K) (v : EuclideanSpace ℂ (S→Bool)) :
    ‖embed S b v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ x∈sheet Sᶜ b, ‖v (restrictLocalConfiguration S x)‖^2 := by
      rw [sheet,sum_filter]
      refine sum_congr rfl fun x _ => ?_
      simp only [embed,sheet,mem_filter,mem_univ,true_and,WithLp.ofLp_toLp]
      split <;> simp_all
    _ = _ := by rw [sheet_sum]; simp only [restrict_fill]

theorem projection_embed (S : Finset (Fin K)) (b : Bits K) (v : EuclideanSpace ℂ (S→Bool)) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (sheetProjection Sᶜ b) (embed S b v)=embed S b v := by
  ext x
  change (sheetProjection _ _ *ᵥ _) x=_
  rw [sheetProjection,Matrix.mulVec_diagonal]
  by_cases hx : x∈sheet Sᶜ b <;> simp [embed,hx]

/-- Acting by a lifted active matrix commutes with inclusion into any sheet. -/
theorem action_embed (S : Finset (Fin K)) (b : Bits K) (V : Matrix (S→Bool) (S→Bool) ℂ)
    (v : EuclideanSpace ℂ (S→Bool)) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (liftLocalMatrix S V) (embed S b v)=
      embed S b (Matrix.toEuclideanCLM (𝕜:=ℂ) V v) := by
  ext x
  change (∑ y, liftLocalMatrix S V x y*(embed S b v) y)=_
  calc
    _ = ∑ y∈sheet Sᶜ b, liftLocalMatrix S V x y*v (restrictLocalConfiguration S y) := by
      rw [sheet,sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : ∀ i∉S, y i=b i <;> simp [embed,sheet,hy]
    _ = _ := by
      rw [sheet_sum]
      by_cases hx : x∈sheet Sᶜ b
      · have he (y : S→Bool) := ((in_frozen_sheet S b x).mp hx).trans
          ((in_frozen_sheet S b _).mp (fill_mem_sheet S b y)).symm
        have hval (y : S→Bool) : liftLocalMatrix S V x (fill S b y)=V (restrictLocalConfiguration S x) y := by
          rw [liftLocalMatrix,if_pos (he y),restrict_fill]
        simp only [hval,restrict_fill,embed,hx,ite_true]
        rfl
      · have he (y : S→Bool) : restrictOutsideConfiguration S x≠restrictOutsideConfiguration S (fill S b y) :=
          fun h => hx ((in_frozen_sheet S b x).mpr (h.trans ((in_frozen_sheet S b _).mp (fill_mem_sheet S b y))))
        simp only [liftLocalMatrix,he,ite_false,zero_mul,sum_const_zero,embed,hx]

#print axioms action_embed
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
