import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # Uniform variation of a product of relaxed orthogonal projections -/

open ContinuousLinearMap Submodule
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
private abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

/-- The complement of the projected subspace is attenuated by r. -/
def relax (P : Op E) (r : ℝ) : Op E := P + (r:ℂ) • (1-P)

private theorem split_norm (P : Op E) (hP : IsStarProjection P) (a b : E) (r : ℝ) :
    ‖P a+(r:ℂ) • ((1-P) b)‖^2=‖P a‖^2+r^2*‖(1-P) b‖^2 := by
  obtain ⟨hK,heq⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  let K := P.range
  letI : K.HasOrthogonalProjection := hK
  have h₁ : P a∈K := ⟨a,rfl⟩
  have h₂ : (1-P) b∈Kᗮ := by
    change b-P b ∈ Kᗮ
    rw [heq]
    exact Submodule.sub_starProjection_mem_orthogonal b
  have ho : inner ℂ (P a) ((r:ℂ) • ((1-P) b))=0 :=
    (Submodule.mem_orthogonal K _).mp (Kᗮ.smul_mem _ h₂) _ h₁
  simpa only [←sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P a) _ ho

private theorem dissipation (P : Op E) (hP : IsStarProjection P) (r : ℝ) (hr : r^2≤1) (v w : E) :
    (1-r^2)*‖P v-relax P r w‖^2+r^2*‖relax P r w‖^2 ≤ (1-r^2)*‖v-w‖^2+r^2*‖w‖^2 := by
  have hs (x : E) : ‖x‖^2=‖P x‖^2+‖(1-P) x‖^2 := by
    have hd : (1-P) x=x-P x := rfl
    simpa only [Complex.ofReal_one,one_smul,hd,add_sub_cancel,one_pow,one_mul] using split_norm P hP x x 1
  have hdiff : P v-relax P r w=P (v-w)+((-r:ℝ):ℂ) • ((1-P) w) := by
    simp only [relax,add_apply,smul_apply,map_sub,Complex.ofReal_neg,neg_smul]
    abel
  rw [hdiff,split_norm P hP,neg_sq]
  change (1-r^2)*_+r^2*‖P w+(r:ℂ) • ((1-P) w)‖^2≤_
  rw [split_norm P hP,hs (v-w),hs w]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖(1-P) (v-w)‖)]

/-- A single dissipation inequality controls both products on the
same vector, independently of word length and the order of the projections. -/
theorem projection_product_energy (L : List (Op E)) (hL : ∀ P∈L, IsStarProjection P)
    (r : ℝ) (hr : r^2≤1) (x : E) :
    let Y := L.prod x
    let Z := (L.map (fun P => relax P r)).prod x
    (1-r^2)*‖Y-Z‖^2+r^2*‖Z‖^2≤r^2*‖x‖^2 := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have h := ih (fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))
    exact (dissipation P (hL P List.mem_cons_self) r hr _ _).trans h

/-- Comparing weights one half and one quarter on the corresponding
reflections costs at most 1/√3 in operator norm. -/
theorem projection_product_half (L : List (Op E)) (hL : ∀ P∈L, IsStarProjection P) :
    ‖L.prod-(L.map (fun P => relax P (1/2))).prod‖≤1/Real.sqrt 3 := by
  have hc : 0<(1/Real.sqrt 3:ℝ) := by positivity
  apply opNorm_le_bound _ hc.le
  intro x
  have h := projection_product_energy L hL (1/2) (by norm_num) x
  dsimp only at h
  rw [sub_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h,sq_nonneg ‖(L.map (fun P => relax P (1/2))).prod x‖]

#print axioms projection_product_half
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
