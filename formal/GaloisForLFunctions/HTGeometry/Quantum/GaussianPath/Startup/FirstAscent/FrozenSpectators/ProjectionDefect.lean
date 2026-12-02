import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Leakage

/-! # Generator defect of the projection onto a frozen spin sheet -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
variable {n : ℕ}

/-- Orthogonal projection onto configurations agreeing with b at all frozen sites. -/
def sheetProjection {K : ℕ} (F : Finset (Fin K)) (b : Bits K) : Matrix (Bits K) (Bits K) ℂ :=
  diagonal fun x => if x∈sheet F b then 1 else 0

theorem sheetProjection_sq {K : ℕ} (F : Finset (Fin K)) (b : Bits K) :
    sheetProjection F b * sheetProjection F b=sheetProjection F b := by
  rw [sheetProjection,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split <;> simp

private theorem projection_action {K : ℕ} (F : Finset (Fin K)) (b : Bits K) (x : Bits K→ℂ) (i : Bits K) :
    (sheetProjection F b *ᵥ x) i=if i∈sheet F b then x i else 0 := by
  rw [sheetProjection,Matrix.mulVec_diagonal]
  split <;> simp_all

private theorem projection_contractive {K : ℕ} (F : Finset (Fin K)) (b : Bits K) (v : EuclideanSpace ℂ (Bits K)) :
    ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (sheetProjection F b) v‖≤‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  change ‖(sheetProjection F b *ᵥ v.ofLp) i‖^2≤_
  rw [projection_action]
  split
  · exact le_rfl
  · simpa only [norm_zero,zero_pow (by decide : 2≠0)] using sq_nonneg (‖v i‖)

/-- Projecting either before or after the Hamiltonian differs on sheet inputs
by at most the square root of the total row leakage bound. -/
theorem sheet_generator_defect (u : PathShell n) (F : Finset (Fin (n+2))) (b : Bits (n+2)) :
    let P := sheetProjection F b
    let H := pathHamiltonian u
    ‖H*P-P*(P*H*P)‖ ≤ sqrt 21*‖u‖ := by
  intro P H
  let B := H*P-P*(P*H*P)
  let T := Matrix.toEuclideanCLM (𝕜:=ℂ) B
  change ‖T‖≤_
  apply T.opNorm_le_bound (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  intro v
  let w := Matrix.toEuclideanCLM (𝕜:=ℂ) P v
  have hw i : w i=if i∈sheet F b then v i else 0 := projection_action F b _ i
  have hv := sheet_leakage u F b w (fun x hx => (hw x).trans (if_neg hx))
  have hpp : P*P=P := sheetProjection_sq F b
  have hcollapse : P*(P*H*P)=P*(H*P) := by simp only [←mul_assoc,hpp]
  have ht i : T v i=if i∈sheet F b then 0 else (H *ᵥ w.ofLp) i := by
    change (B *ᵥ v.ofLp) i=_
    dsimp only [B]
    rw [hcollapse]
    simp only [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,Pi.sub_apply]
    change (H *ᵥ w.ofLp) i-(P *ᵥ (H *ᵥ w.ofLp)) i=_
    rw [projection_action F b]
    split <;> simp
  have he : ‖T v‖^2 = ∑ i∈(sheet F b)ᶜ, ‖(H *ᵥ w.ofLp) i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hc : (sheet F b)ᶜ=univ.filter (fun i => i∉sheet F b) := by ext; simp
    rw [hc,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i∈sheet F b <;> simp [ht,hi]
  have hc := projection_contractive F b v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he]
  apply hv.trans
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hc 2)
    (by positivity : 0≤21*‖u‖^2)
  simpa only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤21),mul_assoc] using h

#print axioms sheet_generator_defect
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
