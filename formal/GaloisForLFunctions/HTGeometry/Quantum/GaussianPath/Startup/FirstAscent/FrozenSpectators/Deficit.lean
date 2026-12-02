import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.ActiveUnitary
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Phases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.UnitaryFloor

/-! # Antipodal lower bound against a circuit of fixed physical support -/

open Matrix Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
open AntipodalError
open private norm_image from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.UnitaryFloor
noncomputable section
variable {n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

private theorem embed_add {K : ℕ} (S : Finset (Fin K)) (b : Bits K) (x y : EuclideanSpace ℂ (S→Bool)) :
    embed S b x+embed S b y=embed S b (x+y) := by
  ext i
  by_cases hi : i∈sheet Sᶜ b <;> simp [embed,hi]

/-- A common active propagator and a full circle of exterior phases
bound the antipodal deficit by the sum of the leakage and mesh errors. -/
theorem sheet_deficit (u : PathShell n) (S : Finset (Fin (n+2))) (t leakage mesh : ℝ)
    (Y : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hs : IsSiteSupported S Y) (hY : Y∈unitary _)
    (V : unitary (Matrix (S→Bool) (S→Bool) ℂ))
    (hV : ∀ z : ℂ, ‖z‖=1 → ∃ (b : Bits (n+2)) (c : ℂ), ‖c-z‖ ≤ mesh ∧
      unitaryEvolution (compressed S b (pathHamiltonian u)) t=c • V.val)
    (htrans : ∀ b, let P := sheetProjection Sᶜ b
      ‖unitaryEvolution (pathHamiltonian u) t*P-
        P*liftLocalMatrix S (unitaryEvolution (compressed S b (pathHamiltonian u)) t)‖ ≤ leakage) :
    deficit (unitaryEvolution (pathHamiltonian u) t) Y ≤ leakage+mesh := by
  let U := unitaryEvolution (pathHamiltonian u) t
  have hU := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  obtain ⟨A,hA⟩ := active_unitary S hs hY
  obtain ⟨z,v,hz,hv,he⟩ := relative_eigenvector V A
  obtain ⟨b,c,hc,hb⟩ := hV (-z) (by rwa [norm_neg])
  rw [sub_neg_eq_add] at hc
  let x := embed S b v
  let P := sheetProjection Sᶜ b
  let B := unitaryEvolution (compressed S b (pathHamiltonian u)) t
  let Z := liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S B
  let Φ := Matrix.toEuclideanCLM (n:=Bits (n+2)) (𝕜:=ℂ)
  let ψ := Matrix.toEuclideanCLM (n:=S→Bool) (𝕜:=ℂ)
  have hx : ‖x‖=‖v‖ := norm_embed S b v
  have hpx : Φ P x=x := projection_embed S b v
  have hzx : Φ Z x=embed S b (ψ B v) := action_embed S b B v
  have hyx : Φ Y x=embed S b (ψ A.val v) := by
    rw [hA]
    exact action_embed S b A.val v
  have hzsum : Φ (P*Z+Y) x=embed S b (ψ B v+ψ A.val v) := by
    rw [map_add,_root_.add_apply,map_mul,ContinuousLinearMap.mul_apply,hzx,projection_embed,hyx,embed_add]
  have hsum : ‖Φ (P*Z+Y) x‖ ≤ mesh*‖v‖ := by
    have hB : B=c • V.val := hb
    rw [hzsum,norm_embed,hB,map_smul,ContinuousLinearMap.smul_apply,he,←add_smul,norm_smul,
      norm_image V.val V.2 v]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hd : ‖U*P-P*Z‖ ≤ leakage := htrans b
  have hres : ‖Φ (U*P-P*Z) x‖ ≤ leakage*‖v‖ := by
    exact ((Φ (U*P-P*Z)).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (congrArg (_*·) hx))
  have heq : Φ (U+Y) x=Φ (U*P-P*Z) x+Φ (P*Z+Y) x := by
    simp only [map_add,map_sub,map_mul,_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.mul_apply,hpx]
    abel
  have hnon : 0≤deficit U Y := sqrt_nonneg _
  have htwo : deficit U Y≤2 := (sqrt_le_sqrt (sub_le_self 4 (sq_nonneg ‖U-Y‖))).trans_eq (by norm_num)
  have hfloor := (deficit_floor_iff U Y hU hY hnon htwo).mp le_rfl x
  change deficit U Y*‖x‖≤‖Φ (U+Y) x‖ at hfloor
  rw [hx,heq] at hfloor
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  exact (hfloor.trans ((norm_add_le ..).trans (add_le_add hres hsum))).trans_eq (by ring)

/-- Once the untouched longitudinal mass spans a full turn, the global
coefficient norm bounds both errors for every unitary on the support. -/
theorem supported_deficit (u : PathShell n) (S : Finset (Fin (n+2))) {t : ℝ} (ht : 0<t)
    (Y : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hs : IsSiteSupported S Y) (hY : Y∈unitary _) :
    ∃ R : Finset (Fin (n+2)), R.card≤43*S.card ∧
      (2*π≤t*(2*∑ i∈Rᶜ, |u (.inl (i,2))|) →
        deficit (unitaryEvolution (pathHamiltonian u) t) Y≤(sqrt 21+42)*t*‖u‖) := by
  obtain ⟨R,_,hR,V,hV⟩ := compressed_phases u S ht
  refine ⟨R,hR,fun hspan => ?_⟩
  have hb := sheet_deficit u S t (t*(sqrt 21*‖u‖)) (42*t*‖u‖) Y hs hY V (hV hspan)
    (fun b => by simpa only [abs_of_pos ht] using restricted_evolution u S b t)
  exact hb.trans_eq (by ring)

#print axioms supported_deficit
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
