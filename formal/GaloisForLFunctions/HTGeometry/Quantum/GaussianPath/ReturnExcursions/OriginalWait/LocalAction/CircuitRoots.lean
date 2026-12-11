import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.ExponentialScale
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.TranslatedSigns

/-! # Spectral roots accessible by a local evolution followed by a short circuit -/
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
open EmptyVisitFlux.Subdivisions
noncomputable section

/-- Signed copies of Y that admit a single static local evolution and
a circuit, both chosen for the sign, after the same translation W. -/
def accessibleRoots {n d} (e : (Fin (n+2)→Bool)≃Fin (d+1)) (V Y W : unitary (Reg (n+2)))
    (B : ℝ) (s : ℕ) : Finset (Fin d→Bool) :=
  univ.filter fun x => ∃ u : PathShell n, ‖u‖ ≤ B ∧ ∃ C : TwoQubitCircuit (n+2),
    C.gateCount ≤ s ∧ ∃ z : ℂ, ‖z‖=1 ∧
    ‖Y.val*anchoredSpectralBooleanReflection e V x-
      z • (W.val*(unitaryEvolution (pathHamiltonian u) 1*C.eval.val))‖ ≤ 1/10

/-- One generator-net point and one gate-net point cover at most one
spectral sign, at total radius 1/10+1/4+1/4. -/
theorem circuit_root_fraction {n d} (e : (Fin (n+2)→Bool)≃Fin (d+1)) (V Y W : unitary (Reg (n+2)))
    (hn : 64 ≤ n+2) :
    let K := n+2
    let P := nearHilbertContinuousCircuitBudget K
    let Q := 2^K/64
    2^(7*Q)*(accessibleRoots e V Y W ((2:ℝ)^P) P).card ≤ 2^d := by
  intro K P Q
  obtain ⟨A,hnum,hcov⟩ := generator_net n (B:=(2:ℝ)^P) (by positivity)
  have hA : A.card ≤ 2^(24*Q) := by exact_mod_cast hnum.trans (generator_entropy n hn)
  let G := atMostQuarterCircuitNet K P
  let S := accessibleRoots e V Y W ((2:ℝ)^P) P
  let p (x : Fin d→Bool) := Y.val*anchoredSpectralBooleanReflection e V x
  let f (v : Reg K × unitary (Reg K)) := W.val*(v.1*v.2.val)
  let F := (A.product G).image f
  have hcap : S.card ≤ A.card*G.card := by
    by_contra! hsmall
    have hcard : F.card<Fintype.card S :=
      (card_image_le.trans_eq (card_product ..)).trans_lt (hsmall.trans_eq (Fintype.card_coe _).symm)
    obtain ⟨x,hfar⟩ := exists_projectively_far_from_small_net (fun y : S => p y.val) (Real.sqrt 2) (3/5)
      (fun hxy z hz => by
        dsimp only [p]
        rw [←Matrix.mul_smul,←Matrix.mul_sub,CStarRing.norm_mem_unitary_mul _ Y.property]
        exact spectral_reflection_sqrt_two_separation e V (fun h => hxy (Subtype.ext h)) z hz)
      (by rw [Real.lt_sqrt (by norm_num)]; norm_num) F hcard
    obtain ⟨u,hu,C,hC,z,hz,hfit⟩ := (mem_filter.mp x.property).2
    obtain ⟨X,hX,h₁⟩ := hcov u 1 (by simpa only [abs_one,one_mul] using hu)
    obtain ⟨Z,hZ,h₂⟩ := atMostQuarterCircuitNet_cover C hC
    let U := unitaryEvolution (pathHamiltonian u) 1
    have hU := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) 1
    have h₃ : ‖U*C.eval.val-X*Z.val‖ ≤ 1/2 := by
      have h := norm_sub_le_norm_sub_add_norm_sub (U*C.eval.val) (U*Z.val) (X*Z.val)
      rw [←Matrix.mul_sub,←Matrix.sub_mul,CStarRing.norm_mem_unitary_mul _ hU,
        CStarRing.norm_mul_mem_unitary _ Z.property] at h
      rw [dist_eq_norm] at h₂
      linarith only [h,h₁,h₂]
    have h₄ : ‖z • (W.val*(U*C.eval.val))-z • f (X,Z)‖ ≤ 1/2 := by
      simpa only [f,←smul_sub,←Matrix.mul_sub,norm_smul,hz,one_mul,
        CStarRing.norm_mem_unitary_mul _ W.property] using h₃
    have hXZ : (X,Z)∈A.product G := mem_product.mpr ⟨hX,hZ⟩
    have hh := hfar (f (X,Z)) (mem_image_of_mem f hXZ) z hz
    change ‖p x.val-z • (W.val*(U*C.eval.val))‖ ≤ 1/10 at hfit
    linarith only [hh,hfit,h₄,norm_sub_le_norm_sub_add_norm_sub (p x.val)
      (z • (W.val*(U*C.eval.val))) (z • f (X,Z))]
  calc
    _ ≤ 2^(7*Q)*(2^(24*Q)*G.card) := Nat.mul_le_mul_left _ (hcap.trans (Nat.mul_le_mul_right _ hA))
    _ = 2^(31*Q)*G.card := by rw [←Nat.mul_assoc,←pow_add,show 7*Q+24*Q=31*Q by omega]
    _ ≤ _ := nearHilbert_net_sign_fraction hn e

#print axioms circuit_root_fraction
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
