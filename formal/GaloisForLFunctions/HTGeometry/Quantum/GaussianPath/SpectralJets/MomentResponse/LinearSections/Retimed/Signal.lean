import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Approximation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Conditional
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Tubes

/-! # Reading one perturbed date against a fixed circuit net

A grid in the clock offset costs only the unperturbed energy bound.
The selected slope, phase center and circuit net remain fixed as the
longitudinal field moves. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open SharpOccupation Repulsion UniformResponse
open private phase_lipschitz from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.PhaseStability

private theorem energy_bound (x : Coeff n) (i : Index n) : |energies x i| ≤ mass x := by
  have he : energies x i = lineValue x x i :=
    FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) i
  rw [he]
  exact lineValue_bound _ _ _

private theorem turn_lipschitz (e u v : ℝ) :
    ‖turn e u-turn e v‖ ≤ |u-v| *|e| := by
  have h := phase_lipschitz e u v
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_comm (e:ℂ),mul_comm (e:ℂ),
    mul_comm |e|] at h
  exact h

private theorem angular (x y : Coeff n) (t a u z : ℝ) (f : Labels n) (j : Fin (n+2)) :
    affinePhase x y t a u z (f j) =
      turn (energies x (f j)) (t+u) * turn (predicted x y a 1 f j) z := by
  have he : predicted x y a 1 f j = a*energies x (f j)+lineValue x y (f j) := by
    rw [predicted,one_mul]
    rfl
  rw [he,affinePhase,turn,turn,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem in_frame (x y : Coeff n) (t a u z : ℝ)
    (W : unitaryGroup (Index n) ℂ) (c : ℂ)
    (h : ‖affineUnitary x y t a u z-c • W.val‖ ≤ 3/8) :
    let V := (generator x).2.isHermitian.eigenvectorUnitary
    ∀ i, ‖affinePhase x y t a u z i-c*(V⁻¹*W*V).val i i‖ ≤ 3/8 := by
  intro V i
  let f := affinePhase x y t a u z
  let B := V⁻¹*W*V
  have hBW : V.val * B.val * star V.val = W.val := by
    have he : V*B*V⁻¹ = W := by unfold B; group
    exact congrArg Subtype.val he
  have hd : ‖diagonal f-c • B.val‖ ≤ 3/8 := by
    rw [←l2_opNorm_unitary_conj_eq V.2,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,hBW]
    exact h
  have hh := (norm_entry_le_l2_opNorm _ i i).trans hd
  rw [Matrix.sub_apply,diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] at hh
  exact hh

def center (x : Coeff n) (w : ℝ) (c : ℂ) (W : unitaryGroup (Index n) ℂ) (i : Index n) :=
  let V := (generator x).2.isHermitian.eigenvectorUnitary
  (turn (energies x i) w)⁻¹ * (c*(V⁻¹*W*V).val i i)

private theorem remove_phase (v w p q : ℂ) (hv : ‖v‖ = 1) (hp : ‖p‖ = 1)
    (h : ‖v-w‖ ≤ 1/40) (h' : ‖w*p-q‖ ≤ 3/8) : ‖p-v⁻¹*q‖ ≤ 2/5 := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  rw [←one_mul ‖p-v⁻¹*q‖,←hv,←norm_mul,mul_sub,←mul_assoc, mul_inv_cancel₀ hn,one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w*p) _).trans
  rw [←sub_mul,norm_mul,hp,mul_one]
  exact (add_le_add h h').trans (by norm_num)

private theorem observe (x y : Coeff n) (f : Labels n)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    {t a u v z : ℝ} (hv : |v-u| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    (W : unitaryGroup (Index n) ℂ) (c : ℂ)
    (h : ‖affineUnitary x y t a u z-c • W.val‖ ≤ 3/8) (j : Fin (n+2)) :
    ‖turn (predicted x y a 1 f j) z-center x (t+v) c W (f j)‖ ≤ 2/5 := by
  have hh := in_frame x y t a u z W c h (f j)
  rw [angular] at hh
  apply remove_phase _ _ _ _ _ _ _ hh
  · simp [turn,Complex.norm_exp]
  · simp [turn,Complex.norm_exp]
  · apply (turn_lipschitz ..).trans
    rw [show t+v-(t+u)=v-u by ring]
    apply (mul_le_mul hv ((energy_bound x _).trans hx) (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)

def hasNet (F : Finset ℂ) := ∀ z : ℂ, ‖z‖=1 → ∃ c ∈ F, ‖z-c‖ ≤ 1/80

theorem sample (x y : Coeff n) (f : Labels n)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    {t a u v z : ℝ} (hv : |v-u| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    (ha : ‖unitaryEvolution (generator (shiftField x y t z)).val (t+a*z+u) -
      affineUnitary x y t a u z‖ ≤ 1/80)
    {s : ℕ} (h : t+a*z+u ∈ visitSet (generator (shiftField x y t z)) s (1/10))
    (F : Finset ℂ) (hF : hasNet F) :
    ∃ (c : F) (W : atMostQuarterCircuitNet (n+2) s), ∀ j,
      ‖turn (predicted x y a 1 f j) z-center x (t+v) c.val W.val (f j)‖ ≤ 2/5 := by
  obtain ⟨d,hd,C,hC,he⟩ := h
  obtain ⟨W,hW,hn⟩ := atMostQuarterCircuitNet_cover C hC
  obtain ⟨c,hc,hclose⟩ := hF d hd
  refine ⟨⟨c,hc⟩,⟨W,hW⟩,observe x y f hx hv W c ?_⟩
  have hb : ‖d • C.eval.val-d • W.val‖ ≤ 1/4 := by
    rw [←smul_sub,norm_smul,hd,one_mul]
    simpa only [dist_eq_norm] using hn
  have hw : ‖d • W.val-c • W.val‖ ≤ 1/80 := by
    rw [←sub_smul,norm_smul,CStarRing.norm_of_mem_unitary W.2,mul_one]
    exact hclose
  rw [norm_sub_rev] at ha
  apply (norm_sub_le_norm_sub_add_norm_sub _ (d • C.eval.val) _).trans
  apply le_trans (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha he))
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hw)))
  norm_num

#print axioms sample

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
