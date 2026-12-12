import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Controls

/-! # Reading the selected phases against a circuit net

Two fits at nearby dates give two circuit labels and one lag.
A trit at a stationary coordinate is determined by these labels
even though both absolute dates and both global phases are free. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}
open SharpOccupation
open private energy_bound turn_lipschitz remove_phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal
variable {K s : ℕ} {a b l : ℝ} {F : Finset ℂ}

abbrev Report (K s : ℕ) (F : Finset ℂ) :=
  (↥F) × ↥(atMostQuarterCircuitNet K s)

def compareAt (x : Coeff n) (p : Report (n+2) s F) (i : Index n) (a : ℝ) :=
  center x a p.1.val p.2.val i

private theorem adjust (x : Coeff n) (p : Report (n+2) s F)
    (i : Index n) (b l : ℝ) :
    turn (energies x i) b * compareAt x p i (b+l) = compareAt x p i l := by
  have hn : turn (energies x i) b ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_turn]; norm_num)
  unfold compareAt center
  rw [turn_add,mul_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- The scalar is chosen only after the displacement and time are
known. Normalize it before paying the scalar net. -/
private theorem net_fit {y : Coeff n} (hf : Fit y s a) (hF : hasNet F) {z : ℂ} (hz : ‖z‖=1) :
    ∃ p : Report (n+2) s F, ‖z • unitaryEvolution (generator y).val a-
      p.1.val • p.2.val.val‖ ≤ 29/80 := by
  obtain ⟨d,hd,C,hC,he⟩ := hf
  obtain ⟨W,hW,hn⟩ := atMostQuarterCircuitNet_cover C hC
  obtain ⟨c,hc,hclose⟩ := hF (z*d) (by rw [norm_mul,hz,hd,one_mul])
  let A := unitaryEvolution (generator y).val a
  have ha : ‖z • A-(z*d) • C.eval.val‖ ≤ 1/10 := by
    rw [←smul_smul,←smul_sub,norm_smul,hz,one_mul]
    exact he
  have hb : ‖(z*d) • C.eval.val-(z*d) • W.val‖ ≤ 1/4 := by
    rw [←smul_sub,norm_smul,norm_mul,hz,hd,one_mul,one_mul]
    simpa only [dist_eq_norm] using hn
  have hw : ‖(z*d) • W.val-c • W.val‖ ≤ 1/80 := by
    rw [←sub_smul,norm_smul,CStarRing.norm_of_mem_unitary W.2,mul_one]
    exact hclose
  refine ⟨(⟨c,hc⟩,⟨W,hW⟩),?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((z*d) • C.eval.val) _).trans
  apply le_trans (add_le_add ha ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hw)))
  norm_num

private theorem sample_row {y : Coeff n} {p : Report (n+2) s F} {z : ℂ}
    (h : ‖z • unitaryEvolution (generator y).val a-p.1.val • p.2.val.val‖ ≤ 29/80)
    (x : Coeff n) (i : Index n) :
    let V := (generator x).2.isHermitian.eigenvectorUnitary
    ‖z*measured x y a i-p.1.val*(V⁻¹*p.2.val*V).val i i‖ ≤ 29/80 := by
  intro V
  let U := unitaryEvolution (generator y).val a
  let W := p.2.val.val
  have hh : ‖V.valᴴ*(z • U-p.1.val • W)*V.val‖ ≤ 29/80 := by
    rw [CStarRing.norm_mul_mem_unitary _ V.2,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)]
    exact h
  have h' := (norm_entry_le_l2_opNorm _ i i).trans hh
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_smul,sub_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply] at h'
  exact h'

private theorem observe_row {i : Index n} {a b l w : ℝ} (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (ht : 0 < T) (ha : Antipodes.band T a)
    (hl : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2)) (hw : |w| ≤ 2)
    {p : Report (n+2) s F}
    (h : let V := (generator x).2.isHermitian.eigenvectorUnitary
      ‖turn (energies x i) a*turn w (a/T)-p.1.val*(V⁻¹*p.2.val*V).val i i‖ ≤ 3/8) :
    ‖turn (energies x i) b * turn w 1-compareAt x p i l‖ ≤ 21/50 := by
  have he : ‖turn (energies x i) (b+l)-turn (energies x i) a‖ ≤ 1/40 := by
    apply (turn_lipschitz ..).trans
    apply (mul_le_mul hl ((energy_bound x i).trans hx) (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have h' : ‖turn w (a/T)-compareAt x p i (b+l)‖ ≤ 2/5 :=
    remove_phase _ _ _ _ (unit_turn ..) (unit_turn ..) he h
  have hv : |1-a/T| ≤ 1/100 := by
    rw [abs_sub_comm,div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (show |a-T| ≤ T/100 from ha).trans_eq (by ring)
  have hh := (turn_lipschitz w 1 (a/T)).trans (mul_le_mul hv hw (abs_nonneg _) (by norm_num))
  rw [←adjust x p i b l,←mul_sub,norm_mul,unit_turn,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh h').trans (by norm_num))

theorem snapshot (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 80 ≤ R) (ht : 0 < T) (ha : Antipodes.band T a)
    (hl : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    {y : Coeff n} (hf : Fit y s a) {v : Inputs q} (hv : v ∈ box q 2)
    {f : Fin q → Index n}
    (hm : ∃ z : ℂ, ‖z‖=1 ∧ ∀ j,
      ‖turn (energies x (f j)) a * turn (v j) (a/T) - z*measured x y a (f j)‖ ≤ 1/R) :
    ∃ p : Report (n+2) s F, ∀ j,
      ‖turn (energies x (f j)) b * turn (v j) 1-compareAt x p (f j) l‖ ≤ 21/50 := by
  obtain ⟨z,hz,h⟩ := hm
  obtain ⟨p,hp⟩ := net_fit hf hF hz
  refine ⟨p,fun j => observe_row hx ht ha hl (hv j) ?_⟩
  have hh := sample_row (p:=p) (z:=z) (y:=y) (a:=a) hp x (f j)
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h j) hh).trans _)
  have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 80) hr
  linarith only [h']

#print axioms snapshot

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
