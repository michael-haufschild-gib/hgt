import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Fields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Windows

/-! # A common phase reference for the two observations

Sample the first circuit at a discretized lag from the second.
In the frame of the central Hamiltonian, each sampled diagonal
gives the corresponding trit up to the unknown phase of the
second observation. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
open private turn_lipschitz from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal

def late (K : ℕ) : ℝ := 2^(780040*K)
def band (T a : ℝ) := |a-T| ≤ T/100
def room (K : ℕ) := box K (Orbit.horizon K)
def half (K : ℕ) : ℝ := (Orbit.width K:ℝ)/2

def Fit (x : Coeff n) (s : ℕ) (a : ℝ) :=
  HasProjectiveCircuitApproximation (n+2) (1/10) s (unitaryEvolution (generator x).val a)

theorem late_pos {T : ℝ} (h : late K ≤ T) : 0 < T :=
  (show 0 < late K by unfold late; positivity).trans_le h

theorem band_bounds {T a : ℝ} (h : band T a) : T/2 ≤ a ∧ a ≤ 2*T := by
  have h₀ := abs_nonneg (a-T)
  unfold band at h
  have h₁ := abs_le.mp h
  constructor <;> linarith only [h₀,h₁.1,h₁.2]

theorem band_price {T a : ℝ} (hk : 1 ≤ K) (hT : late K ≤ T) (h : band T a) :
    ((2:ℝ)^K)^20*(1*(2*Orbit.horizon K)^2) ≤ a := by
  apply le_trans _ (band_bounds h).1
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ hT
  rw [Orbit.horizon,one_mul,←pow_succ',←pow_mul,←pow_mul,←pow_add,←pow_succ,late]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem opposite {u : Inputs K} (hu : u ∈ room K) : -u ∈ room K := by
  intro j
  rw [Pi.neg_apply,abs_neg]
  exact hu j

abbrev Datum (K : ℕ) (F : Finset ℂ) :=
  (↥F) × (↥(atMostQuarterCircuitNet K (budget K)))

def value (x : Coeff n) {F : Finset ℂ} (a : ℝ) (p : Datum (n+2) F) (i : Index n) :=
  center x a p.1.val p.2.val i

private theorem refocus (x : Coeff n) {F : Finset ℂ} (p : Datum (n+2) F)
    (i : Index n) (b l : ℝ) :
    turn (energies x i) b * value x (b+l) p i = value x l p i := by
  have hn : turn (energies x i) b ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_turn]; norm_num)
  unfold value center
  rw [turn_add,mul_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

private theorem phase_scale (x : Coeff n) (f : Labels n) (u : Inputs (n+2))
    (j : Fin (n+2)) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    turn (predicted x (r⁻¹ • emit u) 0 1 f j) (z*r) =
      turn (lineValue x (emit u) (f j)) z := by
  have he : predicted x (r⁻¹ • emit u) 0 1 f j =
      r⁻¹ * lineValue x (emit u) (f j) := by
    rw [predicted,zero_mul,zero_add,one_mul,lineValue,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,mul_assoc];rfl
  rw [he,turn,turn]
  congr 3
  push_cast
  field_simp

theorem record {x : Coeff n} {F : Finset ℂ} (f : Labels n) (hF : hasNet F)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) {T a b l : ℝ}
    (hT : late (n+2) ≤ T) (ha : band T a)
    (hv : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    {u : Inputs (n+2)} (hu : u ∈ room (n+2))
    (hf : Fit (paint x T u) (budget (n+2)) a) :
    ∃ p : Datum (n+2) F, ∀ j, ∀ w : ℝ, |w| ≤ 2 → lineValue x (emit u) (f j) = w →
      ‖turn (energies x (f j)) b * turn w 1-value x l p (f j)‖ ≤ 21/50 := by
  let K := n+2
  let r := Orbit.horizon K
  let y : Coeff n := r⁻¹ • emit u
  let z := a/T*r
  have hp : 0 < r := Orbit.horizon_pos K
  have hp' := late_pos hT
  have h₁ : 0 < a := (half_pos hp').trans_le (band_bounds ha).1
  have h₂ : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hy : mass y ≤ ((2:ℝ)^K)^2 := by
    have hK : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
    have h := emit_mass hu
    simp only [y,mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),←mul_sum]
    apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le).trans
    rw [mul_comm (_:ℝ) (Orbit.horizon _),inv_mul_cancel_left₀ hp.ne']
    exact hK.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  have hz : z ∈ Set.Icc (0:ℝ) (2*r) :=
    ⟨mul_nonneg (div_nonneg h₁.le hp'.le) hp.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp').mpr (band_bounds ha).2) hp.le⟩
  have he : shiftField x y a z = paint x T u := by
    unfold y
    rw [shiftField,paint_eq,smul_smul]
    congr 2
    unfold z
    field_simp
  let v := b+l-a
  have ha' := approximation x y hr hy (le_refl (1:ℝ)) (by linarith only [h₂] : 1 ≤ 2*r)
    (band_price (by omega) hT ha) hz (by norm_num : |(0:ℝ)|+|0| ≤ 1)
  have hfit : a+0*z+0 ∈ visitSet (generator (shiftField x y a z)) (budget K) (1/10) := by
    rw [zero_mul,add_zero,add_zero,he]
    exact hf
  obtain ⟨c,W,h⟩ := sample x y f hx (by rwa [sub_zero] : |v-0| ≤ _) ha' hfit F hF
  let p : Datum K F := (c,W)
  refine ⟨p,fun j w hw hval => ?_⟩
  let i := f j
  have h' : ‖turn (predicted x y 0 1 f j) z-value x (a+v) p i‖ ≤ 2/5 := h j
  unfold z y at h'
  rw [show a+v=b+l by unfold v; ring,phase_scale x f u j hp (a/T),hval] at h'
  have hv' : |1-a/T| ≤ 1/100 := by
    rw [abs_sub_comm,div_sub_one hp'.ne',abs_div,abs_of_pos hp',div_le_iff₀ hp']
    exact (show |a-T| ≤ T/100 from ha).trans_eq (by ring)
  have hl := (turn_lipschitz w 1 (a/T)).trans (mul_le_mul hv' hw (abs_nonneg _) (by norm_num))
  rw [←refocus x p i b l,←mul_sub,norm_mul,unit_turn,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hl h').trans (by norm_num))

#print axioms record

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
