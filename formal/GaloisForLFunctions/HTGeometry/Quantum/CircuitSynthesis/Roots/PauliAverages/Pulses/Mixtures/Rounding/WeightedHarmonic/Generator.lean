import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.DiagonalReadings
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.Scalar

/-! # A single weighted harmonic for a localized mean of phased circuits -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
open private mean_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.UnitaryChannel
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K : ℕ} {X : Type*} [Fintype X] [Nonempty X]

def tracePhase (B : Reg K) := B.trace/(2:ℂ)^K
def pulseWeight (B : Reg K) : ℝ := 1/(4*(tracePhase B).re)
def phaseSlope (B : Reg K) : ℝ := (tracePhase B).im/(tracePhase B).re

/-- The scalar summand changes only the global phase of the synthesized evolution. -/
def centeredPulse (B : Reg K) := (2*pulseWeight B) • traceSkew B+
  ((phaseSlope B:ℂ)*Complex.I) • (1:Reg K)

def linearSkew (B : Reg K) := (1/2:ℝ) • (B-star B)

theorem pulse_factors (B : Reg K) (hB : ‖B-1‖≤2/3) :
    0<(tracePhase B).re ∧ |phaseSlope B|≤1 ∧ 0≤pulseWeight B ∧ pulseWeight B≤1 := by
  have hD : (0:ℝ)<(2:ℝ)^K := by positivity
  have hs : tracePhase B-1=(B-1).trace/(2:ℂ)^K := by
    simp only [tracePhase,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hn := _root_.RHTower.norm_trace_le_card_mul_l2OpNorm (B-1)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hn
  have ht : ‖tracePhase B-1‖≤2/3 := by
    rw [hs,norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ hD]
    exact hn.trans ((mul_le_mul_of_nonneg_left hB hD.le).trans_eq (mul_comm ..))
  obtain ⟨ha,hα,hw,hw'⟩ := trace_disk_weights _ ht
  exact ⟨(by norm_num : (0:ℝ)<1/3).trans_le ha,hα,hw,hw'⟩

theorem centeredPulse_mem (B : Reg K) : centeredPulse B∈skewAdjoint (Reg K) := by
  apply (skewAdjoint (Reg K)).add_mem (skewAdjoint.smul_mem _ (traceSkew_mem B))
  rw [skewAdjoint.mem_iff,star_smul,star_one,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,neg_smul]

theorem linearSkew_mem (B : Reg K) : linearSkew B∈skewAdjoint (Reg K) :=
  skewAdjoint.smul_mem _ (by rw [skewAdjoint.mem_iff,star_sub,star_star,neg_sub])

private theorem scalar_pulse (V : unitary (Reg K)) (i : Fin K → Bool) (B : Reg K)
    (ha : 0<(tracePhase B).re) :
    (columnReading V i (centeredPulse B)).im =
      (columnReading V i B).im+phaseSlope B*(1-(columnReading V i B).re) := by
  let τ := tracePhase B
  change (columnReading V i ((2*(1/(4*τ.re)):ℝ) • (conj τ • B-τ • star B)+
    ((phaseSlope B:ℂ)*Complex.I) • (1:Reg K))).im=_
  rw [←Complex.coe_smul,map_add,map_smul,map_sub,map_smul,map_smul,map_smul,columnReading_one,columnReading_star]
  simp only [smul_eq_mul,mul_one,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,
    zero_mul,mul_zero,mul_one,add_zero]
  rw [show phaseSlope B=τ.im/τ.re from rfl]
  have hpos : τ.re≠0 := ha.ne'
  field_simp [hpos]
  ring

private theorem scalar_linear (V : unitary (Reg K)) (i : Fin K → Bool) (B : Reg K) :
    (columnReading V i (linearSkew B)).im=(columnReading V i B).im := by
  rw [linearSkew,←Complex.coe_smul,map_smul,map_sub,columnReading_star,smul_eq_mul]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.conj_im,zero_mul,add_zero]
  ring

/-- The weighted mean differs from the target's linear skew part by at
most three halves of its mean operator error plus the quadratic anchor loss. -/
theorem weighted_generator (B : X → unitary (Reg K)) (hloc : ∀ x, ‖(B x).val-1‖≤2/3)
    (W : unitary (Reg K)) :
    ‖matrixMean (fun x => centeredPulse (B x).val)-linearSkew W.val‖≤
      ‖W.val-1‖^2/2+3/2*‖matrixMean (fun x => (B x).val)-W.val‖ := by
  let G := matrixMean (fun x => centeredPulse (B x).val)
  let M := matrixMean (fun x => (B x).val)
  have hG : G∈skewAdjoint (Reg K) := skewAdjoint.smul_mem _
    ((skewAdjoint (Reg K)).sum_mem (fun x _ => centeredPulse_mem _))
  apply norm_from_imaginary_readings _ ((skewAdjoint (Reg K)).sub_mem hG (linearSkew_mem _)) (by positivity)
  intro V i
  let f := columnReading V i
  let w : ℝ := (Fintype.card X:ℝ)⁻¹
  have hpos : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : (∑ _x : X, w)=1 := by simp [w,nsmul_eq_mul,hpos]
  have hfac x := pulse_factors (B x).val (hloc x)
  have hr (x) : (f (B x).val).re≤1 :=
    (Complex.re_le_norm _).trans ((columnReading_norm V i _).trans_eq (CStarRing.norm_coe_unitary _))
  have hh := weighted_reading (fun _ : X => w) (fun x => phaseSlope (B x).val)
    (fun x => f (B x).val) (f W.val) (fun _ => by dsimp [w]; positivity) hw (fun x => (hfac x).2.1) hr
  have hz : ‖(∑ x, (w:ℂ)*f (B x).val)-f W.val‖≤‖M-W.val‖ := by
    change ‖(∑ x, _)-columnReading V i W.val‖≤_
    rw [←columnReading_mean,←map_sub]
    exact columnReading_norm V i _
  have hread : (f G).im=∑ x, w*((f (B x).val).im+phaseSlope (B x).val*(1-(f (B x).val).re)) := by
    rw [show f G=∑ x, (w:ℂ)*f (centeredPulse (B x).val) from columnReading_mean V i _]
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact sum_congr rfl fun x _ => congrArg (w * ·) (scalar_pulse V i _ (hfac x).1)
  change |(f (G-linearSkew W.val)).im|≤_
  rw [map_sub,Complex.sub_im,hread,show (f (linearSkew W.val)).im=(f W.val).im from scalar_linear V i _]
  exact hh.trans (add_le_add (columnReading_deficit V W i) (mul_le_mul_of_nonneg_left hz (by norm_num)))

#print axioms weighted_generator
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
