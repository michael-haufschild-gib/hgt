import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Trits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Dual
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Interpolation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal

/-! # Realizing independent trits on the physical path

Use the dual fields on the retained levels to synthesize an arbitrary
point of the sign cube. The same field map works on all its edges. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}

def full (n : ℕ) := Function.Embedding.refl (Fin (n+2))

def emit (u : Inputs (n+2)) : Coeff n :=
  fun l => ∑ i, if l=axisIndex (full n) i then u i else 0

def paint (x : Coeff n) (T : ℝ) (u : Inputs (n+2)) :=
  displaced (full n) x (T⁻¹ • u)

theorem emit_smul (u : Inputs (n+2)) (r : ℝ) :
    emit (r • u) = r • emit u := by
  funext l
  simp only [emit,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem paint_eq (x : Coeff n) (T : ℝ) (u : Inputs (n+2)) :
    paint x T u = x+T⁻¹ • emit u := by
  change x+emit (T⁻¹ • u) = _
  rw [emit_smul]

theorem emit_mass {u : Inputs (n+2)} {A : ℝ} (hu : u ∈ box (n+2) A) :
    mass (emit u) ≤ (n+2:ℕ)*A := by
  have hh (l : PathLabel n) : |emit u l| ≤ ∑ i, |if l=axisIndex (full n) i then u i else 0| :=
    abs_sum_le_sum_abs ..
  apply (sum_le_sum (fun l _ => hh l)).trans
  rw [sum_comm]
  have he (i) : (∑ l, |if l=axisIndex (full n) i then u i else 0|) = |u i| := by
    simp [apply_ite abs]
  simp_rw [he]
  exact (sum_le_sum (fun i _ => hu i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem reading (x : Coeff n) (u : Inputs (n+2)) (i : Index n) :
    lineValue x (emit u) i = ∑ j, u j*localValue x (.inl (j,2)) i := by
  simp only [lineValue,emit,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (axisIndex (full n) j),if_pos rfl]
  · rfl
  · intro k _ hk
    rw [if_neg hk,zero_mul]
  exact fun h => (h (mem_univ _)).elim

def write (g : Kept S → Inputs K) (w : Kept S → ℝ) : Inputs K :=
  fun i => ∑ j, w j * g j i

theorem write_neg (g : Kept S → Inputs K) (w : Kept S → ℝ) :
    write g (-w) = -write g w := by
  funext i
  simp [write]

theorem continuous_write (g : Kept S → Inputs K) : Continuous (write g) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul continuous_const

theorem write_cost (h : 1 ≤ K) : (K:ℝ)*(2*(Orbit.r K^8)⁻¹) ≤ Orbit.horizon K := by
  have h₀ := Orbit.r_pos K
  have hK : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  apply (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 2*(Orbit.r K^8)⁻¹)).trans
  rw [Orbit.horizon,Orbit.r,div_pow,one_pow,one_div,inv_inv,←pow_mul,←pow_succ',←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold Orbit.rate; omega)

theorem fields {x : Coeff n} {f : Labels n} {S : Finset (Fin (n+2))}
    (h : Controls (sites (WithLp.toLp 2 x) f) S (Orbit.r (n+2)^8)) :
    ∃ g : Kept S → Inputs (n+2), ∀ w : Kept S → ℝ,
      (∀ j, |w j| ≤ 2) →
      write g w ∈ box (n+2) (Orbit.horizon (n+2)) ∧
      ∀ j : Kept S, lineValue x (emit (write g w)) (f j.val) = w j := by
  let K := n+2
  let M : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun i j => localValue x (.inl (i,2)) (f j)
  let c := Orbit.r K^8
  have hc : 0 < c := pow_pos (Orbit.r_pos K) 8
  choose g hg hr using dual M hc h
  refine ⟨g,fun w hw => ⟨fun i => ?_,fun j => ?_⟩⟩
  · apply (abs_sum_le_sum_abs ..).trans
    have hb (j : Kept S) : |w j*g j i| ≤ 2*c⁻¹ := by
      rw [abs_mul]
      exact mul_le_mul (hw j) (hg j i) (abs_nonneg _) two_pos.le
    apply (sum_le_sum (fun j _ => hb j)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,kept_size]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)).trans
      (write_cost (by omega))
  rw [reading]
  change ∑ i, write g w i * M i j.val = _
  simp_rw [write,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,hr]
  simp

#print axioms fields

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
