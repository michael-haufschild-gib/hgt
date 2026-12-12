import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Gap

/-! # Programmable phases at the original visit scale

The first column corresponds to an arbitrary common phase. The
other columns use only longitudinal onsite fields. A single odd
continuous choice works throughout the phase cube. -/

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

private def component (hq : q ≤ n+2) (w : Inputs q) (i : Fin (n+2)) (j : Fin q) :=
  if j.val=0 then (0:ℝ) else if site hq j=i then -w j else 0

def transmit (hq : q ≤ n+2) (w : Inputs q) : Inputs (n+2) :=
  fun i => ∑ j, component hq w i j

theorem transmit_odd (hq : q ≤ n+2) (w : Inputs q) :
    transmit hq (-w)= -transmit hq w := by
  funext i
  rw [transmit,Pi.neg_apply,transmit,←sum_neg_distrib]
  exact sum_congr rfl fun j _ => by unfold component; split_ifs <;> simp

theorem transmit_continuous (hq : q ≤ n+2) : Continuous (transmit hq) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  unfold component
  split_ifs <;> fun_prop

theorem transmit_bound (hq : q ≤ n+2) (hc : ((n+2:ℕ):ℝ)*capacity q ≤ R*toll q)
    {w : Inputs q} (hw : ∀ j, |w j| ≤ capacity q/toll q) :
    transmit hq w ∈ box (n+2) R := by
  have hp : 0 ≤ capacity q := by unfold capacity;positivity
  have he := div_nonneg hp (toll_pos q).le
  intro i
  apply (abs_sum_le_sum_abs ..).trans
  have h (j : Fin q) : |component hq w i j| ≤ capacity q/toll q := by
    unfold component
    split_ifs <;> simp only [abs_neg,abs_zero] <;> first | exact he | exact hw _
  apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (toll_pos _)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hp).trans hc

theorem transmit_eq (hq : q ≤ n+2) (x : Coeff n) (w : Inputs q) (i : Index n) :
    (∑ j, w j)+lineValue x (emit (transmit hq w)) i =
      ∑ j, response hq x i j*w j := by
  rw [reading]
  simp only [transmit,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (k : Fin (n+2)) (j : Fin q) =>
    component hq w k j*localValue x (.inl (k,2)) i),←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val=0
  · simp [component,hj,response]
  rw [sum_eq_single (site hq j)]
  · simp only [component,hj,if_false,if_true,response]
    ring
  · intro k _ hne
    simp [component,hne.symm]
  exact fun h => (h (mem_univ _)).elim

def controllable (q : ℕ) (x : Coeff n) (R : ℝ) :=
  ∃ f : Fin q → Index n, ∃ u : Inputs q → Inputs (n+2),
    Continuous u ∧ (∀ v, u (-v)= -u v) ∧
    (∀ v ∈ box q 2, u v ∈ box (n+2) R ∧
      ∃ c : ℝ, ∀ j, c+lineValue x (emit (u v)) (f j)=v j) ∧
    ∀ T : ℝ, 2^(n+2) ≤ T*R → ∀ t : ℝ, |t| ≤ 2*T →
      ∀ y : Coeff n, mass y ≤ R^2/T → ∀ j,
        phaseError (generator x).2.isHermitian.eigenvectorUnitary
          (generator (x+y)) t (f j) ≤ 1/R

theorem programmable (hc : ((n+2:ℕ):ℝ)*capacity q ≤ R*toll q)
    (hs : Selected hq x R) : controllable q x R := by
  obtain ⟨f,hdet,he⟩ := hs
  let M := rows (response hq x) f
  have hn : M.det ≠ 0 := abs_pos.mp ((toll_pos q).trans hdet)
  refine ⟨f,fun v => transmit hq (inverseAction M v),
    (transmit_continuous hq).comp (action_continuous _),
    fun v => by rw [action_odd,transmit_odd],?_,he⟩
  intro v hv
  have h := action_bound (M:=M) (fun i j => response_bound hq x (f i) j) (toll_pos q) hdet.le hv
  refine ⟨transmit_bound hq hc h,∑ j, inverseAction M v j,fun i => ?_⟩
  rw [transmit_eq]
  exact congrFun (action hn v) i

open private wave from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open _root_.RiemannGaussian.HermitianRankTrace

private theorem tilted (x : Coeff n) (u : Inputs (n+2)) (i : Index n) (T : ℝ) :
    diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
      (generator (paint x T u)).val i = energies x i+T⁻¹*lineValue x (emit u) i := by
  have h : energies x i=∑ l, x l*localValue x l i :=
    FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) i
  rw [diagonal_form,h,lineValue,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  simp only [paint_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

/-- The reference angle absorbs both the projective phase of the
fitting circuit and the constant column of the inverse. -/
private theorem phase_identity {a b c T t w : ℝ}
    (he : c+b=w) :
    turn c (t/T)*wave t (a+T⁻¹*b) = turn a t*turn w (t/T) := by
  rw [turn,wave,turn,turn,←Complex.exp_add,←Complex.exp_add,←he]
  congr 1
  push_cast
  ring

def measured (x y : Coeff n) (a : ℝ) (i : Index n) :=
  frame (generator x) (unitaryEvolution (generator y).val a) i i

def target (q : ℕ) (x : Coeff n) (R : ℝ) :=
  ∃ f : Fin q → Index n, ∃ u : Inputs q → Inputs (n+2),
    Continuous u ∧ (∀ v, u (-v)= -u v) ∧
    ∀ v ∈ box q 2, u v ∈ box (n+2) R ∧ ∀ T : ℝ, 2^(n+2) ≤ T*R →
      ∀ a : ℝ, |a| ≤ 2*T → ∃ z : ℂ, ‖z‖=1 ∧ ∀ j,
        ‖turn (energies x (f j)) a * turn (v j) (a/T) -
          z*measured x (paint x T (u v)) a (f j)‖ ≤ 1/R

theorem realize (hr : 2 ≤ R) (hk : ((n+2:ℕ):ℝ) ≤ R)
    (h : controllable q x R) : target q x R := by
  obtain ⟨f,u,hc,ho,hu,he⟩ := h
  refine ⟨f,u,hc,ho,?_⟩
  intro v hv
  obtain ⟨hb,c,hw⟩ := hu v hv
  refine ⟨hb,fun T hT a ha => ⟨turn c (a/T),unit_turn ..,?_⟩⟩
  have hR : 0 < R := by linarith only [hr]
  have ht : 0 < T := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hT) hR.le
  have hm : mass (T⁻¹ • emit (u v)) ≤ R^2/T := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),←mul_sum]
    rw [inv_mul_eq_div,sq]
    exact div_le_div_of_nonneg_right ((emit_mass hb).trans
      (mul_le_mul_of_nonneg_right hk hR.le)) ht.le
  intro j
  have hj := he T hT a ha _ hm j
  rw [←paint_eq,phaseError,tilted] at hj
  rw [←phase_identity (b:=lineValue x (emit (u v)) (f j)) (hw j),←mul_sub,norm_mul,unit_turn,one_mul,norm_sub_rev]
  exact hj

#print axioms transmit_eq
#print axioms programmable
#print axioms realize

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
