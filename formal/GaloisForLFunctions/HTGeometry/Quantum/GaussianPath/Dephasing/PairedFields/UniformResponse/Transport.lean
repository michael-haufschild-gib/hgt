import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Dephasing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw

/-! # Local resolution of close levels

The total change of the diagonal expectations over an arbitrary
family of pairs is controlled by the sum of their energy distances.
The off-diagonal bound sums over all close transitions at once. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
noncomputable section
open Repulsion
variable {n : ℕ}
open private can_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Spread

def velocity (x y : Coeff n) (i : Index n) := (perturbation x y i i).re

def distanceSum {I : Type*} [Fintype I] (S : I → Finset I) (v : I → ℝ) :=
  ∑ i, ∑ j ∈ S i, |v i-v j|

private theorem lower {I : Type*} [Fintype I] (S : I → Finset I)
    (E M : I → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    2*b*distanceSum S M - 2*distanceSum S E ≤
      spread (fun i => E i+b*M i)+spread (fun i => E i-b*M i)-2*spread E := by
  let p (i) := E i+b*M i
  let q (i) := E i-b*M i
  let w (i j) := |p i-p j|+|q i-q j|-2*|E i-E j|
  have hn (i j) : 0 ≤ w i j := by
    have h := abs_add_le (p i-p j) (q i-q j)
    rw [show (p i-p j)+(q i-q j)=2*(E i-E j) by unfold p q; ring,abs_mul,
      abs_of_pos two_pos] at h
    exact sub_nonneg.mpr h
  have hl (i j) : 2*b*|M i-M j|-2*|E i-E j| ≤ w i j := by
    apply sub_le_sub _ le_rfl
    have h := abs_sub (p i-p j) (q i-q j)
    rw [show (p i-p j)-(q i-q j)=2*b*(M i-M j) by unfold p q; ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*b)] at h
    exact h
  simp only [distanceSum,spread,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  apply (sum_le_sum (s:=S i) (fun j _ => hl i j)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hn i j

theorem velocity_form (x y : Coeff n) (i : Index n) :
    velocity x y i = ∑ l, y l*localValue x l i := diagonal_form x y i

private theorem displace (x y : Coeff n) (b : ℝ) :
    spread (fun i => energies x i+b*velocity x y i) ≤ variation (x+b • y) := by
  let U := (generator x).2.isHermitian.eigenvectorUnitary
  apply le_trans _ (can_test U (generator (x+b • y)))
  apply le_of_eq
  congr 1
  funext i
  have he : energies x i = ∑ l, x l*localValue x l i :=
    FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) i
  rw [he,velocity_form,show diagonalEnergy U (generator (x+b • y)).val i = _ from
    diagonal_form x (x+b • y) i,Finset.mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun l _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

private theorem quadratic {a u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    (h : ∀ b : ℝ, 0 ≤ b → 2*b*u-2*v ≤ a*b^2) : u^2 ≤ 2*a*v := by
  have hs := h (u/a) (div_nonneg hu ha.le)
  field_simp at hs
  linarith only [hs]

theorem transport (x : Coeff n)
    (h : ∀ y : Coeff n, rise variation x y ≤ rate n*mass y^2)
    (S : Index n → Finset (Index n)) (y : Coeff n) :
    distanceSum S (velocity x y)^2 ≤ 2*(rate n*mass y^2)*distanceSum S (energies x) := by
  have hm : 0 ≤ mass y := sum_nonneg fun _ _ => abs_nonneg _
  rcases hm.eq_or_lt with he|hp
  · have hy : y=0 := by
      funext l
      have hle : |y l| ≤ mass y := single_le_sum (fun i _ => abs_nonneg (y i)) (mem_univ l)
      exact abs_eq_zero.mp (le_antisymm (hle.trans he.ge) (abs_nonneg _))
    subst y
    simp [distanceSum,velocity_form,mass]
  apply quadratic (mul_pos (rate_pos n) (by positivity))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  intro b hb
  have hu := h (b • y)
  have he : mass (b • y) = b*mass y := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hb,mul_sum]
  rw [he,rise] at hu
  have hq := displace x y (-b)
  simp only [neg_mul,←sub_eq_add_neg,neg_smul] at hq
  apply (lower S (energies x) (velocity x y) hb).trans
  change _ + _ - 2*variation x ≤ _
  apply (sub_le_sub (add_le_add (displace x y b) hq) le_rfl).trans
  exact hu.trans_eq (by ring)

/-- All off-diagonal transitions in a frequency band. -/
def band (x : Coeff n) (δ : ℝ) (i : Index n) :=
  univ.filter fun j => i ≠ j ∧ |energies x i-energies x j| ≤ δ

theorem band_cost (x : Coeff n) (h : Function.Injective (energies x))
    {δ : ℝ} (hd : 0 ≤ δ) :
    2*(∑ i, ∑ j ∈ band x δ i, strength x i j) ≤ δ*weighted x := by
  let E := energies x
  have hentry (i j) (hj : j ∈ band x δ i) :
      2*strength x i j ≤ δ*(penalty E i j*strength x i j) := by
    obtain ⟨hne,hgap⟩ := (mem_filter.mp hj).2
    have hp : 0 < |E i-E j| := abs_pos.mpr (sub_ne_zero.mpr (h.ne hne))
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (strength_nonneg x i j)
    exact ((div_le_iff₀' hp).mp (penalty_min E i j)).trans
      (mul_le_mul_of_nonneg_right hgap (penalty_nonneg E i j))
  simp only [weighted,mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply (sum_le_sum (hentry i)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    mul_nonneg hd (mul_nonneg (penalty_nonneg E i j) (strength_nonneg x i j))

/-- One pair is an admissible transport plan. -/
theorem one_pair (x : Coeff n) (h : ∀ y : Coeff n, rise variation x y ≤ rate n*mass y^2)
    (y : Coeff n) (i j : Index n) :
    (velocity x y i-velocity x y j)^2 ≤
      2*(rate n*mass y^2)*|energies x i-energies x j| := by
  let S (k : Index n) : Finset (Index n) := if k=i then {j} else ∅
  have he (v : Index n → ℝ) : distanceSum S v = |v i-v j| := by
    rw [distanceSum,sum_eq_single i]
    · simp [S]
    · intro k _ hk
      simp [S,hk]
    · simp
  simpa only [he,sq_abs] using transport x h S y

theorem gaussian_resolution :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let x := draw n ω
      (∀ (y : Coeff n) (S : Index n → Finset (Index n)),
        distanceSum S (velocity x y)^2 ≤ 2*(rate n*mass y^2)*distanceSum S (energies x)) ∧
      (∀ (δ : ℝ), 0 ≤ δ →
        2*(∑ i, ∑ j ∈ band x δ i, strength x i j) ≤ δ*cap n) := by
  filter_upwards [gaussian_spread,gaussian_weighted,gaussian_path_all_prefixes_maximally_projective]
    with ω hw hx hi
  filter_upwards [hw,hx,eventually_ge_atTop 1] with n hn hcap hpos
  have hs : Function.Injective (energies (draw n ω)) := by
    cases n with
    | zero => omega
    | succ k => exact (hi k).injective
  refine ⟨fun y S => transport _ hn S y,fun δ hd => ?_⟩
  exact (band_cost _ hs hd).trans (mul_le_mul_of_nonneg_left hcap.le hd)

#print axioms transport
#print axioms gaussian_resolution

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
