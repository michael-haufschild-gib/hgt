import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Radius
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.LevelCurves.Fields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Windings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.ThreeGateCost

/-! # Longitudinal displacements at the physical Hamiltonian

Only the d indicated onsite fields change. The sorted energies
are continuous on the entire displacement cube, including all
multiple eigenvalues. -/

open _root_.Matrix Finset
open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}

def axisIndex (j : Fin d ↪ Fin (n+2)) (i : Fin d) := pathCoeffEquiv n (hidden j i)
def displaced (j : Fin d ↪ Fin (n+2)) (x : Coeff n) (u : Inputs d) : Coeff n :=
  fun l => x l + ∑ i, if l=axisIndex j i then u i else 0

theorem displaced_zero (j : Fin d ↪ Fin (n+2)) (x : Coeff n) : displaced j x 0 = x := by
  funext l
  simp [displaced]

theorem continuous_displaced (j : Fin d ↪ Fin (n+2)) (x : Coeff n) :
    Continuous (displaced j x) := by
  apply continuous_pi
  intro l
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  by_cases h : l=axisIndex j i
  · simp only [if_pos h]
    exact continuous_apply _
  simp only [if_neg h]
  exact continuous_const

theorem displaced_mass (j : Fin d ↪ Fin (n+2)) (x : Coeff n)
    {u : Inputs d} (hu : u ∈ box d (radius (n+2) d)) :
    mass (displaced j x u) ≤ mass x+d := by
  classical
  have h (l : PathLabel n) : |displaced j x u l| ≤
      |x l| + ∑ i, |if l=axisIndex j i then u i else 0| :=
    (abs_add_le ..).trans (add_le_add le_rfl (abs_sum_le_sum_abs ..))
  apply (sum_le_sum (fun l _ => h l)).trans
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ)
    (f:=fun (l : PathLabel n) (i : Fin d) => |if l=axisIndex j i then u i else 0|)]
  apply add_le_add le_rfl
  have hg (i : Fin d) : (∑ l, |if l=axisIndex j i then u i else 0|) = |u i| := by
    simp [apply_ite abs]
  simp_rw [hg]
  exact (sum_le_sum (fun i _ => (hu i).trans (radius_le (by omega)))).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one])

def matrixOf (x : Coeff n) : Mat (2^(n+2)) :=
  spectralEnsembleMatrix (chainPauliFin (n+2)) (fun i => x (pathCoeffEquiv n i))
def letters (j : Fin d ↪ Fin (n+2)) (i : Fin d) := chainPauliFin (n+2) (hidden j i)

theorem affine_matrix (j : Fin d ↪ Fin (n+2)) (x : Coeff n) (u : Inputs d) :
    matrixOf (displaced j x u) = affine (matrixOf x) (letters j) u := by
  classical
  simp only [matrixOf,displaced,axisIndex,spectralEnsembleMatrix,affine,
    Equiv.apply_eq_iff_eq,Complex.ofReal_add,Complex.ofReal_sum,add_smul,sum_smul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (hidden j i)]
  · simp [letters]
  · intro k _ hk
    simp [hk]
  exact fun h => (h (mem_univ _)).elim

theorem letter_norm (K : ℕ) (l : Coordinates K) : ‖chainPauliFin K l‖ = 1 := by
  have hh := (chainPauliFin_isHermitian K l).eq
  have hs : chainPauliFin K l * chainPauliFin K l = 1 := by
    rw [chainPauliFin,reindex_qubitConfigFin_mul,finitePauliMatrix_mul_self]
    ext i j
    simp [Matrix.reindex_apply,Matrix.one_apply]
  apply CStarRing.norm_of_mem_unitary
  change (chainPauliFin K l)ᴴ * chainPauliFin K l = 1 ∧
    chainPauliFin K l * (chainPauliFin K l)ᴴ = 1
  rw [hh,hs]
  exact ⟨rfl,rfl⟩

theorem matrix_bound (x : Coeff n) : ‖matrixOf x‖ ≤ mass x := by
  unfold matrixOf spectralEnsembleMatrix
  apply (norm_sum_le ..).trans
  simp only [norm_smul,letter_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (Equiv.sum_comp (pathCoeffEquiv n) (fun l => |x l|)).le

theorem matrix_floor (j : Fin d ↪ Fin (n+2)) (x : Coeff n)
    (h : ample j (fun i => x (pathCoeffEquiv n i))) :
    cutoff (n+2) d ≤ |(slope (matrixOf x) (matrixOf x) (letters j)).det| := by
  apply floor_slope (isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian _) _)
    (fun _ => chainPauliFin_isHermitian ..)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

theorem average_level (d : ℕ) (x : Coeff n) :
    profile d (level x) = average d (matrixOf x) := by
  let h := WithLp.toLp 2 x
  have he : Matrix.reindex (qubitConfigFin (n+2)) (qubitConfigFin (n+2)) (pathHamiltonian h) =
      matrixOf x := reindex_pathHamiltonian h
  have he' : profile d (level x) = profile d (energies x) := by
    funext i
    simp only [profile,Fintype.expect_eq_sum_div_card,level,ranked,Function.comp_apply,
      Place,Fintype.card_fin]
    exact congrArg (fun v : ℝ => v/(Fintype.card (Index n):ℝ))
      (Equiv.sum_comp (numbering (energies x)) (fun l => energies x l ^ (2*i.val+1+1)))
  rw [he']
  funext i
  change profile d (isSelfAdjoint_pathHamiltonian h).isHermitian.eigenvalues i = _
  rw [profile,Fintype.expect_eq_sum_div_card,sum_pow_eigenvalues_eq_trace_pow_re',
    average,observable,←he,trace_pow_reindex]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

#print axioms affine_matrix
#print axioms matrix_floor
#print axioms average_level

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda

/-! ## Simultaneous prescribed phases with a continuous physical clock

No common upper bound on the clock is specified. The selected
energies and the field displacement can depend on every phase. -/

open Set MeasureTheory Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
noncomputable section
open MomentVolume
variable {d q : ℕ} {ρ : ℝ}
open scoped Matrix.Norms.L2Operator
variable {D : ℕ} {B : ℝ}
open Dephasing.PairedFields Repulsion UniformResponse OrderedResponse FiniteDates Exponential
open SharpOccupation
variable {n : ℕ}
open SpectralGapMass.PhysicalTimes ClockSpectrum
open _root_.RHTower.PrimeCirclePeriodization hiding phase

def threshold (K d : ℕ) := (K:ℝ)^(1+80*(d+1)^2)
def cube (K d : ℕ) := box d (radius K d)

theorem valid_scale {K : ℕ} (hK : 8 ≤ K) {t : ℝ} (ht : threshold K d ≤ t) :
    0 < t ∧ 2*Real.pi/t ∈ Ioc (0:ℝ) ((radius K d)^2) := by
  have hk : 8 ≤ (K:ℝ) := by exact_mod_cast hK
  have h₀ : 0 < (K:ℝ) := by linarith
  have h : 0 < t := lt_of_lt_of_le (by unfold threshold; positivity) ht
  refine ⟨h,div_pos Real.two_pi_pos h,?_⟩
  unfold radius
  rw [inv_pow,←pow_mul,div_le_iff₀ h,le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ ht
  rw [threshold,show 1+80*(d+1)^2 = 40*(d+1)^2*2+1 by omega,pow_succ]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_four,hk]) (by positivity)

theorem bound_mass (hK : 8 ≤ n+2) (j : Fin d ↪ Fin (n+2)) (x : Coeff n)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) {u : Inputs d} (hu : u ∈ cube (n+2) d) :
    mass (displaced j x u) ≤ ((n+2:ℕ):ℝ)^3-1 := by
  let K : ℝ := (n+2:ℕ)
  have h : 8 ≤ K := by unfold K; exact_mod_cast hK
  have h' : d ≤ n+2 := by simpa using Fintype.card_le_of_injective j j.injective
  have hd : (d:ℝ) ≤ K := by unfold K; exact_mod_cast h'
  apply (displaced_mass j x hu).trans
  change mass x ≤ K^2 at hx
  change mass x+d ≤ K^3-1
  nlinarith only [h,hx,hd,mul_le_mul_of_nonneg_right h (sq_nonneg K)]

def phase (x : Coeff n) (t : ℝ) (l : Index n) :=
  expTurns (physicalTurns (WithLp.toLp 2 x) t l)

private theorem hit_phase (x : Coeff n) {t a : ℝ} (_ht : 0 < t)
    (h : Hit (-a) (fun i => level x i/(2*Real.pi/t))) :
    ∃ i, phase x t i = expTurns a := by
  obtain ⟨i,m,hm⟩ := h
  let j := numbering (energies x) i
  refine ⟨j,?_⟩
  change energies x j/(2*Real.pi/t) - -a = (m:ℝ) at hm
  rw [div_div_eq_mul_div,sub_neg_eq_add] at hm
  have he : -(t*energies x j) = 2*Real.pi*a+((-m:ℤ):ℝ)*(2*Real.pi) := by
    have hh := (div_eq_iff Real.two_pi_pos.ne').mp (eq_sub_of_add_eq hm)
    rw [Int.cast_neg]
    linarith only [hh]
  rw [phase,physicalTurns,expTurns_turns,fourier_phase,expTurns]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-m,?_⟩
  have he' := congrArg Complex.ofReal he
  simp only [energies,generator] at he'
  push_cast at he' ⊢
  linear_combination Complex.I * he'

theorem interpolate {L J : Type} [Fintype L] [Fintype J]
    {j : Fin d ↪ Fin (n+2)} (hK : 8 ≤ n+2)
    {x : Coeff n} (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (ha : ample j (fun i => x (pathCoeffEquiv n i)))
    {t : J → Inputs d → ℝ} (ht : ∀ i, ContinuousOn (t i) (cube (n+2) d))
    (hl : ∀ i, ∀ u ∈ cube (n+2) d, threshold (n+2) d ≤ t i u)
    (a : L → ℝ) (c : L → J) (hq : Fintype.card L+Fintype.card J < d) :
    ∃ u ∈ cube (n+2) d, ∀ l, ∃ i, phase (displaced j x u) (t (c l) u) i=expTurns (a l) := by
  let K := n+2
  let B := (K:ℝ)^3
  let s u p := 2*Real.pi/t p u
  let E (u : Inputs d) := level (displaced j x u)
  let z (u : Inputs d) (p : J) (i : Rank n) := E u i / s u p
  have hv (u) (hu : u ∈ cube K d) (p) := valid_scale hK (hl p u hu)
  have hs (p) : ContinuousOn (fun u => s u p) (cube K d) :=
    continuousOn_const.div (ht p) (fun u hu => (hv u hu p).1.ne')
  have hp (u) (hu : u ∈ cube K d) (p) : s u p ∈ Ioc (0:ℝ) 1 :=
    ⟨(hv u hu p).2.1,(hv u hu p).2.2.trans (pow_le_one₀
      (radius_pos (by omega)).le (radius_le (by omega)))⟩
  have hz (p) : ContinuousOn (fun u => z u p) (cube K d) := by
    apply continuousOn_pi.mpr
    intro i
    exact ((continuous_apply i).comp ((LevelCurves.level_continuous n).comp
      (continuous_displaced j x))).continuousOn.div (hs p) (fun u hu => (hp u hu p).1.ne')
  have hval (u) (hu : u ∈ cube K d) (p i) : s u p*z u p i = E u i :=
    mul_div_cancel₀ _ (hp u hu p).1.ne'
  have hb (u) (hu : u ∈ cube K d) (i) : |E u i| ≤ B-1 := by
    dsimp only [E]
    rw [level_eq]
    exact (shift_le _ _ _).trans (bound_mass hK _ _ hx hu)
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hB : 1 ≤ B := one_le_pow₀ hk
  let H := matrixOf x
  let Z := letters j
  have hh : ‖H‖ ≤ B := (matrix_bound _).trans
    (hx.trans (pow_le_pow_right₀ hk (by decide)))
  have hZ (i) : ‖Z i‖ ≤ 1 := (letter_norm _ _).le
  have hd : d ≤ K := by simpa using Fintype.card_le_of_injective j j.injective
  let F := invert (slope H H Z) (average d H)
  have he (u) (hu : u ∈ cube K d) (y : Inputs d)
      (hy : ∀ i, |y i-profile d (E u) i| ≤ (2*d:ℕ)*B^(2*d)*(radius K d)^2) :
      ∀ i, |F y i-u i| ≤ radius K d/2 := by
    have hu' : ‖affine H Z u‖ ≤ B := by
      rw [show affine H Z u = _ from (affine_matrix j x u).symm]
      exact (matrix_bound _).trans ((bound_mass hK j x hx hu).trans (sub_le_self _ zero_le_one))
    apply identify (by omega) hd (by omega) hh hZ (matrix_floor j x ha) hu hu'
    simp only [E,average_level,affine_matrix] at hy
    exact hy
  obtain ⟨u,hu,h⟩ := simultaneous (s:=s) (z:=z) (E:=E)
    (fun l => -a l) c (radius_pos (by omega)) hq hz hs hB hb hval hp
    (fun u hu p => (hv u hu p).2.2) F (smooth_invert _ _) he
  exact ⟨u,hu,fun l => hit_phase _ (hv u hu (c l)).1 (h l)⟩

def Universal (j : Fin d ↪ Fin (n+2)) (x : Coeff n) : Prop :=
  ∀ {L J : Type} [Fintype L] [Fintype J] (t : J → Inputs d → ℝ),
    (∀ p, ContinuousOn (t p) (cube (n+2) d)) →
    (∀ p, ∀ u ∈ cube (n+2) d, threshold (n+2) d ≤ t p u) →
    ∀ (a : L → ℝ) (c : L → J), Fintype.card L+Fintype.card J < d →
      ∃ u ∈ cube (n+2) d, ∀ l, ∃ i, phase (displaced j x u) (t (c l) u) i=expTurns (a l)

/-- On one Gaussian chain the simultaneous interpolation holds
for every continuous late clock, even one chosen after the draw. -/
theorem gaussian_interpolation (j : ∀ k, Mask (k+1)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ d : Orders (k+1), 16 ≤ d.val → Universal (j k d) (draw (k+1) ω) := by
  let p : ∀ k, Menu (k+1) := fun _ _ _ _ _ => 0
  have h (k d) : Admissible (j k d) (p k d) :=
    fun _ _ => ⟨measurable_const,fun _ _ _ => rfl⟩
  filter_upwards [gaussian_lists j p h,Retimed.light] with ω ha hm
  filter_upwards [ha,hm,eventually_ge_atTop 8] with k hk hx _ d hd
  have hi : ample (j k d) (numbered (k+1) ω) :=
    not_not.mp fun h' => hk d hd (Or.inl h')
  intro L J _ _ t ht hl a c hq
  exact interpolate (j:=j k d) (by omega) hx hi ht hl a c hq

#print axioms gaussian_interpolation

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.PhaseMiranda
