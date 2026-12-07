import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NonFolding.CouplingRecovery
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.FitProbability
import GaloisForLFunctions.HTGeometry.GaussianDeterminantTubeUpperBound
import GaloisForLFunctions.HTGeometry.GaussianBoxMass

/-!
# The couplings fitting one target at a short date fill an ℓ¹ ball of radius 1/t

Let d = 12K-9 be the number of couplings of the chain on K sites, fix a box
|x_l| ≤ b of couplings, a radius p with 32K² ≤ 2^p and a date t > 0 with
10584(2p+3)bt ≤ 1. For any matrix V and any ρ with 2ρ² < 1, the couplings of
the box whose evolution at the date t lies within ρ of V up to a phase form
a set of ℓ¹ diameter at most

  D = 378π²(2p+3) / ((1-2ρ²)t),

because two such evolutions are within 2ρ of each other up to a phase and
the family of evolutions does not fold. Hence:

* the fit set has Lebesgue volume at most (2D)^d/d!, the volume of an ℓ¹
  ball of radius D; in the other direction the fit set of an evolution
  contains the ℓ¹ ball of radius ρ/t, of volume (2ρ/t)^d/d!;
* its Gaussian mass is at most (2D/√(2π))^d/d! ≤ (3D/d)^d;
* for the Gaussian chain, the evolution at the date t fits one of N
  prescribed matrices with probability at most 2d·exp(-b²/2) + N(3D/d)^d;
* a family of matrices fitting every chain of the box has at least
  d!(b/D)^d members.
-/

open Matrix Finset Real MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.NonFolding
open UntouchedSites UntouchedSites.ErrorLaw
noncomputable section
variable {n : ℕ}

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- Couplings in the box of side b whose evolution at the date t lies within
ρ of the matrix V up to a phase. -/
def fitSet (n : ℕ) (b t ρ : ℝ) (V : SpinMatrix (Fin (n+2))) : Set (PathLabel n → ℝ) :=
  {x | (∀ l, |x l| ≤ b) ∧ ∃ z : ℂ, ‖z‖=1 ∧ ‖chainEvolution x t-z • V‖ ≤ ρ}

/-- Closed ℓ¹ ball of couplings. -/
def l1Ball (x₀ : PathLabel n → ℝ) (D : ℝ) : Set (PathLabel n → ℝ) :=
  {x | ∑ l, |x l-x₀ l| ≤ D}

/-- Radius of the ℓ¹ ball holding a fit set at the date t. -/
def fitRadius (p : ℕ) (t ρ : ℝ) : ℝ := 378*π^2*(2*(p:ℝ)+3)/((1-2*ρ^2)*t)

theorem fitRadius_nonneg (p : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 2*ρ^2 < 1) :
    0 ≤ fitRadius p t ρ := by
  have hpos : 0 < (1-2*ρ^2)*t := mul_pos (by linarith) ht
  unfold fitRadius
  positivity

section Geometry
variable {b t ρ : ℝ} (p : ℕ) {V : SpinMatrix (Fin (n+2))}

/-- Two chains of the box fitting the same matrix have evolutions within 2ρ
of each other up to a phase, hence couplings close in ℓ¹. -/
theorem fitSet_l1 (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 ≤ t) (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1)
    (hρ : 2*ρ^2 ≤ 1) {x x' : PathLabel n → ℝ} (hx : x ∈ fitSet n b t ρ V)
    (hx' : x' ∈ fitSet n b t ρ V) :
    (1-2*ρ^2)*t*∑ l, |x' l-x l| ≤ 378*π^2*(2*(p:ℝ)+3) := by
  obtain ⟨hb,z,hz,hfit⟩ := hx
  obtain ⟨hb',z',hz',hfit'⟩ := hx'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz
    exact zero_ne_one hz
  have hw : ‖z'*z⁻¹‖=1 := by rw [norm_mul,norm_inv,hz,hz',inv_one,mul_one]
  have hsplit : chainEvolution x' t-(z'*z⁻¹) • chainEvolution x t =
      (chainEvolution x' t-z' • V)-(z'*z⁻¹) • (chainEvolution x t-z • V) := by
    rw [smul_sub,smul_smul,mul_assoc,inv_mul_cancel₀ hz0,mul_one]
    abel
  have hnorm : ‖chainEvolution x' t-(z'*z⁻¹) • chainEvolution x t‖ ≤ 2*ρ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,hw,one_mul]
    linarith
  have hsq : ‖chainEvolution x' t-(z'*z⁻¹) • chainEvolution x t‖^2 ≤ 2*(1-(1-2*ρ^2)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  exact coupling_l1_of_evolution_fit (WithLp.toLp 2 x) (WithLp.toLp 2 x') p hb hb' hp ht hbt
    (z'*z⁻¹) hw (by linarith) hsq

/-- The fit set lies in the ℓ¹ ball of radius 378π²(2p+3)/((1-2ρ²)t) around
any of its points. -/
theorem fitSet_subset_l1Ball (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t)
    (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) {x₀ : PathLabel n → ℝ}
    (hx₀ : x₀ ∈ fitSet n b t ρ V) : fitSet n b t ρ V ⊆ l1Ball x₀ (fitRadius p t ρ) := by
  intro x hx
  have h := fitSet_l1 p hp ht.le hbt hρ.le hx₀ hx
  have hpos : 0 < (1-2*ρ^2)*t := mul_pos (by linarith) ht
  change ∑ l, |x l-x₀ l| ≤ fitRadius p t ρ
  unfold fitRadius
  rw [le_div_iff₀ hpos]
  linarith

end Geometry

section Volume

/-- Lebesgue volume of an ℓ¹ ball of couplings: (2D)^d/d!. -/
theorem volume_l1Ball (x₀ : PathLabel n → ℝ) (D : ℝ) :
    volume (l1Ball x₀ D) = ENNReal.ofReal D^Fintype.card (PathLabel n)*
      ENNReal.ofReal (2^Fintype.card (PathLabel n)/(Fintype.card (PathLabel n)).factorial) := by
  haveI : Nonempty (PathLabel n) := ⟨Sum.inl (0,0)⟩
  have h0 : l1Ball x₀ D =
      (fun x => x+(-x₀)) ⁻¹' {y : PathLabel n → ℝ | (∑ l, |y l|^(1:ℝ))^(1/(1:ℝ)) ≤ D} := by
    ext x
    simp only [l1Ball,Set.mem_setOf_eq,Set.mem_preimage,←sub_eq_add_neg,Pi.sub_apply,
      Real.rpow_one,div_one]
  rw [h0,measure_preimage_add_right,MeasureTheory.volume_sum_rpow_le (PathLabel n) le_rfl D]
  rw [show (1:ℝ)/1+1=2 by norm_num,Real.Gamma_two,mul_one,div_one,Real.Gamma_nat_eq_factorial]

/-- Lebesgue volume of the box of side b: (2b)^d. -/
theorem volume_box (b : ℝ) :
    volume {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b} =
      ENNReal.ofReal (2*b)^Fintype.card (PathLabel n) := by
  have h0 : {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}=Set.Icc (fun _ => -b) (fun _ => b) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_Icc,Pi.le_def,abs_le,forall_and]
  rw [h0,Real.volume_Icc_pi]
  simp [two_mul]

variable {b t ρ : ℝ} (p : ℕ)

/-- **Volume of a fit set.** The couplings of the box fitting one matrix at
a short date have at most the volume of an ℓ¹ ball of radius
378π²(2p+3)/((1-2ρ²)t). -/
theorem volume_fitSet_le (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t)
    (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) (V : SpinMatrix (Fin (n+2))) :
    volume (fitSet n b t ρ V) ≤ ENNReal.ofReal (fitRadius p t ρ)^Fintype.card (PathLabel n)*
      ENNReal.ofReal (2^Fintype.card (PathLabel n)/(Fintype.card (PathLabel n)).factorial) := by
  rcases Set.eq_empty_or_nonempty (fitSet n b t ρ V) with h | ⟨x₀,hx₀⟩
  · rw [h,measure_empty]
    exact zero_le
  · exact (measure_mono (fitSet_subset_l1Ball p hp ht hbt hρ hx₀)).trans (volume_l1Ball x₀ _).le

/-- The evolution moves by at most |t| times the ℓ¹ distance of the couplings. -/
theorem norm_chainEvolution_sub_le (x x₀ : PathLabel n → ℝ) (t : ℝ) :
    ‖chainEvolution x t-chainEvolution x₀ t‖ ≤ |t| * ∑ l, |x l-x₀ l| := by
  unfold chainEvolution
  refine (norm_unitaryEvolution_sub_le _ _ (isSelfAdjoint_pathHamiltonian _)
    (isSelfAdjoint_pathHamiltonian _) t).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  change ‖((x l:ℝ):ℂ) • finitePauliMatrix (pathWord l)-
    ((x₀ l:ℝ):ℂ) • finitePauliMatrix (pathWord l)‖ ≤ |x l-x₀ l|
  rw [←sub_smul,←Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    norm_finitePauliMatrix,mul_one]

/-- In the other direction the fit set of an evolution contains the ℓ¹ ball
of radius ρ/t, so the volume bound is sharp up to the factor
(378π²(2p+3)/(ρ(1-2ρ²)))^d. -/
theorem le_volume_evolution_ball (x₀ : PathLabel n → ℝ) (ht : 0 < t) :
    ENNReal.ofReal (ρ/t)^Fintype.card (PathLabel n)*
      ENNReal.ofReal (2^Fintype.card (PathLabel n)/(Fintype.card (PathLabel n)).factorial) ≤
      volume {x : PathLabel n → ℝ | ‖chainEvolution x t-chainEvolution x₀ t‖ ≤ ρ} := by
  rw [←volume_l1Ball x₀]
  refine measure_mono fun x hx => ?_
  have h := norm_chainEvolution_sub_le x x₀ t
  rw [abs_of_pos ht] at h
  have hx' : ∑ l, |x l-x₀ l| ≤ ρ/t := hx
  rw [le_div_iff₀ ht] at hx'
  exact h.trans ((mul_comm _ _).trans_le hx')

/-- **Covering number of one date.** A family of matrices fitting, at a
short date, every chain of the box of side b has at least d!(b/D)^d members,
D = 378π²(2p+3)/((1-2ρ²)t). -/
theorem box_cover_card_ge (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t) (hb : 0 ≤ b)
    (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) {J : Type*} [Fintype J]
    (V : J → SpinMatrix (Fin (n+2)))
    (hcover : ∀ x : PathLabel n → ℝ, (∀ l, |x l| ≤ b) →
      ∃ j, ∃ z : ℂ, ‖z‖=1 ∧ ‖chainEvolution x t-z • V j‖ ≤ ρ) :
    b^Fintype.card (PathLabel n)*(Fintype.card (PathLabel n)).factorial ≤
      Fintype.card J*fitRadius p t ρ^Fintype.card (PathLabel n) := by
  have hD := fitRadius_nonneg p ht hρ
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d=Fintype.card (PathLabel n) := ⟨_,rfl⟩
  have hsub : {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b} ⊆ ⋃ j, fitSet n b t ρ (V j) := by
    intro x hx
    obtain ⟨j,hj⟩ := hcover x hx
    exact Set.mem_iUnion.mpr ⟨j,show (∀ l, |x l| ≤ b) ∧
      ∃ z : ℂ, ‖z‖=1 ∧ ‖chainEvolution x t-z • V j‖ ≤ ρ from ⟨hx,hj⟩⟩
  have h1 : ENNReal.ofReal (2*b)^d ≤ (Fintype.card J:ℝ≥0∞)*
      (ENNReal.ofReal (fitRadius p t ρ)^d*ENNReal.ofReal (2^d/d.factorial)) := by
    rw [hd,←volume_box b]
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (sum_le_sum fun j _ => volume_fitSet_le p hp ht hbt hρ (V j)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hne : (Fintype.card J:ℝ≥0∞)*
      (ENNReal.ofReal (fitRadius p t ρ)^d*ENNReal.ofReal (2^d/d.factorial)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have h2 := ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal (by positivity),mul_pow] at h2
  have hfac : (0:ℝ) < d.factorial := by positivity
  have h3 : (2:ℝ)^d*(b^d*d.factorial) ≤ 2^d*(Fintype.card J*fitRadius p t ρ^d) := by
    calc (2:ℝ)^d*(b^d*d.factorial)=2^d*b^d*d.factorial := by ring
      _ ≤ Fintype.card J*(fitRadius p t ρ^d*(2^d/d.factorial))*d.factorial :=
        mul_le_mul_of_nonneg_right h2 hfac.le
      _ = 2^d*(Fintype.card J*fitRadius p t ρ^d) := by
        field_simp
  rw [←hd]
  exact le_of_mul_le_mul_left h3 (by positivity)

end Volume

section Gaussian
variable {b t ρ : ℝ} (p : ℕ)

/-- **Gaussian mass of a fit set.** Independent standard Gaussian couplings
lie in the fit set of one matrix with probability at most
(2D/√(2π))^d/d!. -/
theorem coupling_fitSet_le (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t)
    (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) (V : SpinMatrix (Fin (n+2))) :
    (couplingLaw n).real (fitSet n b t ρ V) ≤
      (2*fitRadius p t ρ*gaussianDensityPeak)^Fintype.card (PathLabel n)/
        (Fintype.card (PathLabel n)).factorial := by
  have hD := fitRadius_nonneg p ht hρ
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d=Fintype.card (PathLabel n) := ⟨_,rfl⟩
  have h2 : couplingLaw n (fitSet n b t ρ V) ≤ ENNReal.ofReal gaussianDensityPeak^d*
      (ENNReal.ofReal (fitRadius p t ρ)^d*ENNReal.ofReal (2^d/d.factorial)) := by
    refine (pi_gaussian_le_densityPeak_pow_smul_volume (PathLabel n) _).trans ?_
    rw [Measure.smul_apply,smul_eq_mul,hd]
    exact mul_le_mul_right (volume_fitSet_le p hp ht hbt hρ V) _
  have hne : ENNReal.ofReal gaussianDensityPeak^d*
      (ENNReal.ofReal (fitRadius p t ρ)^d*ENNReal.ofReal (2^d/d.factorial)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have h3 := ENNReal.toReal_mono hne h2
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal gaussianDensityPeak_pos.le,ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal (by positivity)] at h3
  rw [←hd]
  calc (couplingLaw n).real (fitSet n b t ρ V)
      ≤ gaussianDensityPeak^d*(fitRadius p t ρ^d*(2^d/d.factorial)) := h3
    _ = (2*fitRadius p t ρ*gaussianDensityPeak)^d/d.factorial := by
      rw [mul_pow,mul_pow]
      ring

/-- Independent standard Gaussian couplings leave the box of side b with
probability at most 2d·exp(-b²/2). -/
theorem coupling_box_compl_le (hb : 0 ≤ b) :
    (couplingLaw n).real {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ ≤
      2*Fintype.card (PathLabel n)*Real.exp (-b^2/2) := by
  have hsub : {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ ⊆ ⋃ l, {x | b ≤ |x l|} := by
    intro x hx
    rw [Set.mem_compl_iff,Set.mem_setOf_eq] at hx
    push Not at hx
    obtain ⟨l,hl⟩ := hx
    exact Set.mem_iUnion.mpr ⟨l,hl.le⟩
  calc (couplingLaw n).real {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ
      ≤ (couplingLaw n).real (⋃ l, {x : PathLabel n → ℝ | b ≤ |x l|}) := measureReal_mono hsub
    _ ≤ ∑ l, (couplingLaw n).real {x : PathLabel n → ℝ | b ≤ |x l|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : PathLabel n, 2*Real.exp (-b^2/2) := sum_le_sum fun l _ =>
      measureReal_abs_ge_le_of_standardGaussian (X := fun x : PathLabel n → ℝ => x l)
        (measurable_pi_apply l).aemeasurable
        (measurePreserving_eval (μ := fun _ : PathLabel n => gaussianReal 0 1) l).map_eq hb
    _ = 2*Fintype.card (PathLabel n)*Real.exp (-b^2/2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      ring

/-- The law of the couplings of a prefix dominates every preimage. -/
theorem real_preimage_prefixCoupling_le (S : Set (PathLabel n → ℝ)) :
    pathPauliDisorderLaw.real (prefixCoupling n ⁻¹' S) ≤ (couplingLaw n).real S := by
  have hmp := AccuracyScales.TenthPlateau.measurePreserving_pathDisorder_labels n
  have h := Measure.le_map_apply (μ := pathPauliDisorderLaw) hmp.measurable.aemeasurable S
  rw [hmp.map_eq] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- The mass of an ℓ¹ ball in the form (3D/d)^d. -/
theorem ball_mass_le_pow {D : ℝ} (hD : 0 ≤ D) {d : ℕ} (hd : 0 < d) :
    (2*D*gaussianDensityPeak)^d/d.factorial ≤ (3*D/d)^d := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hc0 := gaussianDensityPeak_pos
  have hc : gaussianDensityPeak ≤ 1/2 := by
    unfold gaussianDensityPeak
    rw [one_div]
    exact inv_anti₀ (by norm_num)
      ((Real.le_sqrt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_three]))
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hfac := Real.pow_div_factorial_le_exp (d:ℝ) hdR.le d
  have hexp : Real.exp (d:ℝ)=Real.exp 1^d := by rw [←Real.exp_nat_mul,mul_one]
  calc (2*D*gaussianDensityPeak)^d/d.factorial
      = (2*D*gaussianDensityPeak/d)^d*((d:ℝ)^d/d.factorial) := by
        rw [←mul_div_assoc,←mul_pow,div_mul_cancel₀ _ hdR.ne']
    _ ≤ (2*D*gaussianDensityPeak/d)^d*Real.exp 1^d := by
        rw [←hexp]
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (2*D*gaussianDensityPeak/d*Real.exp 1)^d := (mul_pow _ _ _).symm
    _ ≤ (3*D/d)^d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hdR]
        have h1 : D*Real.exp 1*gaussianDensityPeak ≤ D*Real.exp 1*(1/2) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hD (Real.exp_pos 1).le)
        have h2 : D*Real.exp 1 ≤ D*3 := mul_le_mul_of_nonneg_left he hD
        linarith

/-- **Fit probability at a short date.** On the Gaussian chain with K = n+2
sites and d couplings, for 32K² ≤ 2^p, a box side b ≥ 0 and a date t > 0
with 10584(2p+3)bt ≤ 1: the evolution at the date t lies within ρ, up to a
phase, of one of N prescribed matrices with probability at most
2d·exp(-b²/2) + N(2D/√(2π))^d/d!, D = 378π²(2p+3)/((1-2ρ²)t). -/
theorem gaussian_short_date_fit_probability (n : ℕ) (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t)
    (hb : 0 ≤ b) (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) {J : Type*} [Fintype J]
    (V : J → SpinMatrix (Fin (n+2))) :
    pathPauliDisorderLaw.real {ω | ∃ j, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V j‖ ≤ ρ} ≤
      2*Fintype.card (PathLabel n)*Real.exp (-b^2/2)+
        Fintype.card J*((2*fitRadius p t ρ*gaussianDensityPeak)^Fintype.card (PathLabel n)/
          (Fintype.card (PathLabel n)).factorial) := by
  have hsub : {ω | ∃ j, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V j‖ ≤ ρ} ⊆
      prefixCoupling n ⁻¹' ({x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ ∪
        ⋃ j, fitSet n b t ρ (V j)) := by
    rintro ω ⟨j,z,hz,hfit⟩
    by_cases hbox : ∀ l, |prefixCoupling n ω l| ≤ b
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,show (∀ l, |prefixCoupling n ω l| ≤ b) ∧
        ∃ z : ℂ, ‖z‖=1 ∧ ‖chainEvolution (prefixCoupling n ω) t-z • V j‖ ≤ ρ from
          ⟨hbox,z,hz,hfit⟩⟩)
    · exact Or.inl hbox
  calc pathPauliDisorderLaw.real {ω | ∃ j, ∃ z : ℂ, ‖z‖=1 ∧
        ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V j‖ ≤ ρ}
      ≤ pathPauliDisorderLaw.real (prefixCoupling n ⁻¹'
          ({x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ ∪ ⋃ j, fitSet n b t ρ (V j))) :=
        measureReal_mono hsub
    _ ≤ (couplingLaw n).real ({x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ ∪
          ⋃ j, fitSet n b t ρ (V j)) := real_preimage_prefixCoupling_le _
    _ ≤ (couplingLaw n).real {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ+
          (couplingLaw n).real (⋃ j, fitSet n b t ρ (V j)) := measureReal_union_le _ _
    _ ≤ (couplingLaw n).real {x : PathLabel n → ℝ | ∀ l, |x l| ≤ b}ᶜ+
          ∑ j, (couplingLaw n).real (fitSet n b t ρ (V j)) :=
        add_le_add le_rfl (measureReal_iUnion_fintype_le _)
    _ ≤ 2*Fintype.card (PathLabel n)*Real.exp (-b^2/2)+
          Fintype.card J*((2*fitRadius p t ρ*gaussianDensityPeak)^Fintype.card (PathLabel n)/
            (Fintype.card (PathLabel n)).factorial) := by
        refine add_le_add (coupling_box_compl_le hb) ?_
        refine (sum_le_sum fun j _ => coupling_fitSet_le p hp ht hbt hρ (V j)).trans_eq ?_
        rw [sum_const,card_univ,nsmul_eq_mul]

/-- The fit probability in closed form: 2d·exp(-b²/2) + N(3D/d)^d. -/
theorem gaussian_short_date_fit_probability_pow (n : ℕ) (hp : 32*(n+2)^2 ≤ 2^p) (ht : 0 < t)
    (hb : 0 ≤ b) (hbt : 10584*(2*(p:ℝ)+3)*b*t ≤ 1) (hρ : 2*ρ^2 < 1) {J : Type*} [Fintype J]
    (V : J → SpinMatrix (Fin (n+2))) :
    pathPauliDisorderLaw.real {ω | ∃ j, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V j‖ ≤ ρ} ≤
      2*Fintype.card (PathLabel n)*Real.exp (-b^2/2)+
        Fintype.card J*(3*fitRadius p t ρ/Fintype.card (PathLabel n))^
          Fintype.card (PathLabel n) := by
  haveI : Nonempty (PathLabel n) := ⟨Sum.inl (0,0)⟩
  refine (gaussian_short_date_fit_probability p n hp ht hb hbt hρ V).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (ball_mass_le_pow (fitRadius_nonneg p ht hρ) Fintype.card_pos) (Nat.cast_nonneg _))

end Gaussian

end

end GaloisForLFunctions.HTGeometry.NonFolding

#print axioms GaloisForLFunctions.HTGeometry.NonFolding.box_cover_card_ge
#print axioms GaloisForLFunctions.HTGeometry.NonFolding.le_volume_evolution_ball
#print axioms GaloisForLFunctions.HTGeometry.NonFolding.gaussian_short_date_fit_probability_pow
