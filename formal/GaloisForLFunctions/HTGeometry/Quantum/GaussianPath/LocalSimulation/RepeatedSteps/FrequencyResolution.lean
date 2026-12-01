import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Frames

/-! # Frequency resolution of projective power tracking -/

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- One phase is free at each date in a repeated-step fit. -/
def fitsPower (Q : unitary (Mat I)) (p y : I → ℂ) (n : ℕ) (e : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖=1 ∧ ‖diagonal (fun l => p l^n)-z • inBasis Q (diagonal fun j => y j^n)‖≤e

private theorem conj_unit {z : ℂ} (hz : ‖z‖=1) : conj z=z⁻¹ := by
  simp [Complex.inv_def,Complex.normSq_eq_norm_sq,hz]

private theorem normalized {a b f g : ℂ} (ha : ‖a‖=1)
    (hg : ‖g‖=1) :
    conj (a*conj b)*(f*conj g)=(f/g)/(a/b) := by
  simp only [map_mul,Complex.conj_conj,conj_unit ha,conj_unit hg,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

private def weights (Q : unitary (Mat I)) (i r : I) (jk : I×I) : ℝ :=
  rowWeight Q i jk.1*rowWeight Q r jk.2

omit [Nonempty I] in
private theorem weight_pos (Q : unitary (Mat I)) (i r : I) (jk : I×I) : 0≤weights Q i r jk :=
  mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

omit [Nonempty I] in
private theorem weight_sum (Q : unitary (Mat I)) (i r : I) : ∑ jk, weights Q i r jk=1 := by
  simp only [weights,Fintype.sum_prod_type,←Finset.mul_sum,rowWeight,
    RHTower.sum_normSq_row_of_mem_unitary Q.2,mul_one]

private theorem floor_reading (Q : unitary (Mat I)) (p y : I → ℂ) (hp : ∀ i, ‖p i‖=1)
    (hy : ∀ j, ‖y j‖=1) (i r : I) (n : ℕ) {e : ℝ} (hf : fitsPower Q p y n e) :
    1-2*e≤∑ jk : I×I, weights Q i r jk*(((y jk.1/y jk.2)/(p i/p r))^n).re := by
  have hnorm (j k : I) := normalized (b:=p r) (f:=y j) (hp i) (hy k)
  simpa only [hnorm,weights] using frame_reading Q p y hp hy i r n hf

/-- If all circuit ratios miss one physical ratio by at least δ, the
entire record has length at most 2/((1−2e)δ) for errors below one half. -/
theorem finite_resolution (Q : unitary (Mat I)) (p y : I → ℂ) (hp : ∀ i, ‖p i‖=1)
    (hy : ∀ j, ‖y j‖=1) (i r : I) (N : ℕ) {e δ : ℝ} (hδ : 0<δ)
    (hf : ∀ n<N, fitsPower Q p y n e) (hsep : ∀ j k, δ≤‖y j/y k-p i/p r‖) :
    (N:ℝ)*(1-2*e)*δ≤2 := by
  let t := p i/p r
  have ht : ‖t‖=1 := by simp only [t,norm_div,hp,div_one]
  have hn : t≠0 := by intro he; simp [he] at ht
  apply resolution (fun jk : I×I => (y jk.1/y jk.2)/t) (fun jk => by simp only [norm_div,hy,ht,div_one])
    (weights Q i r) (weight_pos Q i r) (weight_sum Q i r) hδ _ (1-2*e) N
    (fun n hn => floor_reading Q p y hp hy i r n (hf n hn))
  intro jk
  rw [div_sub_one hn,norm_div,ht,div_one]
  exact hsep jk.1 jk.2

/-- The mass of exactly matching pairs is bounded from below for every
energy pair when the whole sequence is tracked at the fixed error. -/
theorem exact_mass (Q : unitary (Mat I)) (p y : I → ℂ) (hp : ∀ i, ‖p i‖=1)
    (hy : ∀ j, ‖y j‖=1) (i r : I) {e : ℝ} (hf : ∀ n, fitsPower Q p y n e) :
    1-2*e ≤ ∑ jk ∈ univ.filter (fun jk : I×I => y jk.1/y jk.2=p i/p r),
      rowWeight Q i jk.1*rowWeight Q r jk.2 := by
  let t := p i/p r
  have ht : ‖t‖=1 := by simp only [t,norm_div,hp,div_one]
  have hn : t≠0 := by intro he; simp [he] at ht
  have h := atom_floor (fun jk : I×I => (y jk.1/y jk.2)/t)
    (fun jk => by simp only [norm_div,hy,ht,div_one]) (weights Q i r) (weight_pos Q i r)
    (1-2*e) (fun n => floor_reading Q p y hp hy i r n (hf n))
  simpa only [div_eq_one_iff_eq hn,t,weights] using h

#print axioms finite_resolution
#print axioms exact_mass
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
