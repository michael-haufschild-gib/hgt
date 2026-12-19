import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Inversion
import GaloisForLFunctions.HTGeometry.ResolvedRecurrenceRelationCompletenessLaw

/-!
# What every scalar survival moment determines

All spectra are arbitrary finite real tables. Positive normalized populations
through order N recover the number of balanced zero-detuning signings at
each absolute profile of variation at most 2N. For all orders the remaining
ambiguity is exactly a single coordinate reflection on the relation lattice.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Filter Topology Scalar

variable {X : Type*} [Fintype X]

/-- Detuning as an additive map of signed populations. -/
def observable (E : X → ℝ) : (X → ℤ) →+ ℝ where
  toFun z := finiteTorusCharacterDetuning z E
  map_zero' := by simp [finiteTorusCharacterDetuning]
  map_add' x y := by
    simp only [finiteTorusCharacterDetuning,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem accepts (E : X → ℝ) (z : X → ℤ) :
    Accept (observable E) z ↔ z ∈ projectiveSpectralRelationLattice E := Iff.rfl

/-- Positive physical populations on every labelled configuration. -/
def Preparation (w : X → ℝ) : Prop := (∀ i, 0 < w i) ∧ (∑ i, w i) = 1

def normalize (w : X → ℝ) (i : X) := (∑ j, w j)⁻¹ * w i

theorem normalized [Nonempty X] {w : X → ℝ} (hw : ∀ i, 0 < w i) :
    Preparation (normalize w) := by
  have p : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  refine ⟨fun i => mul_pos (inv_pos.mpr p) (hw i),?_⟩
  unfold normalize
  rw [← mul_sum,inv_mul_cancel₀ p.ne']

variable [DecidableEq X] {E F : X → ℝ} {m : ℕ}

/-- The two symmetric time averages have the same completed value. -/
def SameLimit (E F w : X → ℝ) (m : ℕ) : Prop :=
  Tendsto (fun T => finiteSpectralSurvivalFidelityMean w E m T -
    finiteSpectralSurvivalFidelityMean w F m T) atTop (𝓝 0)

theorem same_limit_iff (w : X → ℝ) :
    SameLimit E F w m ↔ fidelityReplicaCollisionMass w E m = fidelityReplicaCollisionMass w F m := by
  have h := (finiteSpectralSurvivalFidelityMean_tendsto_collisionMass w E m).sub
    (finiteSpectralSurvivalFidelityMean_tendsto_collisionMass w F m)
  constructor
  · intro a
    exact Complex.ofReal_injective (sub_eq_zero.mp (tendsto_nhds_unique h a))
  intro a
  rw [a,sub_self] at h
  exact h

omit [DecidableEq X] in
private theorem indicator_pair {p q : X → ℕ} (hp : ∑ i, p i = m) (hq : ∑ i, q i = m)
    (E : X → ℝ) : Scalar.indicator (observable E) (delta (p,q)) =
      if replicaMultiplicityEnergy E p = replicaMultiplicityEnergy E q then 1 else 0 := by
  have b : SpectralCharacterBalanced (replicaMultiplicityCharacter p q) :=
    spectralCharacterBalanced_of_replicaRealizes ⟨p,q,hp,hq,fun _ => rfl⟩
  have e : Accept (observable E) (delta (p,q)) ↔
      replicaMultiplicityEnergy E p = replicaMultiplicityEnergy E q := by
    change (SpectralCharacterBalanced (replicaMultiplicityCharacter p q) ∧
      finiteTorusCharacterDetuning (replicaMultiplicityCharacter p q) E = 0) ↔ _
    rw [finiteTorusCharacterDetuning_replicaMultiplicityCharacter,sub_eq_zero,and_iff_right b]
  simp only [Scalar.indicator,e]

/-- The moment polynomial evaluates to the original collision mass for every weight. -/
theorem polynomial_mass (E w : X → ℝ) (m : ℕ) :
    MvPolynomial.eval w (polynomial (observable E) m) = fidelityReplicaCollisionMass w E m := by
  rw [evaluate,pairs,sum_product,← fidelityReplicaResonantMass_eq_collisionMass]
  apply sum_congr rfl
  intro p a
  apply sum_congr rfl
  intro q b
  have hp := (mem_piAntidiag.mp a).1
  have hq := (mem_piAntidiag.mp b).1
  rw [indicator_pair hp hq, factor_multinomial (u := (p,q)) hp hq]
  split
  · simp only [fidelityReplicaMultiplicityWeight,Pi.add_apply,pow_add,prod_mul_distrib,mul_one]
    ac_rfl
  rw [mul_zero,zero_mul]

theorem same_limit_eval (w : X → ℝ) :
    SameLimit E F w m ↔ MvPolynomial.eval w (polynomial (observable E) m) =
      MvPolynomial.eval w (polynomial (observable F) m) := by
  rw [same_limit_iff,polynomial_mass,polynomial_mass]

theorem same_limit_normalize [Nonempty X] {w : X → ℝ} (hw : ∀ i, 0 < w i) :
    SameLimit E F (normalize w) m ↔ SameLimit E F w m := by
  have p : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  rw [same_limit_eval,same_limit_eval]
  unfold normalize
  rw [eval_scale,eval_scale]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ (inv_pos.mpr p).ne'),fun a => by rw [a]⟩

/-- Integer ratios already suffice to detect any polynomial distinction. -/
theorem populations_iff [Nonempty X] :
    (∀ w, Preparation w → SameLimit E F w m) ↔
      polynomial (observable E) m = polynomial (observable F) m := by
  constructor
  · intro a
    apply grid_ext
    intro w hw
    have pos (i : X) : 0 < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
    exact (same_limit_eval _).mp ((same_limit_normalize pos).mp (a _ (normalized pos)))
  intro a w _
  rw [same_limit_eval,a]

/-- Exact finite-order scalar reconstruction, with no assumptions on the spectrum. -/
theorem scalar_inverse [Nonempty X] (N : ℕ) :
    (∀ m ≤ N, ∀ w, Preparation w → SameLimit E F w m) ↔
      ∀ z, variation z ≤ 2 * N → signCount (observable E) z = signCount (observable F) z := by
  simp only [populations_iff]
  exact finite_inverse N

/-- All completed scalar responses, including arbitrary positive labelled populations,
determine exactly one common reflection class of the projective relation lattice. -/
theorem all_moments_iff [Nonempty X] :
    (∀ m, ∀ w, Preparation w → SameLimit E F w m) ↔
      ∃ σ, ∀ z, z ∈ projectiveSpectralRelationLattice E ↔
        signed σ z ∈ projectiveSpectralRelationLattice F := by
  simp only [populations_iff]
  exact infinite_inverse (A := observable E) (B := observable F)

#print axioms same_limit_iff
#print axioms polynomial_mass
#print axioms populations_iff
#print axioms scalar_inverse
#print axioms all_moments_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
