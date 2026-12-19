import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.SparseOnset
import GaloisForLFunctions.HTGeometry.FiniteAndersonProjectiveGenericityLaw
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-!
# Spectral genericity gives no onset deadline

Maximal projectivity of the energies is all the long-time spread theory uses, and it is an
open condition on a set of full measure: it says nothing about scales. Perturb the field
energies E₀(x) = ∑_v ±1 by less than η to maximally projective energies E, and let H be
diagonal with entries E. The evolution of the field part is a product of one-site phases,
of spread 0, and it is within |t|η of the evolution of H. So for every prescribed horizon T₀
there is a maximally projective Hamiltonian, of norm at most K + 1, with a fit of spread 0
at every date of [-T₀, T₀]. At late dates its spread is nevertheless above K - 11 except on
a fraction 2^{-2^{K-8}}.

Any deadline for the plateau onset therefore depends on a quantitative property of the
spectrum. Here the 4-level charges E(x₀₀) + E(x₁₁) - E(x₀₁) - E(x₁₀) of two flipped sites are
below 4η, so the separation scale of the sparse charges is at most of order 1/T₀, which is
compatible with the deadline 4D⁸/δ of the sparse onset theorem.
-/

open Finset Filter Topology MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

variable {n : ℕ}

/-- Field energy of a configuration: ∑_v (±1). -/
def siteSignEnergy (x : Fin n → Bool) : ℝ := ∑ v, if x v then (1:ℝ) else -1

theorem abs_siteSignEnergy_le (x : Fin n → Bool) : |siteSignEnergy x| ≤ n := by
  unfold siteSignEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  calc ∑ v, |(if x v then (1:ℝ) else -1)| = ∑ _v : Fin n, (1:ℝ) :=
        Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    _ = n := by simp

/-- A diagonal unitary whose phase is a sum of one-site terms has spread 0. -/
theorem hasSpread_zero_diagonal (g : Fin n → Bool → ℝ) (t : ℝ) :
    HasSpread 0 (Matrix.diagonal fun x : Fin n → Bool =>
      Complex.exp (-(Complex.I*(t*∑ v, g v (x v))))) := by
  intro S Y hY
  refine IsSiteSupported.mono (subset_thicken 0 S) ?_
  set d : (Fin n → Bool) → ℂ := fun x => Complex.exp (-(Complex.I*(t*∑ v, g v (x v)))) with hd
  have hentry (x y : Fin n → Bool) :
      (Matrix.diagonal d*Y*star (Matrix.diagonal d)) x y = d x*Y x y*star (d y) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rfl
  obtain ⟨h1, h2⟩ := hY
  refine ⟨fun x y hxy => by rw [hentry, h1 x y hxy, mul_zero, zero_mul], ?_⟩
  intro x y x' y' hx hy hxy hxy'
  rw [hentry, hentry, h2 x y x' y' hx hy hxy hxy']
  have hphase : d x*star (d y) = d x'*star (d y') := by
    have hsum (a b : Fin n → Bool) (hab : ∀ w, w ∉ S → a w = b w) :
        ∑ v, g v (a v) - ∑ v, g v (b v) = ∑ v ∈ S, (g v (a v) - g v (b v)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have hz : ∑ v ∈ Finset.univ.filter (fun v => v ∉ S), (g v (a v) - g v (b v)) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          rw [hab v (Finset.mem_filter.mp hv).2, sub_self]
      rw [hz, add_zero]
      exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl
    have he1 := hsum x y hxy
    have he2 := hsum x' y' hxy'
    have he3 : ∑ v ∈ S, (g v (x v) - g v (y v)) = ∑ v ∈ S, (g v (x' v) - g v (y' v)) :=
      Finset.sum_congr rfl fun v hv => by rw [hx v hv, hy v hv]
    have hd' (a b : Fin n → Bool) : d a*star (d b) =
        Complex.exp (-(Complex.I*((t:ℂ)*(((∑ v, g v (a v) - ∑ v, g v (b v) : ℝ)) : ℂ)))) := by
      simp only [hd, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hd', hd', he1, he2, he3]
  calc d x*Y x' y'*star (d y) = (d x*star (d y))*Y x' y' := by ring
    _ = (d x'*star (d y'))*Y x' y' := by rw [hphase]
    _ = _ := by ring

/-- **No onset deadline from spectral genericity.** For every K, horizon T₀ > 0 and ε > 0
there is a K-qubit Hamiltonian of norm at most K + 1 with maximally projective energies that
has a fit of spread 0 within ε at every date of [-T₀, T₀]. Its late-time spread is above
K - 11 except on a fraction 2^{-2^{K-8}}. -/
theorem exists_maximallyProjective_late_onset (n : ℕ) {ε T₀ : ℝ} (hε : 0 < ε) (hT : 0 < T₀) :
    ∃ H : selfAdjoint (Register n), MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues ∧
      ‖H.val‖ ≤ n+1 ∧ (∀ t : ℝ, |t| ≤ T₀ → t ∈ spreadVisitSet H 0 ε) ∧
      ∀ R : ℕ, R+11 ≤ n → ∀ ε' : ℝ, ε'^2 ≤ 1/64 → ∀ a b : ℝ, (1/2:ℝ)^(2^(n-8)) < b →
        ∀ᶠ T : ℝ in atTop, spreadFraction H R ε' a T < b := by
  set η : ℝ := min 1 (ε/T₀) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hε hT)
  obtain ⟨E, hE, hclose⟩ := exists_maximallyProjectiveEnergy_close_fintype
    (fun x : Fin n → Bool => siteSignEnergy x) η hη0
  have hdiag : (Matrix.diagonal fun x => (E x : ℂ) : Register n).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    rw [isSelfAdjoint_iff]
    simp
  let H : selfAdjoint (Register n) := ⟨Matrix.diagonal fun x => (E x : ℂ), hdiag⟩
  have hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues :=
    maximallyProjectiveEnergy_hermitianEigenvalues_of_rootPacket _ H.2.isHermitian E hE
      fun i => matrixCharpolyRelation_diagonal_root (fun x => (E x : ℂ)) i
  refine ⟨H, hmax, ?_, ?_, fun R hR ε' hε' a b hb =>
    spreadFraction_eventually_lt_uniform H hmax hR hε' a hb⟩
  · change ‖(Matrix.diagonal fun x => (E x : ℂ) : Register n)‖ ≤ n+1
    rw [Matrix.l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_siteSignEnergy_le x
    have h2 := (hclose x).le.trans (min_le_left _ _)
    have h3 : |E x| ≤ |E x - siteSignEnergy x| + |siteSignEnergy x| := by
      calc |E x| = |(E x - siteSignEnergy x) + siteSignEnergy x| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  · intro t ht
    let g : Fin n → Bool → ℝ := fun _ b => if b then 1 else -1
    obtain ⟨V, hVdef⟩ : ∃ V : Register n, V = Matrix.diagonal fun x : Fin n → Bool =>
      Complex.exp (-(Complex.I*(t*∑ v, g v (x v)))) := ⟨_, rfl⟩
    have hV0 : V = unitaryEvolution (Matrix.diagonal fun x => ((siteSignEnergy x : ℝ) : ℂ)) t := by
      rw [unitaryEvolution_diagonal, hVdef]
      rfl
    have hsa : IsSelfAdjoint (Matrix.diagonal fun x => ((siteSignEnergy x : ℝ) : ℂ) : Register n) := by
      rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_diagonal_iff]
      intro i
      rw [isSelfAdjoint_iff]
      simp
    have hVu : V ∈ unitary (Register n) := hV0 ▸ unitaryEvolution_mem_unitary hsa t
    refine ⟨1, by simp, V, hVu, hVdef ▸ hasSpread_zero_diagonal g t, ?_⟩
    rw [one_smul]
    change ‖unitaryEvolution (Matrix.diagonal fun x => (E x : ℂ)) t - V‖ ≤ ε
    rw [unitaryEvolution_diagonal, hVdef, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg hε.le |>.mpr fun x => ?_
    have hx : ‖Complex.exp (-(Complex.I*(t*E x))) - Complex.exp (-(Complex.I*(t*siteSignEnergy x)))‖ ≤
        |t| * |E x - siteSignEnergy x| := by
      have hfac : Complex.exp (-(Complex.I*(t*E x))) - Complex.exp (-(Complex.I*(t*siteSignEnergy x))) =
          Complex.exp (-(Complex.I*(t*siteSignEnergy x)))*
            (Complex.exp (Complex.I*((-(t*(E x - siteSignEnergy x)):ℝ))) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hfac, norm_mul, Complex.norm_exp]
      have hre : (-(Complex.I*((t:ℂ)*(siteSignEnergy x:ℂ)))).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul]
    have hsum : (∑ v, g v (x v)) = siteSignEnergy x := rfl
    simp only [hsum]
    refine hx.trans ?_
    have h2 := (hclose x).le.trans (min_le_right _ _)
    calc |t| * |E x - siteSignEnergy x| ≤ T₀*(ε/T₀) :=
          mul_le_mul ht h2 (abs_nonneg _) hT.le
      _ = ε := by field_simp

#print axioms exists_maximallyProjective_late_onset

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
