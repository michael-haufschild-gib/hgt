import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.MomentError
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.OrderedBound

/-! # A trimmed affine fit to finite Pauli displacements -/

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ClockAdjustment FirstGate.ResponseWeights
open private generator_at from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.ClockAdjustment.SitePair
open private bounded from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.MaskedMoments
open private minor_bound from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.MinorBound
open private table_identity from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.SpectralTable
noncomputable section

private theorem shift_difference {n : ℕ} (h : Coeff n) (q : PathLabel n) (d : ℝ) :
    (generator (shift h q d)).val-(generator h).val=(d:ℂ) • finitePauliMatrix (pathWord q) := by
  have hh := generator_at h q (h q)
  rw [update_eq_self] at hh
  rw [shift,generator_at,hh,Complex.ofReal_add,add_smul]
  abel

/-- The energy chords are uniformly bounded at every nonzero displacement,
without a hypothesis on gaps or on either spectrum's multiplicities. -/
theorem chord_bound {n : ℕ} (h : Coeff n) (q : PathLabel n) {d : ℝ} (hd : d≠0) (j) :
    |chord h q d j|≤1 := by
  rw [chord,abs_div,div_le_one (abs_pos.mpr hd)]
  have hh := ordered_displacement (generator (shift h q d)).2.isHermitian (generator h).2.isHermitian j
  rwa [shift_difference,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh

/-- The price of a finite field displacement in the unnormalized
determinant is at most 12 D R³ times its magnitude. -/
theorem chord_deletion_price {n : ℕ} (h : Coeff n) (q : PathLabel n) {d R : ℝ}
    (hd : d≠0) (hdR : |d|≤R) (hR : 0<R) (hE : ∀ j, |energy h j|≤R)
    (T : Finset (Fin (n+2)→Bool)) (b c : ℝ) :
    let D := (2:ℝ)^(n+2)
    |fieldTest h q| ≤ 12*D*R^3*|d|+R^4*(18*(T.card:ℝ)+
      6*∑ j∈Tᶜ, |chord h q d j-b-c*energy h j|) := by
  intro D
  let x := fun j => energy h j/R
  let f := localMean (WithLp.toLp 2 h) q
  let z := chord h q d
  let m (g : (Fin (n+2)→Bool)→ℝ) := moments x g univ
  have hD : 0<D := pow_pos (by norm_num) _
  have hcard : (Fintype.card (Fin (n+2)→Bool):ℝ)=D := by simp [D]
  have hx (j) : |x j|≤1 := by
    rw [show x j=energy h j/R from rfl,abs_div,abs_of_pos hR,div_le_one hR]
    exact hE j
  have hbnd (g : (Fin (n+2)→Bool)→ℝ) (hg : ∀ j, |g j|≤1) (i) : |m g i|≤1 := by
    simpa only [m,card_univ,hcard,div_self hD.ne'] using bounded x g hx hg univ i
  have herr (i) : |(m z-m f) i|≤2*|d|/R := chord_table_error h q hd hdR hR hE (chord_bound h q hd) i
  have hminor := minor_bound (hbnd 1 (fun _ => by simp)) (hbnd x hx) herr
  have he : minor (m 1) (m x) (m z-m f)=minor (m 1) (m x) (m z)-minor (m 1) (m x) (m f) := by
    simp only [minor,Pi.sub_apply]
    ring
  rw [he,abs_sub_comm] at hminor
  have hdel := masked_moment_test x z hx (chord_bound h q hd) T b (c*R)
  have hre (j) : c*R*x j=c*energy h j := by dsimp only [x]; field_simp [hR.ne']
  simp only [hre,hcard] at hdel
  let M (g : (Fin (n+2)→Bool)→ℝ) := minor (m 1) (m x) (m g)
  have hl : |M f|≤6*1*1*(2*|d|/R)+(18*((T.card:ℝ)/D)+
      6*((∑ j∈Tᶜ, |z j-b-c*energy h j|)/D)) := by
    calc
      _ = |(M f-M z)+M z| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hminor hdel)
  rw [show M f=_ from table_identity h q R hR,abs_div,abs_of_pos (mul_pos hD (pow_pos hR 4))] at hl
  exact ((div_le_iff₀ (mul_pos hD (pow_pos hR 4))).mp hl).trans_eq (by
    dsimp only [z]
    field_simp [hD.ne',hR.ne']
    ring)

#print axioms chord_bound
#print axioms chord_deletion_price
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
