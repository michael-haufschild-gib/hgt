import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.CollisionRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Commutator
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw

/-! # One observation identifies all conserved low-degree operators -/
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
open PauliDegree
noncomputable section

/-- On one frozen Gaussian chain, at every nonzero time, an observable
on the K-qubit prefix of Pauli degree at most K−3 commutes with the
observed evolution exactly when it commutes with its generator. -/
theorem gaussian_conserved_operators :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H := pathHamiltonian u
      ∀ r : ℕ, r+3 ≤ K → ∀ A∈degreeSpan K r, ∀ t : ℝ, t≠0 →
        (unitaryEvolution H t*A=A*unitaryEvolution H t ↔ H*A=A*H) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hE k
  intro K u H r hr A hA t ht
  constructor
  · intro hcomm
    by_contra hn
    have hlow := path_bracket_rank u hA hn
    have hhigh := evolution_commutator_rank ⟨H,isSelfAdjoint_pathHamiltonian u⟩ (hE k) ht A hcomm
    have hsize : 4 ≤ 2^(K-(r+1)) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ K-(r+1) by omega)
    exact (by norm_num : ¬(4 ≤ 2)) (hsize.trans (hlow.trans hhigh))
  · intro h
    have hz : Commute H A := h
    exact (((hz.symm.smul_right (-Complex.I)).smul_right t).exp_right).symm.eq

#print axioms gaussian_conserved_operators
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
