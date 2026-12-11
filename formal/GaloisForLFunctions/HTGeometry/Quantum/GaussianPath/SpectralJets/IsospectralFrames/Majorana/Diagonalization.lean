import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.SignedMinor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Compression

/-! # Joint spectral equations and signed minors of a quadratic spin chain -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

def quadratic (p q : Fin K → Op I) (A : Square K) : Op I :=
  ∑ i, ∑ j, A i j • (p i * q j)

def level (d : Fin K → ℝ) (x : Fin K → Bool) : ℝ := ∑ k, d k * spin x k

omit [DecidableEq I] in
theorem quadratic_modes (p q : Fin K → Op I) (U V : Square K) (d : Fin K → ℝ) :
    quadratic p q (U * diagonal d * Vᵀ) =
      ∑ k, d k • (rotate U p k * rotate V q k) := by
  rw [quadratic]
  have he (i j) : (U * diagonal d * Vᵀ) i j =
      ∑ k, U i k * d k * V j k := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal,transpose_apply]
  simp only [he,sum_smul]
  rw [show (∑ i, ∑ j, ∑ k, (U i k * d k * V j k) • (p i * q j)) =
      ∑ i, ∑ k, ∑ j, (U i k * d k * V j k) • (p i * q j) from
        sum_congr rfl fun _ _ => sum_comm,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [rotate,rotate,Matrix.sum_mul,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
  congr 1
  ring

theorem spin_mul (x : Fin K → Bool) (i : Fin K) : spin x i * spin x i = 1 := by
  cases h : x i <;> simp [spin,h]

/-- The same nonzero trace functional simultaneously gives a left and right
eigenmatrix and all leading minors. -/
theorem quadratic_packet {p q : Fin K → Op I} (hp : family p 1) (hq : family q (-1)) (hc : cross p q)
    {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i) (hi : Function.Injective fun i => d i ^ 2)
    (hw : ∀ i, 0 < w i) (x : Fin K → Bool) :
    ∃ E : Op I, trace E = Fintype.card I ∧
      quadratic p q (jacobi d w) * E = level d x • E ∧
      E * quadratic p q (jacobi d w) = level d x • E ∧
      ∀ (r : ℕ) (h : r ≤ K), trace (E * paired (p ∘ Fin.castLE h) (q ∘ Fin.castLE h)) =
        compression h d w x • trace E := by
  have hu := frame_orthogonal (det_even hi hw)
  have hv := frame_orthogonal (det_odd hd hi hw)
  obtain ⟨E,ht,hr,hl⟩ := joint_sector (hp.rotate hu) (hq.rotate hv) (hc.rotate _ _)
    (spin x) (spin_mul x)
  refine ⟨E,ht,?_,?_,fun r h => signed_minor hp hq hc hu hv hr hl
    (Fin.castLE h) (Fin.castLE h) (Fin.castLE_injective h)⟩
  · rw [jacobi,transfer,quadratic_modes,Matrix.sum_mul,level,sum_smul]
    exact sum_congr rfl fun i _ => by rw [Matrix.smul_mul,hr,smul_smul]
  · rw [jacobi,transfer,quadratic_modes,Matrix.mul_sum,level,sum_smul]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul,hl,smul_smul]

#print axioms quadratic_packet
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
