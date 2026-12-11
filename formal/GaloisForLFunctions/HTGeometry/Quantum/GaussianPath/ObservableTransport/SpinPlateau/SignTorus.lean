import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.SignSeparation
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralRandomizedCircuitHardIntervalLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.MaximumMean
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets

/-! # Sign changes of a Heisenberg observable on the projective spectral torus -/
open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d→UnitAddCircle

/-- The initial observable is specified in the energy basis, and the
transported readout is expressed in the circuit's laboratory basis. -/
def spinOrbit {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1)) (V : unitary (Reg n))
    (A : Reg n) (θ : Tor d) := inBasis (projectiveSpectralUnitary e V θ*V) A

theorem continuous_spinOrbit {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1))
    (V : unitary (Reg n)) (A : Reg n) : Continuous (spinOrbit e V A) := by
  have h : Continuous fun θ => projectiveSpectralMatrix e V θ*V.val :=
    (continuous_projectiveSpectralMatrix e V).mul continuous_const
  exact (h.mul continuous_const).mul h.star

private theorem inBasis_product {n : ℕ} (U V : unitary (Reg n)) (A : Reg n) :
    inBasis (U*V) A=inBasis U (inBasis V A) := by
  change (U.val*V.val)*A*star (U.val*V.val)=U.val*(V.val*A*star V.val)*star U.val
  simp only [star_mul,mul_assoc]

/-- Translating by half-turns conjugates the energy matrix by its
Boolean signs inside a common unitary frame. -/
theorem spinOrbit_add_sign {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1)) (V : unitary (Reg n))
    (A : Reg n) (θ : Tor d) (x : Fin d→Bool) :
    spinOrbit e V A (θ+anchoredBooleanProjectivePhase x)=
      inBasis (projectiveSpectralUnitary e V θ*V) (signConjugate A (Fin.cons false x ∘ e)) := by
  let Q := projectiveSpectralUnitary e V
  let p := anchoredBooleanPacket x ∘ e
  have hp (i) : p i=if (Fin.cons false x ∘ e) i then (-1:ℂ) else 1 := by
    change anchoredBooleanPacket x (e i)=if Fin.cons (α:=fun _ => Bool) false x (e i)=true then -1 else 1
    generalize e i=j
    exact Fin.cases rfl (fun _ => rfl) j
  let W : unitary (Reg n) := ⟨diagonal p,StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _
    (fun i => by rw [hp]; split <;> simp)⟩
  have hV : Q (anchoredBooleanProjectivePhase x)*V=V*W := by
    apply Subtype.ext
    change projectiveSpectralMatrix e V (anchoredBooleanProjectivePhase x)*V.val=V.val*diagonal p
    rw [projectiveSpectralMatrix_anchoredBooleanProjectivePhase]
    change (V.val*diagonal p*star V.val)*V.val=_
    rw [mul_assoc,(Unitary.mem_iff.mp V.2).1,mul_one]
  have ha : Q (θ+anchoredBooleanProjectivePhase x)=Q θ*Q (anchoredBooleanProjectivePhase x) :=
    Subtype.ext (PhaseFluctuations.phase_mul e V θ (anchoredBooleanProjectivePhase x)).symm
  have hW : inBasis W A=signConjugate A (Fin.cons false x ∘ e) := by
    ext i j
    change (diagonal p*A*(diagonal p)ᴴ) i j=_
    simp only [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,hp,
      signConjugate,Matrix.of_apply]
    cases (Fin.cons false x ∘ e) i <;> cases (Fin.cons false x ∘ e) j <;> simp
  change inBasis (Q (θ+anchoredBooleanProjectivePhase x)*V) A=_
  rw [ha,mul_assoc,hV,←mul_assoc,inBasis_product,hW]

#print axioms spinOrbit_add_sign
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
