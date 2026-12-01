import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Kernel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.EnergyReadings

/-! # A crossing witness multiplied by the physical exterior character -/

open Finset Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open AngularWindings.PhysicalTubes CrossingWitnesses
open private wave_add from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
open private prod_phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Laboratory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
abbrev Labels (I : Type*) [Fintype I] (q : ℕ) := ↥((univ : Finset I).powersetCard q) × I

/-- Each character uses a size-q subset and one additional energy level. -/
def frequency (E : I → ℝ) {q : ℕ} (u : Labels I q) := (∑ i ∈ u.1.val, E i)+E u.2

def coefficient (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ)
    (σ : ℝ) {q : ℕ} (u : Labels I q) :=
  (circuitMinor H W u.1.val*weights H.2.isHermitian.eigenvectorUnitary L u.2)*
    wave (-σ*frequency H.2.isHermitian.eigenvalues u)

/-- The packet on a lag is exactly the product of the two laboratory
readings at the translated date. In particular its center vanishes
whenever the linear reading annihilates the crossing unitary. -/
theorem packet_at (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ)
    (q : ℕ) (σ h : ℝ) :
    let E := H.2.isHermitian.eigenvalues
    let V := H.2.isHermitian.eigenvectorUnitary
    packet (coefficient H W L σ (q:=q)) (frequency E) h =
      subsetCharacter (star (V⁻¹*W*V).val) (fun i => wave (-(σ+h)*E i)) q *
        L (unitaryEvolution H.val (σ+h)) := by
  intro E V
  let t := σ+h
  let F := (univ : Finset I).powersetCard q
  let a (S : ↥F) := circuitMinor H W S.val*wave (-t*∑ i ∈ S.val, E i)
  let b (i : I) := weights V L i*wave (-t*E i)
  have hab (u : Labels I q) : coefficient H W L σ u*wave (-h*frequency E u)=a u.1*b u.2 := by
    dsimp only [coefficient,a,b,E,V]
    rw [mul_assoc,←wave_add,show -σ*frequency H.2.isHermitian.eigenvalues u+
      -h*frequency H.2.isHermitian.eigenvalues u=
        -t*(∑ i ∈ u.1.val, H.2.isHermitian.eigenvalues i)+ -t*H.2.isHermitian.eigenvalues u.2 by
      dsimp only [frequency,t]; ring,wave_add]
    ring
  have ha : (∑ s, a s)=subsetCharacter (star (V⁻¹*W*V).val) (fun i => wave (-t*E i)) q := by
    calc
      _ = ∑ S ∈ F, circuitMinor H W S*wave (-t*∑ i ∈ S, E i) :=
        Finset.sum_coe_sort F (fun S => circuitMinor H W S*wave (-t*∑ i ∈ S, E i))
      _ = _ := sum_congr rfl fun S _ => congrArg (circuitMinor H W S*·) (prod_phase E t S).symm
  have hb : (∑ i, b i)=L (unitaryEvolution H.val t) := by
    rw [←weights_orbit H L]
    apply sum_congr rfl
    intro i _
    change weights V L i*Complex.exp (((-t*E i:ℝ):ℂ)*Complex.I)=_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [packet]
  simp_rw [hab]
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,ha,hb]

#print axioms packet_at
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
