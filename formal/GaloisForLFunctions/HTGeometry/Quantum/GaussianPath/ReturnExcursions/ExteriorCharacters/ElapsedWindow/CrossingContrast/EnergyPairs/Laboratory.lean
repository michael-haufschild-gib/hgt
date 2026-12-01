import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs.ShiftedModes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Packets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Forward

/-! # Two physical energy lines suffice for the weighted crossing signal -/

open Matrix Finset Complex MeasureTheory
open scoped Matrix.Norms.L2Operator Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
open CrossingWitnesses
open private wave_add from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
open private prod_phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Laboratory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def exteriorIntensity (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (q : ℕ) (t : ℝ) :=
  let V := H.2.isHermitian.eigenvectorUnitary
  ‖subsetCharacter (star (V⁻¹*W*V).val) (fun i => wave (-t*H.2.isHermitian.eigenvalues i)) q‖^2

/-- The gap contributes its squared phase chord at the elapsed time.
The exterior intensity is sampled at the absolute observation date. -/
def pairMass (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (q : ℕ) (σ w : ℝ) (i j : I) :=
  let E := H.2.isHermitian.eigenvalues
  ∫ t in (0:ℝ)..1, exteriorIntensity H W q (σ+w*t)*
    ‖wave (-(w*t)*E i)-wave (-(w*t)*E j)‖^2

omit [Nonempty I] in
/-- In the circuit's principal-minor expansion, each pair of subset
energies sees precisely the same two opposite shifts of its detuning. -/
theorem pairMass_eq_shifted (H : selfAdjoint (Mat I)) (W : unitary (Mat I)) (q : ℕ)
    (σ w : ℝ) (i j : I) :
    let E := H.2.isHermitian.eigenvalues
    let F := (univ : Finset I).powersetCard q
    let e (S : ↥F) := ∑ k∈S.val, E k
    let c (S : ↥F) := circuitMinor H W S.val*wave (-σ*e S)
    pairMass H W q σ w i j=shiftedModes c e w (E j-E i) := by
  intro E F e c
  let V := H.2.isHermitian.eigenvectorUnitary
  have he (h : ℝ) : packet c e h =
      subsetCharacter (star (V⁻¹*W*V).val) (fun k => wave (-(σ+h)*E k)) q := by
    let f (S : Finset I) := circuitMinor H W S*wave (-(σ+h)*∑ k∈S, E k)
    calc
      _ = ∑ S : ↥F, f S.val := by
        apply sum_congr rfl
        intro S _
        dsimp only [c,e,f]
        rw [mul_assoc,←wave_add,show -σ*(∑ k ∈ S.val, E k)+ -h*(∑ k ∈ S.val, E k)=
          -(σ+h)*(∑ k ∈ S.val, E k) by ring]
      _ = ∑ S ∈ F, f S := sum_coe_sort F f
      _ = _ := sum_congr rfl fun S _ =>
        congrArg (circuitMinor H W S*·) (prod_phase E (σ+h) S).symm
  rw [←shifted_mean]
  simp_rw [he]
  rfl

omit [Nonempty I] in
private theorem read (H : selfAdjoint (Mat I)) (L : Mat I →L[ℂ] ℂ) (σ h : ℝ) :
    let E := H.2.isHermitian.eigenvalues
    let V := H.2.isHermitian.eigenvectorUnitary
    (∑ i, (weights V L i*wave (-σ*E i))*wave (-h*E i))=L (unitaryEvolution H.val (σ+h)) := by
  intro E V
  rw [←weights_orbit H L]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,←wave_add,show -σ*E i+ -h*E i= -(σ+h)*E i by ring,mul_comm]
  congr 2
  rw [wave]
  congr 1
  dsimp only [E]
  push_cast
  ring

theorem pair_dominates_contrast (H : selfAdjoint (Mat I)) (W : unitary (Mat I))
    (L : Mat I →L[ℂ] ℂ) (hL : ‖L‖≤1) (q : ℕ) (σ w : ℝ)
    (hz : L (unitaryEvolution H.val σ)=0) (j : I) :
    ∃ i, forwardContrast (coefficient H W L σ (q:=q)) (frequency H.2.isHermitian.eigenvalues) w ≤
      pairMass H W q σ w i j := by
  let E := H.2.isHermitian.eigenvalues
  let b (i : I) := weights H.2.isHermitian.eigenvectorUnitary L i*wave (-σ*E i)
  let y (i : I) (t : ℝ) := wave (-(w*t)*E i)
  let u (t : ℝ) := exteriorIntensity H W q (σ+w*t)
  have hy (i : I) : Continuous (y i) := by dsimp only [y,wave]; fun_prop
  have hu : Continuous u := by dsimp only [u,exteriorIntensity,subsetCharacter,wave]; fun_prop
  have hb : (∑ i, b i)=0 := by
    have h := read H L σ 0
    simpa only [b,E,neg_zero,zero_mul,wave,Complex.ofReal_zero,Complex.exp_zero,mul_one,add_zero,hz] using h
  have hm : (∑ i, ‖b i‖)≤1 := by
    simp only [b,wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact weights_norm _ _ hL
  obtain ⟨i,hi⟩ := select_energy b y (y j) u hb hm hy (hy j) hu (fun _ => sq_nonneg _)
  have hr (t : ℝ) : (∑ l, b l*y l t)=L (unitaryEvolution H.val (σ+w*t)) := read H L σ (w*t)
  simp_rw [hr] at hi
  let c := coefficient H W L σ (q:=q)
  let F := frequency E (q:=q)
  have hzero : (∑ l, c l)=0 := by
    have ht := packet_at H W L q σ 0
    simpa only [c,F,E,packet,wave,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
      mul_one,add_zero,hz,mul_zero] using ht
  have he (t : ℝ) : ‖packet c F (w*t)‖^2=u t*‖L (unitaryEvolution H.val (σ+w*t))‖^2 := by
    rw [show packet c F (w*t)=_ from packet_at H W L q σ (w*t),norm_mul,mul_pow]
    rfl
  have hav := forward_mean c F w
  simp_rw [he] at hav
  rw [hzero,norm_zero,zero_pow (by norm_num : 2≠0),sub_zero] at hav
  exact ⟨i,hav.symm.le.trans hi⟩

#print axioms pair_dominates_contrast
#print axioms pairMass_eq_shifted
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
