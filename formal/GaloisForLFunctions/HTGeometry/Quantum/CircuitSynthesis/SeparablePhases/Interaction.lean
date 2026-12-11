import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.Dyadic
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.ShortWord

/-! # Synthesis of two independent energy tables and their finite-rank interaction -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
noncomputable section
open Matrix DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases
open scoped Matrix.Norms.L2Operator
variable {K m : ℕ} {S : Finset (Fin K)}

private theorem phases_unitary (f : Config K → ℝ) : phases f ∈ unitary (Register K) := by
  rw [phases,Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  change Complex.exp _ * star (Complex.exp _) = 1
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [Complex.norm_exp]

private theorem approx_sum {ι : Type*} (s : Finset ι) (f : ι → Config K → ℝ) {P : ℕ} {ε : ℝ}
    (h : ∀ i ∈ s, HasProjectiveCircuitApproximation K ε P (phases (f i))) :
    HasProjectiveCircuitApproximation K (s.card*ε) (s.card*P)
      (phases fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [phases] using (Realizes.one K).approx (le_refl (0:ℝ))
  | @insert i s hi ih =>
    let g (x : Config K) := ∑ j ∈ s, f j x
    have hh := LocalPatches.approx_product (phases_unitary g) (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [← phases_add] at hh
    simpa only [g,Finset.card_insert_of_notMem hi,Finset.sum_insert hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,Nat.succ_mul,add_comm ε,Nat.add_comm P] using hh

/-- The two one-block energy tables cost their individual dimensions.
Each of the nine bond products pays for its small-register bits. -/
theorem bond_energy_circuit (e : Fin m ≃ S) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (l : Config m → ℝ) (r : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ)
    (a : Fin 3 × Fin 3 → Config m → ℝ)
    (b : Fin 3 × Fin 3 → OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ)
    (ha : ∀ i x, |a i x| ≤ 1) (hb : ∀ i y, |b i y| ≤ 1)
    (u : Fin 3 × Fin 3 → ℝ) (q : ℕ) {M : ℝ} (hM : ∀ i, |u i| ≤ M) :
    HasProjectiveCircuitApproximation K (9*(4/2^q*M))
      (3*2^S.card + 3*2^Sᶜ.card + 9*(3*2^Sᶜ.card + q*readoutCost m Sᶜ.card))
      (phases fun x => l (blockSplit e x).1+r (blockSplit e x).2 +
        ∑ i, a i (blockSplit e x).1*(u i*b i (blockSplit e x).2)) := by
  classical
  let L (x : Config K) := l (blockSplit e x).1
  let R (x : Config K) := r (blockSplit e x).2
  let f (i : Fin 3 × Fin 3) (x : Config K) := a i (blockSplit e x).1*(u i*b i (blockSplit e x).2)
  have small (T : Finset (Fin K)) (g : Config K → ℝ) (h : DependsOn g (T:Set _)) :
      Realizes (3*2^T.card) (phases g) := by
    obtain ⟨P,hP,z,hz,C,hC,he⟩ := supported_angles hK T g h
    exact ⟨z,hz,C,hC.trans (by omega),he⟩
  have hL := small S L (fun x y h => congrArg l (funext fun i => h (e i).val (e i).property))
  have hR := small Sᶜ R (fun x y h => congrArg r
    (funext fun i => h i.val (Finset.mem_compl.mpr i.property)))
  have hf (i) : HasProjectiveCircuitApproximation K (4/2^q*M)
      (3*2^Sᶜ.card + q*readoutCost m Sᶜ.card) (phases (f i)) := by
    obtain ⟨z,hz,C,hC,he⟩ := separable_phase_circuit e hm hK (a i) (ha i) (b i) (hb i) (u i) q
    exact ⟨z,hz,C,hC,he.trans (mul_le_mul_of_nonneg_left (hM i) (by positivity))⟩
  have hsum := approx_sum Finset.univ f (fun i _ => hf i)
  have hnum : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  rw [hnum] at hsum
  have hLR := hL.mul hR
  rw [←phases_add] at hLR
  have hall := LocalPatches.approx_product (phases_unitary (fun x => ∑ i, f i x))
    (hLR.approx (le_refl (0:ℝ))) hsum
  rw [←phases_add,zero_add] at hall
  exact hall

#print axioms bond_energy_circuit
end
end GaloisForLFunctions.HTGeometry.SeparablePhases
