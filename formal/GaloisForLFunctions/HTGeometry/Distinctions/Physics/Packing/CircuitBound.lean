import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.PairEnergies
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.GateScale
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.TwoWirePhases
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-!
# Finite circuit occupation from phase distinctions

A fit by a continuous two-qubit circuit gives a fit to a quarter net.
Reading matrix elements at a zero-energy reference and each other
configuration removes the global phase. The separated clock estimate
then applies directly to the physical evolution. Conversely, a sum of
occupied-pair terms evolves by one controlled phase gate per term.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open MeasureTheory Set SharpOccupation
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n : ℕ} {E : (Fin n → Bool) → ℝ}

/-- The diagonal Hamiltonian on the actual qubit register. -/
def model (E : (Fin n → Bool) → ℝ) : selfAdjoint (Register n) :=
  ⟨Matrix.diagonal fun x => (E x : ℂ),by
    change (Matrix.diagonal fun x => (E x : ℂ)).IsHermitian
    exact Matrix.isHermitian_diagonal_iff.mpr (fun _ => Complex.conj_ofReal _)⟩

theorem model_bound {B : ℝ} (p : 0 ≤ B) (h : ∀ x, |E x| ≤ B) :
    ‖(model E).val‖ ≤ B := by
  change ‖Matrix.diagonal (fun x => (E x : ℂ))‖ ≤ B
  rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg p]
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact h x

theorem evolution (E : (Fin n → Bool) → ℝ) (t : ℝ) :
    unitaryEvolution (model E).val t = Matrix.diagonal (fun x => phase (E x) t) := by
  change unitaryEvolution (Matrix.diagonal fun x => (E x : ℂ)) t = _
  rw [unitaryEvolution_diagonal]
  congr 1
  funext x
  unfold phase
  rw [Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring

/-- Exact physical synthesis at every date, with arbitrary overlaps
between distinct gates. -/
theorem pair_synthesis {I : Type*} [Fintype I] {A : I → Finset (Fin n)}
    (two : ∀ i, (A i).card = 2) (c : I → ℝ) (t : ℝ) :
    DiagonalSynthesis.Realizes (Fintype.card I)
      (unitaryEvolution (model (pairEnergy A c)).val t) := by
  let f := fun i x => phase (if A i ⊆ active x then c i else 0) t
  have term (i) (_ : i ∈ (Finset.univ : Finset I)) :
      DiagonalSynthesis.Realizes 1 (Matrix.diagonal (f i)) := by
    obtain ⟨j,k,d,u⟩ := Finset.card_eq_two.mp (two i)
    let g := fun y : Bool × Bool => phase (if y.1 = true ∧ y.2 = true then c i else 0) t
    have eq : f i = (fun x : Fin n → Bool => g (x j,x k)) := by
      funext x
      simp [f,g,u,Finset.insert_subset_iff]
    rw [eq]
    exact SpectralSorting.realizes_pair_phase j k d g (fun _ => phase_norm _ _)
  have q := SpectralSorting.realizes_phase_product Finset.univ f term
  have val : (fun x => phase (pairEnergy A c x) t) = (fun x => ∏ i, f i x) := by
    funext x
    unfold pairEnergy f phase
    rw [Finset.mul_sum,← Finset.sum_neg_distrib,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [evolution,val]
  rw [Finset.card_univ] at q
  exact q

private def center (W : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (x : Fin n → Bool) : ℂ :=
  conj (W.val (fun _ => false) (fun _ => false)) * W.val x x

private theorem one_target (hE : E (fun _ => false) = 0) {t : ℝ}
    (W : Matrix.unitaryGroup (Fin n → Bool) ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (near : ‖unitaryEvolution (model E).val t - z • (W.val : Register n)‖ ≤ 7/20) :
    t ∈ dates E (center W) := by
  rw [evolution] at near
  have d (x) : ‖phase (E x) t - z*W.val x x‖ ≤ 7/20 := by
    have q := (norm_entry_le_l2_opNorm _ x x).trans near
    rw [Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] at q
    exact q
  have zero := d (fun _ => false)
  rw [hE,phase_zero] at zero
  refine mem_iInter.mpr fun x => ?_
  exact anchored hz ((norm_entry_le_l2_opNorm _ x x).trans
    (CStarRing.norm_of_mem_unitary W.2).le) zero (d x)

variable {P : ℕ} {h : ℝ}

/-- A duration estimate for the actual projective circuit test at
operator-norm error at most one tenth. -/
theorem gate_duration (hE : E (fun _ => false) = 0) (hp : 0 < P) (hh : 0 ≤ h)
    (sep : ∀ k : ℕ, 0 < k → k < P → ∃ x, Real.cos (k*h*E x) ≤ 0)
    (s : ℕ) {ε : ℝ} (he : ε ≤ 1/10) (a T : ℝ) (hT : T ≤ P*h) :
    volume.real (visitSet (model E) s ε ∩ Icc a (a+T)) ≤ netBudget n s * h := by
  obtain ⟨F,cover,count⟩ := exists_budget_net n s (1/4) (by norm_num)
  have c : (F.card : ℝ) ≤ netBudget n s := by
    apply count.trans_eq
    unfold netBudget
    push_cast
    rw [show (4:ℝ)*s/(1/4) = 16*s by ring]
  let hits := fun W => dates E (center W) ∩ Icc a (a+P*h)
  have sub : visitSet (model E) s ε ∩ Icc a (a+T) ⊆ ⋃ W ∈ F, hits W := by
    rintro t ⟨⟨z,hz,C,hC,near⟩,lo,hi⟩
    obtain ⟨W,m,r⟩ := cover C hC
    refine mem_iUnion₂.mpr ⟨W,m,one_target hE W hz ?_,lo,
      hi.trans (add_le_add le_rfl hT)⟩
    have u := norm_sub_le_norm_sub_add_norm_sub (unitaryEvolution (model E).val t)
      (z • (C.eval : Register n)) (z • (W.val : Register n))
    rw [← smul_sub,norm_smul,hz,one_mul] at u
    exact u.trans ((add_le_add (near.trans he) r).trans_eq (by norm_num))
  have top : volume (⋃ W ∈ F, hits W) ≠ ⊤ :=
    measure_ne_top_of_subset (iUnion₂_subset fun _ _ => inter_subset_right) measure_Icc_lt_top.ne
  calc
    _ ≤ ∑ W ∈ F, volume.real (hits W) :=
      (measureReal_mono sub top).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _W ∈ F, h := Finset.sum_le_sum fun W _ =>
      phase_duration hp hh E sep (center W) a
    _ = F.card*h := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right c hh

/-- The separated samples can certify every shorter record, at a
budget determined by the number of samples available in that record. -/
theorem gate_share (hE : E (fun _ => false) = 0) (hp : 0 < P) (hh : 0 < h)
    (sep : ∀ k : ℕ, 0 < k → k < P → ∃ x, Real.cos (k*h*E x) ≤ 0)
    {s q b : ℕ} (hq : 0 < q) (le : q ≤ P) (hb : 0 < b)
    (entropy : netBudget n s * b ≤ q) (a : ℝ) :
    visitFraction (model E) s (1/10) a (a+q*h) ≤ 1/(b:ℝ) := by
  have r := gate_duration hE hp hh.le sep s (le_refl (1/10)) a (q*h)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hh.le)
  rw [visitFraction,add_sub_cancel_left,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ netBudget n s*h*b := mul_le_mul_of_nonneg_right r (by positivity)
    _ = ((netBudget n s*b : ℕ) : ℝ)*h := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr entropy) hh.le

#print axioms model_bound
#print axioms pair_synthesis
#print axioms gate_duration
#print axioms gate_share

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
