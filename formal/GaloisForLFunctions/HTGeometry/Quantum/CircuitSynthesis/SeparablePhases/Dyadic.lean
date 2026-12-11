import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.BooleanControl
import GaloisForLFunctions.HTGeometry.FidelityPhaseRadius

/-! # Finite-precision synthesis of a separable phase table -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
noncomputable section
open Matrix DiagonalSynthesis DiagonalSynthesis.MultiplexedPhases
open scoped Matrix.Norms.L2Operator
variable {K m : ℕ} {S : Finset (Fin K)}

/-- A bounded small-register table admits simultaneous dyadic rounding by q
Boolean readouts, regardless of the number of distinct entries. -/
theorem dyadic_readouts {α : Type*} (a : α → ℝ) (ha : ∀ x, |a x| ≤ 1) (q : ℕ) :
    ∃ p : Fin q → α → Bool, ∀ x,
      |a x - (-1 + (∑ i : Fin q, (2:ℝ)^i.val * ((p i x).toNat:ℝ)) * (4/2^q))| ≤
        4/2^q := by
  let N : ℝ := 2^q
  have hN : 0 < N := by dsimp [N]; positivity
  let v (x : α) := (a x+1)*N/4
  have hv (x) : 0 ≤ v x ∧ v x < N := by
    have h := abs_le.mp (ha x)
    constructor
    · exact div_nonneg (mul_nonneg (by linarith only [h.1]) hN.le) (by norm_num)
    · dsimp only [v]; nlinarith only [mul_le_mul_of_nonneg_right h.2 hN.le,hN]
  let k (x : α) : Fin (2^q) := ⟨⌊v x⌋₊,(Nat.floor_lt (hv x).1).mpr
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (hv x).2)⟩
  let bits (x) := (SpectralSorting.binaryIndex q).symm (k x)
  refine ⟨fun i x => bits x i, fun x => ?_⟩
  have he : (∑ i : Fin q, (2:ℝ)^i.val * ((bits x i).toNat:ℝ)) = (⌊v x⌋₊:ℝ) := by
    have h := congrArg Fin.val ((SpectralSorting.binaryIndex q).apply_symm_apply (k x))
    change Nat.ofBits (bits x) = ⌊v x⌋₊ at h
    rw [SpectralSorting.binary_sum] at h
    exact_mod_cast h
  rw [he]
  change |a x-(-1+(⌊v x⌋₊:ℝ)*(4/N))| ≤ 4/N
  have h₁ := Nat.floor_le (hv x).1
  have h₂ := Nat.lt_floor_add_one (v x)
  rw [abs_le]
  constructor <;> field_simp [hN.ne'] <;> dsimp only [v] at h₁ h₂ ⊢ <;>
    nlinarith only [h₁,h₂]

private theorem angle_error {a c : Config K → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |a x-c x| ≤ ε) : ‖phases a-phases c‖ ≤ ε := by
  unfold phases
  rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro x
  have hc := norm_expI_sub_expI_le (-(a x)) (-(c x)) 0
  simp only [Complex.ofReal_neg,neg_mul,Int.cast_zero,mul_zero,sub_zero] at hc
  simpa only [Pi.sub_apply,neg_mul, mul_comm Complex.I, neg_sub_neg, abs_sub_comm] using
    hc.trans (by simpa only [neg_sub_neg,abs_sub_comm] using h x)

/-- q bits of accuracy on a separable phase cost q Boolean controls. The bounds
are uniform in both input tables, on the same unaugmented register. -/
theorem separable_phase_circuit (e : Fin m ≃ S) (hm : 2 ≤ m) (hK : 2 ≤ K)
    (a : Config m → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (b : OutsideConfiguration (fun _ : Fin K => Bool) S → ℝ) (hb : ∀ x, |b x| ≤ 1)
    (u : ℝ) (q : ℕ) :
    HasProjectiveCircuitApproximation K (4/2^q*|u|)
      (3*2^Sᶜ.card+q*readoutCost m Sᶜ.card)
      (phases fun x => a (blockSplit e x).1*(u*b (blockSplit e x).2)) := by
  classical
  obtain ⟨p,hp⟩ := dyadic_readouts a ha q
  let v (x : Config K) := u*b (blockSplit e x).2
  let base (x : Config K) := -v x
  let digit (i : Fin q) (x : Config K) :=
    if p i (blockSplit e x).1 then (2:ℝ)^i.val*(4/2^q)*v x else 0
  have hbase : Realizes (3*2^Sᶜ.card) (phases base) := by
    obtain ⟨L,hL,z,hz,C,hC,he⟩ := supported_angles hK Sᶜ base (by
      intro x y hxy
      have ho : (blockSplit e x).2 = (blockSplit e y).2 :=
        funext fun j => hxy j.val (Finset.mem_compl.mpr j.property)
      simp only [base,v,ho])
    exact ⟨z,hz,C,hC.trans (by omega),he⟩
  have hd (i : Fin q) : Realizes (readoutCost m Sᶜ.card) (phases (digit i)) := by
    simpa only [digit,v,mul_assoc] using boolean_times_table e hm hK
      (fun y => p i y = true) (fun y => (2:ℝ)^i.val*(4/2^q)*(u*b y))
  have hh := hbase.mul (phases_sum Finset.univ digit (fun i _ => hd i))
  rw [← phases_add,Finset.card_univ,Fintype.card_fin] at hh
  obtain ⟨z,hz,C,hC,he⟩ := hh
  refine ⟨z,hz,C,hC,?_⟩
  rw [←he]
  apply angle_error (by positivity)
  intro x
  let y := (blockSplit e x).1
  let w (i : Fin q) := (2:ℝ)^i.val*((p i y).toNat:ℝ)
  have hs (i : Fin q) : digit i x = w i*(4/2^q)*v x := by
    cases hp : p i y <;> simp [digit,show (blockSplit e x).1=y from rfl,hp,w]
  simp_rw [hs]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  change |a y*v x-(-v x+((∑ i, w i)*(4/2^q))*v x)| ≤ _
  rw [show a y*v x-(-v x+((∑ i, w i)*(4/2^q))*v x) =
    (a y-(-1+(∑ i, w i)*(4/2^q)))*v x by ring, abs_mul]
  have hv : |v x| ≤ |u| := by
    simpa only [v,abs_mul,mul_one] using mul_le_mul_of_nonneg_left (hb (blockSplit e x).2) (abs_nonneg u)
  exact mul_le_mul (hp y) hv (abs_nonneg _) (by positivity)

#print axioms separable_phase_circuit
end
end GaloisForLFunctions.HTGeometry.SeparablePhases
