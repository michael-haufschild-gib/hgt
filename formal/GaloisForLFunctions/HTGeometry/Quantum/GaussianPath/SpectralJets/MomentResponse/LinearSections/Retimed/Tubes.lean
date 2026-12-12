import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Entropy

/-! # Scarcity of fits near one retimed line

The offset is allowed to depend on the amplitude within a grid
cell. The slope of the clock is fixed only for this one test. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {n : ℕ}
open SharpOccupation Repulsion UniformResponse Orbit

def nearLine (x y : Coeff n) (t a v M B : ℝ) :=
  {z ∈ Set.Icc (0:ℝ) B | ∃ u : ℝ, |a|+|u| ≤ M ∧ |v-u| ≤ 1/(40*((n+2:ℕ):ℝ)^2) ∧
    t+a*z+u ∈ visitSet (generator (shiftField x y t z)) (budget (n+2)) (1/10)}

private theorem net_charge {K C d : ℕ} (hk : 128*(3*C+1) ≤ K)
    (hd : K-K/8 ≤ d+1) :
    (C:ℝ)*atMostQuarterCircuitEntropyBound K (budget K)*(3/(3:ℝ)^d) ≤
      1/(2:ℝ)^(K+K/8) := by
  apply le_trans _ (entropy_price hk (le_refl (budget K)))
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (by positivity : 0 < (3:ℝ)^(K-K/8)) (pow_le_pow_right₀ (by norm_num) hd)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by
    unfold atMostQuarterCircuitEntropyBound
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)))
  rw [pow_succ]
  push_cast
  exact le_of_eq (by ring)

theorem thin (x y : Coeff n) (F : Finset ℂ) (hf : hasNet F)
    (hK : 128*(3*F.card+1) ≤ n+2)
    (hr : ∀ v : Coeff n, rise variation x v ≤ UniformResponse.rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hy : mass y ≤ ((n+2:ℕ):ℝ)^2)
    (hgood : Usable x y) {M B t : ℝ} (hM : 1 ≤ M)
    (hB : horizon (n+2) ≤ B) (ht : ((2:ℝ)^(n+2))^20*(M*B^2) ≤ t)
    (a v : ℝ) :
    volume.real (nearLine x y t a v M B) ≤ 1/(2:ℝ)^(n+2+(n+2)/8)*B := by
  classical
  let K := n+2
  have hK' : 1 ≤ K := by unfold K; omega
  have hB' : 1 ≤ B := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hB
  have hp := zero_lt_one.trans_le hB'
  have hD : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  obtain ⟨f,hu⟩ := hgood
  obtain ⟨S,hS,hs⟩ := hu a
  let I := Kept S
  let d := Fintype.card I
  let E (i : I) := predicted x y a 1 f i.val
  let P := (↥F) × (↥(atMostQuarterCircuitNet K (budget K)))
  let w (p : P) (i : I) := center x (t+v) p.1.val p.2.val (f i.val)
  let A (p : P) := hits E (w p) ∩ Set.Icc (0:ℝ) B
  have hsub : nearLine x y t a v M B ⊆ ⋃ p : P, A p := by
    rintro z ⟨hz,u,hm,hv,ha⟩
    have hlin := approximation x y hr
      (hy.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2)) hM hB' ht hz hm
    obtain ⟨c,W,hw⟩ := sample x y f hx hv hlin ha F hf
    exact Set.mem_iUnion.mpr ⟨(c,W),fun i => hw i.val,hz⟩
  have hfin : volume (⋃ p : P, A p) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.iUnion_subset fun _ => Set.inter_subset_right) measure_Icc_lt_top.ne
  have hd : d = K-S.card := kept_size S
  have hpay : 2*((4:ℝ)^d)^2 ≤ B*r K^19 := by
    apply le_trans _ (horizon_price hK' hB)
    have hle : d ≤ K := by omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hle) 2) two_pos.le
  have hj (p : P) : volume.real (A p) ≤ 3/(3:ℝ)^d*B := by
    have h := hits_duration E (w p) (pow_pos (r_pos K) 19)
      (fun _ _ hn => word_gap hs hn) hp hpay 0
    rwa [zero_add] at h
  apply (measureReal_mono hsub hfin).trans ((measureReal_iUnion_fintype_le A).trans _)
  apply (Finset.sum_le_sum fun p _ => hj p).trans
  have ht' : (Fintype.card P:ℝ) ≤ (F.card:ℝ)*atMostQuarterCircuitEntropyBound K (budget K) := by
    simp only [P,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (atMostQuarterCircuitNet_card_real_le ..) (by positivity)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 3/(3:ℝ)^d)).trans
  exact net_charge hK (by unfold K at hd; omega)

#print axioms thin

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
