import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Weyl
import GaloisForLFunctions.HTGeometry.IntegerTorusHomomorphism

/-! # A bounded integer resonance on multiples of its pivot coefficient -/

open Finset Real
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
open private deletion_of_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Aliasing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Deleting a nonzero coefficient leaves a free clock. Multiplying its
remaining frequencies by independent positive integers preserves freeness. -/
theorem free_readouts (ω : I → ℝ) {τ : ℝ} (m : I → ℤ)
    (hgen : ∀ (w : I → ℤ) (k : ℤ), τ*finiteTorusCharacterDetuning w ω=(k:ℝ)*(2*π) →
      ∃ l : ℤ, w=fun i => l*m i) (p : I) (hp : m p≠0)
    (L : {i : I // i≠p} → ℕ) (hL : ∀ i, 0<L i) :
    FreeAtStep (fun i : {i : I // i≠p} => (L i:ℝ)*ω i) τ := by
  have hf := deletion_of_test ω τ p (by
    intro w k hw hk
    obtain ⟨l,rfl⟩ := hgen w k hk
    obtain rfl := (mul_eq_zero.mp hw).resolve_right hp
    exact funext fun i => zero_mul (m i))
  intro w k hk
  let v i := w i*(L i:ℤ)
  have hd : finiteTorusCharacterDetuning v (fun i : {i : I // i≠p} => ω i) =
      finiteTorusCharacterDetuning w (fun i => (L i:ℝ)*ω i) := by
    simp only [finiteTorusCharacterDetuning,v,Int.cast_mul,Int.cast_natCast,mul_assoc]
  have hv := hf v k (hd.symm ▸ hk)
  funext i
  exact (mul_eq_zero.mp (congrFun hv i)).resolve_right (by exact_mod_cast (hL i).ne')

omit [DecidableEq I] in
/-- In turns the resonant linear combination is zero on every integer tick. -/
theorem tick_relation (ω : I → ℝ) {τ : ℝ} (m : I → ℤ) (k : ℤ)
    (hk : τ*finiteTorusCharacterDetuning m ω=(k:ℝ)*(2*π)) (n : ℕ) :
    ∑ i, m i • finiteClockPhasePoint ω ((n:ℝ)*τ) i=0 := by
  have he := congrFun (finiteClockPhasePoint_eq_torusIntegerHom
    (fun _ : Unit => finiteTorusCharacterDetuning m ω) ω (fun _ => m) (fun _ => rfl) ((n:ℝ)*τ)) ()
  change _ = ∑ i, m i • finiteClockPhasePoint ω ((n:ℝ)*τ) i at he
  rw [←he]
  change ((((n:ℝ)*τ)*finiteTorusCharacterDetuning m ω/(2*π):ℝ):UnitAddCircle)=0
  rw [mul_assoc,hk,←mul_assoc,mul_div_cancel_right₀ _ two_pi_pos.ne',AddCircle.coe_eq_zero_iff]
  exact ⟨(n:ℤ)*k,by simp⟩

private theorem norm_natAbs_smul (l : ℤ) (x : UnitAddCircle) : ‖l.natAbs • x‖=‖l • x‖ := by
  cases l <;> simp

/-- On multiples of the pivot coefficient, narrow arcs on the other charged
axes force the pivot into the desired arc. Uncharged axes have no loss. -/
theorem pivot_control (m : I → ℤ) (p : I) (z : UnitAddTorus I)
    (hz : ∑ i, m i • z i=0) {B r : ℝ} (hB : (∑ i, ((m i).natAbs:ℝ))≤B) (hr : 0<r)
    (hc : ∀ i, i≠p → m i≠0 → ‖z i‖≤r/(B+1))
    (hu : ∀ i, i≠p → m i=0 → ‖(m p).natAbs • z i‖<r) :
    ∀ i, ‖(m p).natAbs • z i‖<r := by
  have hb : 0≤B := (sum_nonneg fun i _ => Nat.cast_nonneg _).trans hB
  have hpos : 0<B+1 := by linarith only [hb]
  have hsmall : B*(r/(B+1))<r := by
    rw [mul_div_assoc',div_lt_iff₀ hpos]
    linarith only [hr]
  intro i
  by_cases hi : i=p
  · subst i
    rw [norm_natAbs_smul]
    have hsum := sum_erase_add univ (fun j => m j • z j) (mem_univ p)
    rw [hz] at hsum
    have he := eq_neg_of_add_eq_zero_right hsum
    calc
      _ = ‖∑ j ∈ univ.erase p, m j • z j‖ := by rw [he,norm_neg]
      _ ≤ ∑ j ∈ univ.erase p, ‖m j • z j‖ := norm_sum_le ..
      _ ≤ ∑ j ∈ univ.erase p, ((m j).natAbs:ℝ)*(r/(B+1)) := by
        apply sum_le_sum
        intro j hj
        by_cases hm : m j=0
        · simp [hm]
        rw [←norm_natAbs_smul]
        exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
          (hc j (mem_erase.mp hj).1 hm) (Nat.cast_nonneg _))
      _ ≤ B*(r/(B+1)) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)).trans hB)
          (div_nonneg hr.le hpos.le)
      _ < r := hsmall
  · by_cases hm : m i=0
    · exact hu i hi hm
    have hp : ((m p).natAbs:ℝ)≤B := (single_le_sum (f:=fun j => ((m j).natAbs:ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ p)).trans hB
    exact norm_nsmul_le.trans_lt ((mul_le_mul hp (hc i hi hm) (norm_nonneg _) hb).trans_lt hsmall)

#print axioms free_readouts
#print axioms tick_relation
#print axioms pivot_control
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
