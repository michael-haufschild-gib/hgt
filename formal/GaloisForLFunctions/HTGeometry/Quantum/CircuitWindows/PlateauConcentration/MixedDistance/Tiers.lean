import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.MaximumIntervals.ToleranceCover
import Mathlib.Data.Nat.Log

/-! # Uniform clearance of a polynomial number of gate tiers

Round a gate budget up on a 1/K relative mesh inside its dyadic
bin. Grouping register sizes by their binary length turns exponential
clearance for the index into polynomial clearance for every register. -/

open Set Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
open AccuracyScales.MaximumIntervals

def tier (K i j : ℕ) := j*2^i/K

def Clear (K : ℕ) (h : ℕ → ℝ) (ε δ : ℝ) :=
  ∀ i < 2*K+6, ∀ j ≤ 2*K, δ < |ε-h (tier K i j)|

theorem bracket {K s : ℕ} (hK : 0 < K) (hs : s < 35*(2^K)^2) :
    ∃ i < 2*K+6, ∃ j ≤ 2*K, s ≤ tier K i j ∧ tier K i j ≤ s+s/K := by
  by_cases hz : s=0
  · exact ⟨0,by omega,0,by omega,by simp [tier,hz],by simp [tier,hz]⟩
  let i := Nat.log 2 s
  let a := 2^i
  let j := s*K/a+1
  have ha : 0 < a := Nat.two_pow_pos _
  have hlo : a ≤ s := Nat.pow_log_le_self _ hz
  have hup : s < a*2 := by
    have he := Nat.lt_pow_succ_log_self (by norm_num : 1<2) s
    rw [pow_succ] at he
    exact he
  have hi : i < 2*K+6 := by
    apply Nat.log_lt_of_lt_pow hz
    apply hs.trans_le
    rw [pow_add,mul_comm 2 K,pow_mul,mul_comm 35]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have hj : j ≤ 2*K := by
    apply Nat.succ_le_iff.mpr
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    exact (Nat.mul_lt_mul_of_pos_right hup hK).trans_eq (by ring)
  refine ⟨i,hi,j,hj,(Nat.le_div_iff_mul_le hK).mpr ?_,?_⟩
  · have hh := Nat.mod_add_div (s*K) a
    have hh' := Nat.mod_lt (s*K) ha
    change s*K ≤ (s*K/a+1)*a
    rw [add_mul,one_mul,mul_comm (s*K/a)]
    omega
  · have hm : (s*K/a+1)*a ≤ s+s*K := by
      rw [add_mul,one_mul,add_comm]
      exact Nat.add_le_add hlo (Nat.div_mul_le_self _ _)
    change (s*K/a+1)*a/K ≤ s+s/K
    apply (Nat.div_le_div_right (c:=K) hm).trans
    rw [Nat.add_mul_div_right _ _ hK,add_comm]

private def radix (m : ℕ) := 2^(m+5)

private def packed (h : ℕ → ℕ → ℝ) (m z : ℕ) :=
  let R := radix m
  let k := z%R
  h k (tier (k+3) (z/R%R) (z/R/R))

def exceptional (h : ℕ → ℕ → ℝ) := exceptionalTolerances (packed h)

theorem dim_exceptional (h : ℕ → ℕ → ℝ) : dimH (exceptional h)=0 :=
  dimH_exceptionalTolerances _

private theorem pack (h : ℕ → ℕ → ℝ) (k i j : ℕ)
    (hi : i < 2*(k+3)+6) (hj : j ≤ 2*(k+3)) :
    let m := Nat.log 2 (k+3)
    ∃ z < 2^(8*(m+3)), packed h m z = h k (tier (k+3) i j) := by
  intro m
  let R := radix m
  have hm : k+3 < 2^m*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by norm_num : 1<2) (k+3)
  have hsize : 2*(k+3)+6 < R := by
    unfold R radix
    rw [pow_add]
    have hh := Nat.two_pow_pos m
    omega
  have hk : k < R := by omega
  have hi' := hi.trans hsize
  have hj' : j < R := by omega
  have hr : 0 < R := by omega
  have enc (a b t : ℕ) (ha : a < R) (hb : b < t) : a + R*b < R*t := by
    have hh := Nat.mul_le_mul_left R (show b+1 ≤ t from hb)
    rw [Nat.mul_succ] at hh
    omega
  refine ⟨k+R*(i+R*j),?_,?_⟩
  · apply (enc k _ _ hk (enc i j _ hi' hj')).trans_le
    unfold R radix
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · change h ((k+R*(i+R*j))%R)
      (tier ((k+R*(i+R*j))%R+3) ((k+R*(i+R*j))/R%R) ((k+R*(i+R*j))/R/R)) = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt hk,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',
      Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt hi',zero_add]

def mesh (p K : ℕ) := 32*K^p

private theorem resolution (p k : ℕ) :
    32/(mesh p (k+3):ℝ) ≤ 1/(2:ℝ)^(p*Nat.log 2 (k+3)) := by
  have he := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : k+3≠0)) p
  have hm : 32*2^(p*Nat.log 2 (k+3)) ≤ 1*mesh p (k+3) := by
    rw [mul_comm p, pow_mul,mesh,one_mul]
    exact Nat.mul_le_mul (by norm_num) he
  have hp : 0 < mesh p (k+3) := by unfold mesh; positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast hm

theorem regular {h : ℕ → ℕ → ℝ} {ε : ℝ} (he : ε ∉ exceptional h) :
    ∃ p : ℕ, ∀ᶠ k : ℕ in atTop, Clear (k+3) (h k) ε (32/(mesh p (k+3):ℝ)) := by
  unfold exceptional exceptionalTolerances at he
  rw [Set.mem_setOf_eq,not_forall] at he
  obtain ⟨p,hp⟩ := he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (not_frequently.mp hp)
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop (2^m)] with k hk i hi j hj
  have hlog := Nat.le_log_of_pow_le (by norm_num : 1<2) (show 2^m ≤ k+3 by omega)
  obtain ⟨z,hz,heq⟩ := pack h k i j hi hj
  apply lt_of_not_ge
  intro hclose
  apply hm _ hlog
  exact ⟨z,hz,by rw [heq]; exact hclose.trans (resolution p k)⟩

#print axioms bracket
#print axioms regular
#print axioms dim_exceptional

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
