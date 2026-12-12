import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Comparison
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Tiers

/-! # Concentration at one fixed error

Leaving a small tail below s forces a majority above the
corresponding probability threshold after the repairs. Round to
a gate tier, cross the precision margin, then repair once more. -/

open MeasureTheory Set Matrix Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
variable {K q d : ℕ}
variable (e : Reg K ≃ Fin (d+1)) (V : unitaryGroup (Reg K) ℂ)

def upper (K q r s : ℕ) :=
  let t := s+repairCost K q r
  t+t/K+repairCost K q r

private theorem lower_half {x y u : ℝ} (h : 2 < u*x) (hb : u*(x*(1-y)) ≤ 1) :
    1/2 ≤ y := by
  by_contra! hh
  have he := mul_lt_mul_of_pos_left (show 1/2 < 1-y by linarith only [hh])
    (show 0 < u*x by linarith only [h])
  linarith only [hb,he,h]

private theorem upper_half {x y u : ℝ} (h : 1/2 ≤ x) (hu : 0 ≤ u)
    (hy : y ≤ 1) (hb : u*(x*(1-y)) ≤ 1) : u*(1-y) ≤ 2 := by
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr hy)) hu
  linarith only [he,hb]

def IsMedian (ε : ℝ) (m : ℕ) := ∀ j : ℕ, 1/2 ≤ occupied e V j ε ↔ m ≤ j

/-- Every gate count in the interior of a wide quantile band
pins its median precision to the same narrow interval. -/
def Interior (K q r s t : ℕ) (h : ℕ → ℝ) (ε : ℝ) :=
  ∀ j : ℕ, s+repairCost K q r ≤ j → j+repairCost K q r < t →
    |ε-h j| ≤ 32/q

private theorem pin (hK : 2 ≤ K) (hq : 4 ≤ q) {ε : ℝ} (he : 0 ≤ ε)
    {s j t r : ℕ} (hl : s+repairCost K q r ≤ j) (hu : j+repairCost K q r ≤ t)
    (ha : 2 < (2:ℝ)^r * occupied e V s (ε+16/q))
    (hb : 2 < (2:ℝ)^r * (1-occupied e V t (ε-16/q))) :
    |ε-threshold e V j| ≤ 32/q := by
  by_contra! hc
  have hm := lower_half ha (two_tails e V hK hq s r (ε+16/q))
  rw [show ε+16/(q:ℝ)+16/q=ε+32/q by ring] at hm
  have hh := transfer e V he (by positivity : 0 ≤ 32/(q:ℝ)) hc
    (hm.trans (occupied_mono e V hl le_rfl))
  have hw := two_tails e V hK hq j r (ε-32/q)
  rw [show ε-32/(q:ℝ)+16/q=ε-16/q by ring] at hw
  have hy : occupied e V (j+repairCost K q r) (ε-16/q) ≤ 1 := measureReal_le_one
  apply hb.not_ge
  apply le_trans _ (upper_half hh (by positivity) hy hw)
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (occupied_mono e V hu le_rfl))
    (by positivity)

/-- One tier in the interior suffices for the relative-width bound. -/
theorem squeeze {K q r s t : ℕ} {h : ℕ → ℝ} {ε : ℝ}
    (hK : 2 ≤ K) (ht : t ≤ 35*(2^K)^2) (hc : Clear K h ε (32/q))
    (hi : Interior K q r s t h ε) : t ≤ upper K q r s := by
  by_contra! he
  simp only [upper] at he
  have hb : s+repairCost K q r < 35*(2^K)^2 :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_lt (he.trans_le ht)
  obtain ⟨i,hi',j,hj,hl,hu⟩ := bracket (by omega : 0<K) hb
  exact (hc i hi' j hj).not_ge (hi _ hl (by omega))

/-- A single band contains the median and all central gate quantiles,
with extra accuracy margin on both sides. No exceptional tolerance
is removed. -/
theorem band (hK : 2 ≤ K) (hq : 4 ≤ q) {ε : ℝ} (he : 16/(q:ℝ) ≤ ε)
    {r : ℕ} (hr : 3 ≤ r) {P : ℕ} (hp : (2:ℝ)^r * occupied e V P (ε+16/q) ≤ 2) :
    ∃ s > P, ∃ t ≤ 35*(2^K)^2,
      (2:ℝ)^r * occupied e V (s-1) (ε+16/q) ≤ 2 ∧
      (2:ℝ)^r * (1-occupied e V t (ε-16/q)) ≤ 2 ∧
      Interior K q r s t (threshold e V) ε ∧
      ∃ m ∈ Icc s t, IsMedian e V ε m := by
  classical
  have hz : 0 ≤ 16/(q:ℝ) := by positivity
  have hε := hz.trans he
  have ht : (8:ℝ) ≤ 2^r :=
    (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) hr)
  let test (j : ℕ) := 2 < (2:ℝ)^r * occupied e V j (ε+16/q)
  have hb : test (35*(2^K)^2) := by
    unfold test
    rw [full e V hK _ le_rfl (add_nonneg hε hz),mul_one]
    linarith only [ht]
  have hex : ∃ j, test j := ⟨_,hb⟩
  let s := Nat.find hex
  have hs : 2 < (2:ℝ)^r * occupied e V s (ε+16/q) := Nat.find_spec hex
  have hP : P < s := by
    by_contra! ha
    exact hs.not_ge ((mul_le_mul_of_nonneg_left (occupied_mono e V ha le_rfl)
      (by positivity : 0 ≤ (2:ℝ)^r)).trans hp)
  have hl : (2:ℝ)^r * occupied e V (s-1) (ε+16/q) ≤ 2 :=
    le_of_not_gt (Nat.find_min hex (show s-1 < s by omega))
  let top (j : ℕ) := (2:ℝ)^r * (1-occupied e V j (ε-16/q)) ≤ 2
  have hfull : top (35*(2^K)^2) := by
    unfold top
    rw [full e V hK _ le_rfl (sub_nonneg.mpr he),sub_self,mul_zero]
    norm_num
  have htop : ∃ j, top j := ⟨_,hfull⟩
  let t := Nat.find htop
  have hu : (2:ℝ)^r * (1-occupied e V t (ε-16/q)) ≤ 2 := Nat.find_spec htop
  refine ⟨s,hP,t,Nat.find_min' htop hfull,hl,hu,?_,?_⟩
  · intro j hj hj'
    exact pin e V hK hq hε hj le_rfl hs (lt_of_not_ge (Nat.find_min htop hj'))
  have high : 1/2 ≤ occupied e V t ε := by
    apply le_trans _ (occupied_mono e V le_rfl (sub_le_self _ hz))
    by_contra! h
    have hf := mul_le_mul ht (show 1/2 ≤ 1-occupied e V t (ε-16/q)
      by linarith only [h]) (by norm_num) (by positivity)
    linarith only [hf,hu]
  have hm : ∃ j, 1/2 ≤ occupied e V j ε := ⟨_,high⟩
  let m := Nat.find hm
  have hm' : 1/2 ≤ occupied e V m ε := Nat.find_spec hm
  refine ⟨m,⟨Nat.find_min' hex ?_,Nat.find_min' hm high⟩,fun j =>
    ⟨fun h => Nat.find_min' hm h,fun h => hm'.trans (occupied_mono e V h le_rfl)⟩⟩
  have hf := mul_le_mul ht (hm'.trans (occupied_mono e V le_rfl (le_add_of_nonneg_right hz)))
    (by norm_num) (by positivity)
  unfold test
  linarith only [hf]

#print axioms squeeze
#print axioms band

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
