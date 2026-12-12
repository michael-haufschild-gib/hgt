import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Selection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.Floor

/-! # Disjoint translates of recorded phase cells -/

open MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section
variable {I : Type} {L m k : ℕ} {ω : I → ℝ}

def code (ω : I → ℝ) (L : ℕ) (t : ℝ) : Grid I L :=
  fun i => (⌊L*(t*ω i)⌋ : ℤ)

theorem code_measurable (ω : I → ℝ) (L : ℕ) : Measurable (code ω L) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact (measurable_of_countable (fun n : ℤ => (n : ZMod L))).comp
    ((measurable_const.mul (measurable_id.mul measurable_const)).floor)

def returns (ω : I → ℝ) (x : ℝ) : Set ℝ :=
  {t | ∀ i, ∃ n : ℤ, |t*ω i-n| ≤ x/2}

theorem returns_measurable (ω : I → ℝ) (x : ℝ) [Fintype I] :
    MeasurableSet (returns ω x) := by
  rw [show returns ω x = ⋂ i, ⋃ n : ℤ, {t : ℝ | |t*ω i-n| ≤ x/2} by
    ext; simp only [returns,Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n =>
    (isClosed_le ((continuous_id.mul continuous_const).sub continuous_const).abs
      continuous_const).measurableSet

/-- The fine address at the subtracted date is common to all cells.
Each coordinate of the difference then lies in a distinct open strip
of width m+1 microcells, translated by an integral number of turns. -/
def slot (ω : I → ℝ) (L m : ℕ) (x : ℝ) (r d : Word I) (t : ℝ) :=
  ∀ i, ∃ n : ℤ, |t*ω i-n| < x/2 ∧
    -1 < L*(t*ω i-n) - (m+1:ℝ)*d i + r i ∧ L*(t*ω i-n) - (m+1:ℝ)*d i + r i < m

theorem slot.mem {x : ℝ} {r d : Word I} {t : ℝ} (h : slot ω L m x r d t) :
    t ∈ returns ω x := fun i => (h i).elim fun n hn => ⟨n,hn.1.le⟩

theorem slot.unique {x : ℝ} {r d e : Word I} {t : ℝ}
    (hd : slot ω L m x r d t) (he : slot ω L m x r e t) (hx : x ≤ 1) : d = e := by
  funext i
  obtain ⟨n,hn,h₁,h₂⟩ := hd i
  obtain ⟨l,hl,h₃,h₄⟩ := he i
  have hh : n = l := by
    have hu : |(n:ℝ)-l| < 1 := by
      apply (abs_sub_le _ (t*ω i) _).trans_lt
      rw [abs_sub_comm (n:ℝ)]
      linarith only [hx,hn,hl]
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hu))
  subst l
  have hu : |(d i:ℝ)-e i| < 1 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < m+1)).mp
    rw [mul_one,←abs_of_pos (show 0 < (m:ℝ)+1 by positivity),←abs_mul,abs_lt,abs_of_pos (show 0 < (m:ℝ)+1 by positivity)]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hu))

private theorem floor_contrast (u v : ℝ) {p : ℤ}
    (he : (⌊L*u⌋ : ZMod L) - (⌊L*v⌋ : ZMod L) = p) :
    ∃ n : ℤ, -1 < L*((u-v)-n) - p ∧ L*((u-v)-n) - p < 1 := by
  rw [← Int.cast_sub,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  obtain ⟨n,hn⟩ := he
  have hh : (⌊L*u⌋:ℝ)-⌊L*v⌋-p = L*(n:ℝ) := by exact_mod_cast hn
  exact ⟨n,by linarith only [hh,Int.floor_le (L*u),Int.lt_floor_add_one (L*v)],
    by linarith only [hh,Int.floor_le (L*v),Int.lt_floor_add_one (L*u)]⟩

variable [Fintype I] [DecidableEq I]

private theorem digit_bounds {a : Word I} (h : a ∈ digits I k) (i : I) :
    0 ≤ (a i:ℝ) ∧ (a i:ℝ)+1 ≤ k := by
  obtain ⟨hu,hv⟩ := mem_digits.mp h i
  exact ⟨by exact_mod_cast hu,by exact_mod_cast (show a i+1 ≤ (k:ℤ) by omega)⟩

theorem coded_slot [NeZero L] {x t v : ℝ} {a b r y : Word I} {z : Grid I L}
    (hs : ((m:ℝ)+1)*k ≤ L*(x/2))
    (ha : a ∈ digits I k) (hb : b ∈ digits I k) (hr : r ∈ digits I m) (hy : y ∈ digits I m)
    (ht : code ω L (t+v) = z+address (m+1) a y)
    (hv : code ω L v = z+address (m+1) b r) :
    slot ω L m x r (a-b) t := by
  intro i
  have hh := congrFun (congrArg₂ (· - ·) ht hv) i
  rw [add_sub_add_left_eq_sub] at hh
  obtain ⟨n,hl,hu⟩ := floor_contrast ((t+v)*ω i) (v*ω i)
    (p := ((m:ℤ)+1)*a i+y i-(((m:ℤ)+1)*b i+r i)) (L := L) (by
      simpa only [Pi.sub_apply,code,address,Nat.cast_succ,Int.cast_sub] using hh)
  rw [add_mul,add_sub_cancel_right] at hl hu
  push_cast at hl hu
  obtain ⟨ha₁,ha₂⟩ := digit_bounds ha i
  obtain ⟨hb₁,hb₂⟩ := digit_bounds hb i
  obtain ⟨hr₁,hr₂⟩ := digit_bounds hr i
  obtain ⟨hy₁,hy₂⟩ := digit_bounds hy i
  have hpos : 0 < (m:ℝ)+1 := by positivity
  refine ⟨n,?_,?_⟩
  · have ha' := mul_le_mul_of_nonneg_left ha₂ hpos.le
    have hb' := mul_le_mul_of_nonneg_left hb₂ hpos.le
    have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
    rw [abs_lt]
    exact ⟨(mul_lt_mul_iff_right₀ hp).mp (by linarith only [hl,hs,hb',mul_nonneg hpos.le ha₁,hr₂,hy₁]),
      (mul_lt_mul_iff_right₀ hp).mp (by linarith only [hu,hs,ha',mul_nonneg hpos.le hb₁,hy₂,hr₁])⟩
  · rw [Pi.sub_apply,Int.cast_sub]
    constructor <;> linarith only [hl,hu,hy₁,hy₂]

theorem row_unique {a y r : Word I} (hy : y ∈ digits I m) (hr : r ∈ digits I m)
    (hm : m ≤ L) (h : address (L:=L) (m+1) a y = address (m+1) a r) : y = r := by
  funext i
  have hh := congrFun h i
  simp only [address,Int.cast_add,add_right_inj,ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
  have hu := mem_digits.mp hy i
  have hv := mem_digits.mp hr i
  rcases lt_trichotomy (y i) (r i) with hlt|he|hgt
  · have := Int.le_of_dvd (by omega : 0 < r i - y i) hh
    omega
  · exact he
  have := Int.le_of_dvd (by omega : 0 < -(r i - y i)) (dvd_neg.mpr hh)
  omega

#print axioms coded_slot
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
