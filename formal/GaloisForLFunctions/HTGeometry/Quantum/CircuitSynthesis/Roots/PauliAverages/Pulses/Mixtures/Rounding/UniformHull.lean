import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! # Equal-weight unit-ball samples approximating a convex combination -/

open Set Finset
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rounding each multiplicity upwards by at most one approximates
any point of the convex hull of a family in the unit ball by an
arithmetic mean drawn from the same family. -/
theorem uniform_hull {S : Set E} (hs : ∀ x∈S, ‖x‖≤1) {y : E} (hy : y∈convexHull ℝ S)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → E), (∀ x, f x∈S) ∧
      ‖(Fintype.card X:ℝ)⁻¹ • (∑ x, f x)-y‖<δ := by
  classical
  have hball : S⊆Metric.closedBall (0:E) 1 := fun z hz => by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hs z hz
  have ny : ‖y‖≤1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using convexHull_min hball (convex_closedBall _ _) hy
  obtain ⟨I,hI,w,z,hw,hw1,hz,hy'⟩ := mem_convexHull_iff_exists_fintype.mp hy
  letI : Fintype I := hI
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(Fintype.card I:ℝ)/δ)
  have hn : 0<(N:ℝ) := (div_nonneg (by positivity) hδ.le).trans_lt hN
  let b (i : I) := ⌊(N:ℝ)*w i⌋₊+1
  let a (i : I) := (b i:ℝ)-(N:ℝ)*w i
  have ha (i : I) : 0≤a i ∧ a i≤1 := by
    have hh := Nat.lt_floor_add_one ((N:ℝ)*w i)
    have hl := Nat.floor_le (mul_nonneg hn.le (hw i))
    dsimp only [a,b]; push_cast
    constructor <;> linarith only [hh,hl]
  let X := Σ i, Fin (b i)
  have hcard : (Fintype.card X:ℝ)=∑ i, (b i:ℝ) := by simp [X,Fintype.card_sigma]
  have hmass : (N:ℝ)≤Fintype.card X := by
    rw [hcard,←mul_one (N:ℝ),←hw1,mul_sum]
    exact sum_le_sum fun i _ => sub_nonneg.mp (ha i).1
  letI : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast hn.trans_le hmass)
  let f (x : X) := z x.1
  let L : ℝ := Fintype.card X
  have hL : 0<L := hn.trans_le hmass
  have hsum : (∑ x, f x)=∑ i, (b i:ℝ) • z i := by
    change (∑ x : Σ i, Fin (b i), z x.1)=_
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have hzero : ∑ i, ((N:ℝ)*w i) • (z i-y)=0 := by
    simp only [smul_sub,sum_sub_distrib,mul_smul,←smul_sum,←sum_smul,hw1,hy',one_smul,sub_self]
  have hdiff : L⁻¹ • (∑ x, f x)-y=L⁻¹ • ∑ i, a i • (z i-y) := by
    rw [show ∑ i, a i • (z i-y)=(∑ i, (b i:ℝ) • (z i-y))-∑ i, ((N:ℝ)*w i) • (z i-y) by
      simp only [a,sub_smul,sum_sub_distrib],hzero,sub_zero]
    rw [hsum]
    simp only [smul_sub,sum_sub_distrib,←sum_smul,←hcard]
    change _=_-L⁻¹ • L • y
    rw [smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  refine ⟨X,inferInstance,inferInstance,f,fun x => hz x.1,?_⟩
  change ‖L⁻¹ • (∑ x, f x)-y‖<δ
  rw [hdiff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),inv_mul_eq_div,div_lt_iff₀ hL]
  have he (i : I) : ‖a i • (z i-y)‖≤2 := by
    rw [norm_smul,Real.norm_of_nonneg (ha i).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i).2).trans
      ((norm_sub_le _ _).trans (by linarith only [hs (z i) (hz i),ny]))
  calc
    _ ≤ ∑ _i : I, (2:ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => he i)
    _ = 2*(Fintype.card I:ℝ) := by simp [mul_comm]
    _ < (N:ℝ)*δ := (div_lt_iff₀ hδ).mp hN
    _ ≤ δ*L := (mul_le_mul_of_nonneg_right hmass hδ.le).trans_eq (mul_comm ..)

#print axioms uniform_hull
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
