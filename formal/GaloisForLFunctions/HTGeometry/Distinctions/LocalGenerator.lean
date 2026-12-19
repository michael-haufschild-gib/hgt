import GaloisForLFunctions.HTGeometry.Distinctions.MotionAlgebra
import Mathlib.Data.Complex.Basic

/-!
# The conservative local generator is unique up to scale

An invariant linear kernel which kills constants and connects
only states differing by a minimal answer change is a scalar
multiple of the graph Laplacian. No unit of time is determined.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

abbrev Kernel (X : Type*) (k : ℕ) := Matrix (State X k) (State X k) ℂ

def valency (n k : ℕ) := k * (n - k)

def lap (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : Kernel X k :=
  (valency (Fintype.card X) k : ℂ) • (1 : Kernel X k) - step X k ℂ

variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ} {M : Kernel X k}

def Conservative (M : Kernel X k) := ∀ s, ∑ t, M s t = 0

/-- An off-diagonal coefficient must act on a minimal realizable change. -/
def ElementaryOnly (M : Kernel X k) :=
  ∀ s t, s ≠ t → M s t ≠ 0 → Elementary (answer s) (changed (answer s) (answer t))

omit [Fintype X] in
theorem elementary_only : ElementaryOnly M ↔ Within M 2 := by
  constructor
  · intro h s t m
    have n : s ≠ t := fun e => by have := (gap_zero s t).mpr e; omega
    exact by_contra fun l => by have := (elementary _ _).mp (h s t n l); omega
  intro h s t n g
  have a : ¬2 ≤ gap s t := fun l => g (h s t l)
  have b := mt (gap_zero s t).mp n
  rw [elementary]
  omega

theorem lap_radial : Radial (lap X k) := by
  intro s t u v h
  have p : s = t ↔ u = v := by rw [← gap_zero,← gap_zero,h]
  simp only [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,step_at,h,p]

theorem lap_star : (lap X k)ᴴ = lap X k := by
  have a : (step X k ℂ)ᴴ = step X k ℂ := by
    apply Matrix.ext
    intro s t
    rw [Matrix.conjTranspose_apply,step_at,step_at,gap_comm t]
    split <;> simp only [star_zero,star_one]
  rw [lap,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    star_natCast,a]

theorem lap_sum : Conservative (lap X k) := by
  intro s
  simp only [lap,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_sub_distrib,← mul_sum,degree]
  have e : ∑ t, (1 : Kernel X k) s t = 1 := by
    simp only [Matrix.one_apply]
    exact Fintype.sum_ite_eq s (fun _ => (1 : ℂ))
  rw [e,mul_one,valency,sub_self]

theorem lap_edge (s t : State X k) (h : gap s t = 1) : lap X k s t = -1 := by
  have n : s ≠ t := fun e => by have := (gap_zero s t).mpr e; omega
  rw [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,if_neg n,smul_zero,
    step_at,if_pos h,zero_sub]

theorem lap_local : Within (lap X k) 2 := by
  intro s t h
  have n : s ≠ t := fun e => by have := (gap_zero s t).mpr e; omega
  rw [lap,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,if_neg n,smul_zero,
    step_at,if_neg (by omega),sub_zero]

theorem generator_iff : Invariant M ∧ ElementaryOnly M ∧ Conservative M ↔
    ∃ c : ℂ, M = c • lap X k := by
  constructor
  · rintro ⟨h,e,z⟩
    obtain ⟨a,g⟩ := filtered_iff.mp ⟨h,elementary_only.mp e⟩
    rw [show 2 = 1 + 1 from rfl,series_succ,series,sum_range_one,pow_zero,pow_one] at g
    refine ⟨-a 1,Matrix.ext fun s t => ?_⟩
    have q := z s
    rw [g] at q
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at q
    rw [sum_add_distrib,← mul_sum,← mul_sum,degree] at q
    have p : ∑ u, (1 : Kernel X k) s u = 1 := by
      simp only [Matrix.one_apply]
      exact Fintype.sum_ite_eq s (fun _ => (1 : ℂ))
    rw [p,mul_one] at q
    have l : a 0 = -(a 1 * (valency (Fintype.card X) k : ℂ)) :=
      eq_neg_of_add_eq_zero_left q
    rw [g,l,lap,smul_sub,smul_smul,neg_mul,neg_smul (a 1),sub_neg_eq_add]
  rintro ⟨c,rfl⟩
  refine ⟨Radial.invariant (fun s t u v h => ?_),elementary_only.mpr ?_,?_⟩
  · rw [Matrix.smul_apply,Matrix.smul_apply,lap_radial h]
  · intro s t h
    rw [Matrix.smul_apply,lap_local _ _ h,smul_zero]
  intro s
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [← mul_sum,lap_sum s,mul_zero]

theorem normalized {s t : State X k} (a : gap s t = 1)
    (h : Invariant M) (e : ElementaryOnly M) (z : Conservative M) (b : M s t = -1) :
    M = lap X k := by
  obtain ⟨c,rfl⟩ := generator_iff.mp ⟨h,e,z⟩
  rw [Matrix.smul_apply,lap_edge s t a,smul_eq_mul,mul_neg,mul_one,neg_inj] at b
  rw [b,one_smul]

#print axioms elementary_only
#print axioms lap_star
#print axioms lap_sum
#print axioms generator_iff
#print axioms normalized

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
