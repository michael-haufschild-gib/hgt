import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.TwoClocks
import Mathlib.Tactic.FieldSimp

/-!
# Finite sets of sampling times

Every finite schedule without three pairwise incommensurate dates
is covered by two sets admitting nonzero periods. Likewise absence
of an incommensurate pair gives one common nonzero period.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real _root_.HTGeometry

def PairDates (T : Finset ℝ) :=
  ∃ t ∈ T, ∃ u ∈ T, t ≠ 0 ∧ Irrational (u / t)

def TripleDates (T : Finset ℝ) :=
  ∃ t ∈ T, ∃ u ∈ T, ∃ v ∈ T, t ≠ 0 ∧ u ≠ 0 ∧
    Irrational (u / t) ∧ Irrational (v / t) ∧ Irrational (v / u)

def Turns (t p : ℝ) := phaseClockValue t p = phaseClockValue t 0

/-- Clearing finitely many denominators along one rational line. -/
private theorem clear (t : ℝ) (T : Finset ℝ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ u ∈ T, ¬Irrational (u / t) →
      ∃ k : ℤ, u / t * n = (k : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert u T _ ih =>
    obtain ⟨n,hn,h⟩ := ih
    by_cases a : Irrational (u / t)
    · refine ⟨n,hn,fun v b q => ?_⟩
      rcases mem_insert.mp b with rfl|c
      · exact (q a).elim
      exact h v c q
    rw [irrational_iff_ne_rational] at a
    push Not at a
    obtain ⟨m,d,hd,e⟩ := a
    refine ⟨n*d,mul_ne_zero hn hd,fun v b q => ?_⟩
    rcases mem_insert.mp b with rfl|c
    · refine ⟨m*n,?_⟩
      rw [e,Int.cast_mul,Int.cast_mul]
      have dn : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
      field_simp
    obtain ⟨k,hk⟩ := h v c q
    exact ⟨k*d,by rw [Int.cast_mul,← mul_assoc,hk,Int.cast_mul]⟩

private theorem rational_line {t : ℝ} (nz : t ≠ 0) (T : Finset ℝ) :
    ∃ p : ℝ, p ≠ 0 ∧ ∀ u ∈ T, ¬Irrational (u / t) → Turns u p := by
  obtain ⟨n,hn,h⟩ := clear t T
  refine ⟨n * (2*π) / t,div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr hn) (mul_ne_zero (by norm_num) pi_ne_zero)) nz,
    fun u a b => ?_⟩
  obtain ⟨k,e⟩ := h u a b
  apply phaseClockValue_eq_zero_of_rate_mul_time_eq_int_two_pi _ _ k
  rw [← e]
  ring

theorem common_period {T : Finset ℝ} (h : ¬PairDates T) :
    ∃ p : ℝ, p ≠ 0 ∧ ∀ t ∈ T, Turns t p := by
  by_cases some : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t,a,b⟩ := some
    obtain ⟨p,n,k⟩ := rational_line b T
    exact ⟨p,n,fun u c => k u c (fun r => h ⟨t,a,u,c,b,r⟩)⟩
  refine ⟨1,one_ne_zero,fun t a => ?_⟩
  have z : t = 0 := by_contra fun n => some ⟨t,a,n⟩
  simp [Turns,phaseClockValue,z]

theorem two_periods {T : Finset ℝ} (h : ¬TripleDates T) :
    ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ ∀ v ∈ T, Turns v p ∨ Turns v q := by
  by_cases some : PairDates T
  · obtain ⟨t,a,u,b,n,r⟩ := some
    have nz : u ≠ 0 := fun z => r.ne_zero (by rw [z,zero_div])
    obtain ⟨p,np,hp⟩ := rational_line n T
    obtain ⟨q,nq,hq⟩ := rational_line nz T
    refine ⟨p,q,np,nq,fun v c => ?_⟩
    by_cases w : Irrational (v / t)
    · exact .inr (hq v c (fun e => h ⟨t,a,u,b,v,c,n,nz,r,w,e⟩))
    exact .inl (hp v c w)
  obtain ⟨p,n,hp⟩ := common_period some
  exact ⟨p,p,n,n,fun v c => .inl (hp v c)⟩

/-- The first two dates resolve integral relations. -/
theorem explicit_pair : PairDates {1,√2} := by
  exact ⟨1,by simp,√2,by simp,one_ne_zero,by rw [div_one]; exact irrational_sqrt_two⟩

/-- Adding their sum resolves the real gaps. -/
theorem explicit_triple : TripleDates {1,√2,1+√2} := by
  have nz := irrational_sqrt_two.ne_zero
  refine ⟨1,by simp,√2,by simp,1+√2,by simp,one_ne_zero,nz,?_,?_,?_⟩
  · rw [div_one]
    exact irrational_sqrt_two
  · rw [div_one]
    simpa only [Rat.cast_one] using irrational_sqrt_two.ratCast_add 1
  rw [add_div,div_self nz,one_div]
  simpa only [Rat.cast_one] using irrational_sqrt_two.inv.add_ratCast 1

#print axioms common_period
#print axioms two_periods
#print axioms explicit_pair
#print axioms explicit_triple

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
