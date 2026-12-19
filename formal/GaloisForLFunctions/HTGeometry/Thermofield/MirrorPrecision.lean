import GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
import GaloisForLFunctions.HilbertMetric.Kernels.FinitePrecision

/-!
# Precision and pole order in one thermal matrix entry

A single real normalized coordinate gives a physical entry tᵈ times
that coordinate. For a prescribed monomial tᵐ with m < d, the first
failed tolerance has order m+1. The maximum magnitude across the actual
thermal channels is t⁻⁽ᵈ⁻ᵐ⁾. Their two orders always add to d+1.
-/

open Filter Topology Module
open scoped RealInnerProductSpace
open HilbertMetric.AnalyticResponse
open HTGeometry.ConstraintRelativity.Continuation

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
noncomputable section

/-- Physical reading of the real component of a single normalized entry. -/
def row (d : ℕ) : Unit → ℝ → ℝ := fun _ t => t^d

def datum (m : ℕ) := (shift Unit ^ m) (unitReading ())

theorem datum_apply (m : ℕ) (i : Unit) (t : ℝ) : (datum m).val i t = t^m := by
  cases i
  rw [datum,shift_pow]
  simp [unitReading]

theorem lift_entry (d m : ℕ) : datum m ∈ realized (row d) ↔ d ≤ m := by
  constructor
  · rintro ⟨g,hg,he⟩
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have e : (fun t : ℝ => t^(1+k) * g t) =ᶠ[𝓝[≠] (0:ℝ)] fun _ => 1 := by
      filter_upwards [he,self_mem_nhdsWithin] with t et ht
      have eq : ⟪row d () t,g t⟫ = (datum m).val () t := et () (Finset.mem_univ _)
      rw [Real.inner_apply,row,datum_apply,hk,Nat.succ_eq_add_one,add_assoc,pow_add,mul_assoc] at eq
      apply mul_left_cancel₀ (pow_ne_zero m (Set.mem_compl_singleton_iff.mp ht))
      rw [eq,mul_one]
    have ht : ContinuousAt (fun t : ℝ => t^(1+k) * g t) 0 :=
      (continuousAt_id.pow _).mul hg.continuousAt
    have hx := tendsto_nhds_unique_of_eventuallyEq
      (ht.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds e
    simp only [zero_pow (by omega : 1+k ≠ 0),zero_mul,zero_ne_one] at hx
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨fun t => t^k,analyticAt_id.pow k,Eventually.of_forall fun t i _ => ?_⟩
    change ⟪row d i t,t^k⟫ = (datum (d+k)).val i t
    rw [Real.inner_apply,datum_apply,pow_add]
    rfl

theorem uniform_entry (d n : ℕ) : Uniform (row d) n ↔ d ≤ n := by
  rw [uniform_on_units]
  exact ⟨fun h => (lift_entry d n).mp (h ()),fun h i => by
    cases i; exact (lift_entry d n).mpr h⟩

theorem entry_memory (d m n : ℕ) :
    retains (single (shift Unit)) (realized (row d)) (datum m) n ↔ m < d ∧ m < n := by
  cases d with
  | zero =>
    refine iff_of_false ?_ (by omega)
    rintro ⟨_,h,_,he,_⟩
    exact he (h ((lift_entry _ _).mpr (Nat.zero_le _)))
  | succ d =>
    obtain ⟨i,_,hi⟩ := sharp_tradeoff ((uniform_entry (d+1) (d+1)).mpr le_rfl)
      (mt (uniform_entry (d+1) d).mp (Nat.not_succ_le_self d))
    cases i
    rw [datum,hi,Nat.lt_succ_iff]

theorem tolerance (d m n : ℕ) :
    Approximable (row d) (datum m) n ↔ d ≤ m ∨ n ≤ m := by
  have h := entry_memory d m n
  rw [memory_iff_precision (row d) (fun _ => analyticAt_id.pow d)] at h
  exact (not_iff_not.mp (by rw [h]; omega))

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]
  {r : κ → ι → ℕ} {d : ι → ι → ℕ}

/-- Exact worst amplitude across all physical readings. -/
theorem Presents.peak (h : Presents r d) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (A : Matrix ι ι ℂ) (i j : ι) :
    IsGreatest (Set.range fun q => ‖channel r t A q i j‖) (‖A i j‖ / t ^ d i j) := by
  constructor
  · obtain ⟨q,hq⟩ := h.visible i j
    refine ⟨q,?_⟩
    rw [h.channel_normal ht]
    simp only [chart,hq,pow_zero,one_mul,normal,norm_div,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  · rintro _ ⟨q,rfl⟩
    exact ((h.bound ht ht' A i j _).mpr
      (div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')).symm.le) q

/-- The physical pole order and the first failed precision add to d+1. -/
theorem Presents.precision (h : Presents r d) (i j : ι) {m : ℕ} (hm : m < d i j) :
    (∀ n, retains (single (shift Unit)) (realized (row (d i j))) (datum m) n ↔ m+1 ≤ n) ∧
    (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ A : Matrix ι ι ℂ, A i j = (t : ℂ)^m →
      IsGreatest (Set.range fun q => ‖channel r t A q i j‖) (t ^ (d i j - m))⁻¹) ∧
    (m+1) + (d i j - m) = d i j + 1 := by
  refine ⟨fun n => by rw [entry_memory,and_iff_right hm]; rfl, ?_, by omega⟩
  intro t ht ht' A ha
  have e := h.peak ht ht' A i j
  rw [ha,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at e
  rwa [pow_sub₀ _ ht.ne' hm.le,← div_eq_mul_inv,inv_div]

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
