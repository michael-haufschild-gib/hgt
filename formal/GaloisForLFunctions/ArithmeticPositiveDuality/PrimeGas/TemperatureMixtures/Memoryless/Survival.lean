import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Law
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Identifying waiting-time laws from rational subdivisions -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
open Set MeasureTheory

/-- Attenuation of prime two after an additional inverse temperature of `t`. -/
def cut (t : ℝ) := Real.exp (-t * energy 2)

def event (t : ℝ) : Set Level := {r | r.val < cut t}

/-- Probability that the waiting time exceeds `t`; zero attenuation includes infinite waiting. -/
def survival (μ : Law) (t : ℝ) := (μ : Measure Level).real (event t)

def HasMemorylessLaw (μ : Law) : Prop :=
  ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → survival μ (t+u) = survival μ t * survival μ u

/-- Equal subdivisions of a positive integer duration. -/
def GridLaw (μ : Law) : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → survival μ ((k:ℝ)/m)^m = survival μ 1^k

theorem survival_mem (μ : Law) (t : ℝ) : survival μ t ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

theorem grid_of_memoryless {μ : Law} (h : HasMemorylessLaw μ) : GridLaw μ := by
  have iter (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : 0 < n) :
      survival μ ((n:ℝ)*t) = survival μ t ^ n := by
    induction n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n ih =>
      rcases n with _ | j
      · simp
      · rw [Nat.cast_succ (j+1),add_mul,one_mul,h _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht,
          ih (Nat.succ_pos _),pow_succ _ (j+1)]
  intro k m hk hm
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← iter _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) m hm,
    ← iter 1 zero_le_one k hk,mul_one,mul_comm (m:ℝ),div_mul_cancel₀ _ hm']

theorem cut_strictAnti : StrictAnti cut := fun _ _ h =>
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) log_two_pos)

private def timeAt (x : ℝ) := -Real.log x / energy 2

private theorem cut_timeAt {x : ℝ} (hx : 0 < x) : cut (timeAt x) = x := by
  rw [cut,timeAt,neg_div,neg_neg,div_mul_cancel₀ _ log_two_pos.ne',Real.exp_log hx]

theorem measurable_event (t : ℝ) : MeasurableSet (event t) :=
  measurableSet_lt measurable_subtype_coe measurable_const

private theorem event_subset {t u : ℝ} (h : t ≤ u) : event u ⊆ event t :=
  fun _ hr => lt_of_lt_of_le hr (cut_strictAnti.antitone h)

/-- Strict survival events can be exhausted from larger rational times, even at an atom. -/
private theorem event_union (t : ℝ) :
    event t = ⋃ q : {q : ℚ // t < (q:ℝ)}, event (q.val:ℝ) := by
  ext r
  constructor
  · intro hr
    let y := (r.val+cut t)/2
    have hlow : r.val < y := by dsimp only [y]; linarith only [show r.val < cut t from hr]
    have hhigh : y < cut t := by dsimp only [y]; linarith only [show r.val < cut t from hr]
    have inv := cut_timeAt (r.property.1.trans_lt hlow)
    have ht : t < timeAt y := by
      by_contra! h
      exact hhigh.not_ge (inv ▸ cut_strictAnti.antitone h)
    obtain ⟨q,htq,hqy⟩ := exists_rat_btwn ht
    apply mem_iUnion.mpr ⟨⟨q,htq⟩,?_⟩
    exact hlow.trans (inv ▸ cut_strictAnti hqy)
  · intro hr
    obtain ⟨q,hq⟩ := mem_iUnion.mp hr
    exact event_subset q.property.le hq

private theorem measure_eq_of_grid {μ ν : Law} (hμ : GridLaw μ) (hν : GridLaw ν)
    (h : survival μ 1 = survival ν 1) (q : ℚ) (hq : 0 < q) :
    (μ : Measure Level) (event (q:ℝ)) = (ν : Measure Level) (event (q:ℝ)) := by
  have num : 0 ≤ q.num := Rat.num_nonneg.mpr hq.le
  have kn : 0 < q.num.toNat := by
    have hn := Rat.num_nonneg.mpr hq.le
    have nz : q.num ≠ 0 := fun h => hq.ne' (by rw [← Rat.num_div_den q,h]; simp)
    omega
  have quot : (q:ℝ) = (q.num.toNat:ℝ)/q.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg num).symm
  have same := (hμ _ _ kn q.den_pos).trans ((congrArg (fun a : ℝ => a^q.num.toNat) h).trans
    (hν _ _ kn q.den_pos).symm)
  rw [← quot] at same
  have eqv := (pow_left_inj₀ (survival_mem μ _).1 (survival_mem ν _).1 q.den_pos.ne').mp same
  simpa only [survival,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal eqv

/-- Among laws satisfying the rational subdivision identities, one survival probability
determines the entire attenuation distribution, including its endpoint masses. -/
theorem determined {μ ν : Law} (hμ : GridLaw μ) (hν : GridLaw ν)
    (h : survival μ 1 = survival ν 1) : μ = ν := by
  have eqv (t : ℝ) (ht : 0 ≤ t) :
      (μ : Measure Level) (event t) = (ν : Measure Level) (event t) := by
    have hd : Directed (· ⊆ ·) (fun q : {q : ℚ // t < (q:ℝ)} => event (q.val:ℝ)) := by
      intro i j
      rcases le_total (i.val:ℝ) (j.val:ℝ) with hij | hji
      · exact ⟨i,Subset.rfl,event_subset hij⟩
      · exact ⟨j,event_subset hji,Subset.rfl⟩
    rw [event_union t,hd.measure_iUnion,hd.measure_iUnion]
    apply iSup_congr
    intro q
    exact measure_eq_of_grid hμ hν h q.val (by exact_mod_cast ht.trans_lt q.property)
  apply Subtype.ext
  change (μ : Measure Level) = (ν : Measure Level)
  apply Measure.ext_of_Ici (μ : Measure Level) (ν : Measure Level)
  intro x
  have ray : (μ : Measure Level) (Iio x) = (ν : Measure Level) (Iio x) := by
    rcases x.property.1.eq_or_lt with hx | hx
    · have empty : Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr =>
        (hx ▸ r.property.1 : x.val ≤ r.val).not_gt hr
      rw [empty,measure_empty,measure_empty]
    · have ray_eq : Iio x = event (timeAt x.val) := by
        ext r
        change r.val < x.val ↔ r.val < cut (timeAt x.val)
        rw [cut_timeAt hx]
      rw [ray_eq]
      exact eqv _ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.le x.property.2)) log_two_pos.le)
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,measure_univ,ray]

#print axioms determined
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
