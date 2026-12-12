import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Detecting a separated part of a finite spectrum

A single list of levels works for all charges with coefficients in
the given interval. No labeling rule enters the definition. -/

open Finset MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
noncomputable section
variable {K : ℕ}

def scale (K : ℕ) : ℝ := 1 / (K:ℝ)^(8*K)

def band (K : ℕ) : Finset (Fin K → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K:ℤ)) (K:ℤ)

theorem mem_band (m : Fin K → ℤ) : m ∈ band K ↔ ∀ i, |m i| ≤ (K:ℤ) := by
  simp only [band,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

theorem band_size (K : ℕ) : (band K).card = (2*K+1)^K := by
  rw [band,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
  congr 1
  omega

def form (E : Fin K → ℝ) (m : Fin K → ℤ) := ∑ i, (m i:ℝ)*E i

def spaced (S : Finset (Fin K)) (E : Fin K → ℝ) (δ : ℝ) : Prop :=
  ∀ m ∈ band K, m ≠ 0 → (∀ i ∈ S, m i = 0) → δ ≤ |form E m|

/-- Some K slots, of which at most K/8 are unused. Repeated labels are
allowed in unused slots. The charge test excludes repeats elsewhere. -/
def rich {I : Type*} (K : ℕ) (E : I → ℝ) (δ : ℝ) : Prop :=
  ∃ (S : Finset (Fin K)) (f : Fin K → I), S.card ≤ K/8 ∧ spaced S (E ∘ f) δ

theorem rich_relabel {I J : Type*} (E : I → ℝ) (e : J ≃ I) (δ : ℝ) :
    rich K (E ∘ e) δ ↔ rich K E δ := by
  constructor
  · rintro ⟨S,f,hs,h⟩
    exact ⟨S,e ∘ f,hs,h⟩
  · rintro ⟨S,f,hs,h⟩
    exact ⟨S,e.symm ∘ f,hs,by simpa only [Function.comp_def,e.apply_symm_apply] using h⟩

theorem spaced_approx {S : Finset (Fin K)} {x y : Fin K → ℝ} {δ ε : ℝ}
    (h : spaced S x (2*δ)) (ht : ∀ i, |y i-x i| ≤ ε)
    (he : (K:ℝ)^2*ε ≤ δ) : spaced S y δ := by
  intro m hm hn hz
  have hgap : |form y m - form x m| ≤ δ := by
    unfold form
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Fin K, (K:ℝ)*ε := by
        refine sum_le_sum fun i _ => ?_
        rw [←mul_sub,abs_mul]
        have hi : |(m i:ℝ)| ≤ K := by exact_mod_cast (mem_band m |>.mp hm i)
        exact mul_le_mul hi (ht i) (abs_nonneg _) (Nat.cast_nonneg K)
      _ ≤ δ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←pow_two]; exact he
  have hp := h m hm hn hz
  linarith only [abs_sub_abs_le_abs_sub (form x m) (form y m),
    (show |form x m-form y m| ≤ δ by rw [abs_sub_comm]; exact hgap),hp]

theorem rich_measurable {X I : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [Fintype I] (K : ℕ) {E : X → I → ℝ} (h : Continuous E) (δ : ℝ) :
    MeasurableSet {x | rich K (E x) δ} := by
  classical
  simp only [rich,spaced,Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.iUnion
  intro S
  apply MeasurableSet.iUnion
  intro f
  have hs : MeasurableSet {x : X | S.card ≤ K/8} := by
    by_cases hS : S.card ≤ K/8 <;> simp [hS]
  refine hs.inter ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have hc : Continuous (fun x => form (E x ∘ f) m) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply (f i)).comp h))
  exact (isClosed_le continuous_const hc.abs).measurableSet

theorem scale_pos (K : ℕ) : 0 < scale K := by
  by_cases h : K = 0
  · simp [scale,h]
  · unfold scale
    positivity

theorem scale_le (h : 1 ≤ K) : scale K ≤ 1 := by
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast h
  exact div_le_self zero_le_one (one_le_pow₀ hK)

theorem charge_price (h : 3 ≤ K) :
    (2*(K:ℝ)+1)^K * (2*scale K) ≤ 1/(K:ℝ)^2 := by
  have hK : 3 ≤ (K:ℝ) := by exact_mod_cast h
  have hk : 1 ≤ (K:ℝ) := by linarith only [hK]
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hk
  have hb : 2*(K:ℝ)+1 ≤ (K:ℝ)^2 := by
    nlinarith only [hK,mul_nonneg (sub_nonneg.mpr hK) hp.le]
  rw [scale,←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ ((K:ℝ)^2)^K * K * (K:ℝ)^2 := by gcongr; linarith only [hK]
    _ = (K:ℝ)^(2*K+1+2) := by rw [pow_add _ (2*K+1) 2,pow_succ _ (2*K),pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hk (by omega)

theorem rotation_price (h : 3 ≤ K) {m : ℝ} (hm : m ≤ 12*K) :
    4*(scale K^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(scale K^19/(K:ℝ)^2) ≤ 1/(K:ℝ)^2 := by
  have hK : 3 ≤ (K:ℝ) := by exact_mod_cast h
  have hk : 1 ≤ (K:ℝ) := by linarith only [hK]
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hk
  have hs : Real.sqrt m ≤ (K:ℝ)^2 := by
    apply (Real.sqrt_le_iff).mpr
    rw [←pow_mul]
    have h3 := pow_le_pow_left₀ (by norm_num) hK 3
    constructor
    · positivity
    · rw [show 2*2 = 3+1 by rfl,pow_succ]
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith only [h3]) hp.le)
  have hr := scale_pos K
  have he : 4*(scale K^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(scale K^19/(K:ℝ)^2) =
      4*((2:ℝ)^K)^2*Real.sqrt m*(K:ℝ)^2 * scale K := by field_simp
  rw [he,scale,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (K:ℝ)^2*((K:ℝ)^K)^2*(K:ℝ)^2*(K:ℝ)^2*(K:ℝ)^2 := by
      have hx : 4 ≤ (K:ℝ)^2 := by nlinarith only [hK]
      have h₂ : 2 ≤ (K:ℝ) := by linarith only [hK]
      gcongr
    _ = (K:ℝ)^(2+K*2+2+2+2) := by rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    _ ≤ _ := pow_le_pow_right₀ hk (by omega)

def record (K : ℕ) : ℝ := (K:ℝ)^(160*K)

/-- On a record of this length, the spectral gap pays the cardinality
of the entire product Fourier expansion. -/
theorem record_price (h : 3 ≤ K) {d : ℕ} (hd : d ≤ K) {T : ℝ} (ht : record K ≤ T) :
    2*((4:ℝ)^d)^2 ≤ T*(scale K)^19 := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hk
  have hr : record K*(scale K)^19 = (K:ℝ)^(8*K) := by
    rw [record,scale,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
      div_eq_iff (by positivity),←pow_add]
    congr 1
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (pow_pos (scale_pos K) 19).le)
  rw [hr]
  have h₂ : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
  have h₄ : 4 ≤ (K:ℝ)^2 := by nlinarith only [h₂]
  calc
    _ ≤ (K:ℝ) * (((K:ℝ)^2)^d)^2 := by gcongr
    _ = (K:ℝ)^(2*d*2+1) := by rw [pow_succ' (K:ℝ) (2*d*2),pow_mul _ (2*d),pow_mul _ 2]
    _ ≤ _ := pow_le_pow_right₀ hk (by omega)

#print axioms spaced_approx
#print axioms charge_price
#print axioms rotation_price
#print axioms record_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
