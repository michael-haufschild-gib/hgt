import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Words

/-! # The charges actually used by the occupation test

The difference between two four-letter Fourier words has
height at most three. A fixed height saves a logarithmic factor
in the separation exponent. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
noncomputable section
open FiniteDates
open MeasureTheory
variable {K : ℕ}

def charges (K : ℕ) : Finset (Fin K → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-3) 3

theorem mem_charges (m : Fin K → ℤ) : m ∈ charges K ↔ ∀ i, |m i| ≤ 3 := by
  simp only [charges,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

theorem charges_size (K : ℕ) : (charges K).card = 7^K := by
  rw [charges,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
  norm_num
  rfl

def separated (S : Finset (Fin K)) (E : Fin K → ℝ) (δ : ℝ) : Prop :=
  ∀ m ∈ charges K, m ≠ 0 → (∀ i ∈ S, m i = 0) → δ ≤ |form E m|

def sectionAt {I : Type*} (K : ℕ) (E : I → ℝ) (δ : ℝ) : Prop :=
  ∃ (S : Finset (Fin K)) (f : Fin K → I), S.card ≤ K/8 ∧ separated S (E ∘ f) δ

theorem relabel {I J : Type*} (E : I → ℝ) (e : J ≃ I) (δ : ℝ) :
    sectionAt K (E ∘ e) δ ↔ sectionAt K E δ := by
  constructor
  · rintro ⟨S,f,hs,h⟩
    exact ⟨S,e ∘ f,hs,h⟩
  · rintro ⟨S,f,hs,h⟩
    exact ⟨S,e.symm ∘ f,hs,by simpa only [Function.comp_def,e.apply_symm_apply] using h⟩

theorem separated_approx (hK : 3 ≤ K) {S : Finset (Fin K)} {x y : Fin K → ℝ} {δ ε : ℝ}
    (h : separated S x (2*δ)) (ht : ∀ i, |y i-x i| ≤ ε)
    (he : (K:ℝ)^2*ε ≤ δ) : separated S y δ := by
  intro m hm hn hz
  have hgap : |form y m - form x m| ≤ δ := by
    unfold form
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have hb (i) : |(m i:ℝ)| ≤ (K:ℝ) := by
      exact_mod_cast (((mem_charges m).mp hm i).trans (by exact_mod_cast hK : (3:ℤ) ≤ K))
    calc
      _ ≤ ∑ _ : Fin K, (K:ℝ)*ε := by
        refine sum_le_sum fun i _ => ?_
        rw [←mul_sub,abs_mul]
        exact mul_le_mul (hb i) (ht i) (abs_nonneg _) (Nat.cast_nonneg K)
      _ ≤ δ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←pow_two]; exact he
  linarith only [abs_sub_abs_le_abs_sub (form x m) (form y m),
    (show |form x m-form y m| ≤ δ by rw [abs_sub_comm]; exact hgap),h m hm hn hz]

theorem measurable_section {X I : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [Fintype I] (K : ℕ) {E : X → I → ℝ} (h : Continuous E) (δ : ℝ) :
    MeasurableSet {x | sectionAt K (E x) δ} := by
  classical
  simp only [sectionAt,separated,Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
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

theorem word_gap {S : Finset (Fin K)} {E : Fin K → ℝ} {δ : ℝ} (hs : separated S E δ)
    {a b : Word (Kept S)} (hn : a ≠ b) :
    δ ≤ |FiniteDates.energy (fun i : Kept S => E i.val) b -
      FiniteDates.energy (fun i : Kept S => E i.val) a| := by
  let m : Fin K → ℤ := fun j => if h : j ∉ S then
    ((b ⟨j,h⟩).val:ℤ) - (a ⟨j,h⟩).val else 0
  have hmem : m ∈ charges K := by
    apply (mem_charges _).mpr
    intro i
    unfold m
    split
    · next hi =>
        have h₁ := (b ⟨i,hi⟩).isLt
        have h₂ := (a ⟨i,hi⟩).isLt
        exact abs_le.mpr ⟨by omega,by omega⟩
    · simp
  have hz (i) (hi : i ∈ S) : m i=0 := by simp [m,hi]
  have hne : m ≠ 0 := by
    intro hm
    apply hn
    funext i
    have hi := congrFun hm i.val
    simp only [m,dif_pos i.property,Pi.zero_apply] at hi
    change ((b i).val:ℤ) - (a i).val = 0 at hi
    exact Fin.ext (by omega)
  have he : form E m = FiniteDates.energy (fun i : Kept S => E i.val) b -
      FiniteDates.energy (fun i : Kept S => E i.val) a := by
    unfold form FiniteDates.energy
    rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S),
      sum_eq_zero (fun j _ => by rw [hz _ j.property,Int.cast_zero,zero_mul]),zero_add,
      ←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [m,dif_pos i.property,Int.cast_sub,Int.cast_natCast,sub_mul]
  exact he ▸ hs m hmem hne hz

#print axioms word_gap
#print axioms separated_approx

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
