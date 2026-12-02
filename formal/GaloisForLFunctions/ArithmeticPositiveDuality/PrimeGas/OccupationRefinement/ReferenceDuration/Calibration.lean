import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration.Stability
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.UniversalResponse.BornLaw

/-! # Inferring unnormalized amplitudes from relative survival probabilities -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration

open UniversalResponse

def weight (A : ℝ → ℂ) (x : ℝ) := ‖A x‖^2

/-- Survival population after normalizing the two outcomes of one prime. -/
def population (A : ℝ → ℂ) (x : ℝ) := weight A x / (weight A x + weight A (1-x))

/-- Every positive share divides some power of the balanced share. -/
theorem nonzero_on_shares {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0)
    {x : ℝ} (hx : x∈Shares) : A x≠0 := by
  have hh : (1/2:ℝ)∈Shares := ⟨by norm_num,by norm_num⟩
  have eqn := seq 1 ⟨zero_lt_one,le_rfl⟩ (1/2) hh
  rw [one_mul] at eqn
  have unit : A 1=1 := mul_right_cancel₀ half (eqn.symm.trans (one_mul _).symm)
  have powers (n : ℕ) : A ((1/2:ℝ)^n)=(A (1/2))^n := by
    induction n with
    | zero => simpa only [pow_zero] using unit
    | succ n ih =>
      rw [pow_succ,seq _ ⟨pow_pos hh.1 _,pow_le_one₀ hh.1.le hh.2⟩ _ hh,ih,pow_succ]
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one hx.1 (by norm_num : (1/2:ℝ)<1)
  let v := (1/2:ℝ)^n
  have ratio : v/x∈Shares := ⟨div_pos (pow_pos hh.1 n) hx.1,((div_lt_one hx.1).mpr small).le⟩
  have split := seq (v/x) ratio x hx
  rw [div_mul_cancel₀ _ hx.1.ne'] at split
  intro zero
  rw [zero,mul_zero] at split
  exact pow_ne_zero n half ((powers n).symm.trans split)

private theorem complement {x : ℝ} (hx : x∈interior) : 1-x∈interior :=
  ⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩

private theorem mass_positive {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0)
    {x : ℝ} (hx : x∈interior) : 0<weight A x+weight A (1-x) :=
  add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr (nonzero_on_shares seq half ⟨hx.1,hx.2.le⟩)) 2) (sq_nonneg _)

theorem population_stability {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) {ε : ℝ}
    (nonneg : 0≤ε) (test : ∀ x ∈ interior, referenceError (population A) x≤ε) (x : ℝ) (hx : x∈interior) :
    |population A x-x|≤2*ε := by
  apply stability _ _ nonneg test x hx
  · intro y hy
    have m := mass_positive seq half hy
    exact ⟨div_nonneg (sq_nonneg _) m.le,(div_le_one m).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩
  · intro y hy
    have m := mass_positive seq half hy
    rw [population,population,sub_sub_cancel,add_comm (weight A (1-y))]
    field_simp [m.ne']
    ring

/-- Relative populations recover the absolute modulus: the odds at share
$1/(1+y)$ cancel the amplitude common to the two outcomes. -/
private theorem recover {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0)
    (law : ∀ x ∈ interior, population A x=x) : born A := by
  intro y hy
  let v := 1/(1+y)
  have sumPos : 0<1+y := add_pos zero_lt_one hy.1
  have hv : v∈interior := ⟨one_div_pos.mpr sumPos,(div_lt_one sumPos).mpr (by linarith only [hy.1])⟩
  have comp : 1-v=y*v := by
    dsimp [v]
    field_simp [sumPos.ne']
    ring
  have w := law v hv
  have prod : weight A (y*v)=weight A y*weight A v := by
    rw [weight,seq y hy v ⟨hv.1,hv.2.le⟩,norm_mul,mul_pow]
    rfl
  have nonzero : weight A v≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (nonzero_on_shares seq half ⟨hv.1,hv.2.le⟩))
  have eqn := (div_eq_iff (mass_positive seq half hv).ne').mp w
  rw [comp,prod] at eqn
  change weight A v=1/(1+y)*(weight A v+weight A y*weight A v) at eqn
  field_simp [sumPos.ne'] at eqn
  exact (add_left_cancel eqn).symm

/-- A nonzero balanced reading and exact composition with one fixed half step recover
the Born rule for every share. The response need not be bounded or continuous. -/
theorem born_iff_reference (A : ℝ → ℂ) :
    (sequential A ∧ A (1/2)≠0 ∧ ∀ x ∈ interior, referenceError (population A) x=0) ↔
    sequential A ∧ born A := by
  constructor
  · rintro ⟨seq,half,test⟩
    refine ⟨seq,recover seq half (fun x hx => ?_)⟩
    have eqn := population_stability seq half (le_refl 0) (fun z hz => (test z hz).le) x hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero] using eqn))
  · rintro ⟨seq,bornA⟩
    have half : A (1/2)≠0 := by
      have h := bornA (1/2) ⟨by norm_num,by norm_num⟩
      intro zero
      norm_num [zero] at h
    have read (x : ℝ) (hx : x∈interior) : population A x=x := by
      have other := complement hx
      rw [population,weight,weight,bornA x ⟨hx.1,hx.2.le⟩,bornA (1-x) ⟨other.1,other.2.le⟩,
        add_sub_cancel,div_one]
    refine ⟨seq,half,fun x hx => ?_⟩
    have hh : x/2∈interior := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    rw [referenceError,read (x/2) hh,read x hx,sub_self,abs_zero]

/-- The stability factor is optimal even among sequential complex amplitudes,
as witnessed by the response assigning unit amplitude to every branch. -/
theorem optimal_response (C : ℝ) :
    (∀ A : ℝ → ℂ, sequential A → A (1/2)≠0 → ∀ ε : ℝ, 0≤ε →
      (∀ x ∈ interior, referenceError (population A) x≤ε) →
        ∀ x ∈ interior, |population A x-x|≤C*ε) ↔ 2≤C := by
  constructor
  · intro universal
    let A : ℝ → ℂ := fun _ => 1
    have seq : sequential A := fun _ _ _ _ => (one_mul _).symm
    have constant : population A=(fun _ => 1/2) := by
      funext x
      norm_num [A,population,weight]
    have quarter (x : ℝ) : referenceError (population A) x=1/4 := by
      rw [constant]
      norm_num [referenceError]
    have bound := universal A seq one_ne_zero (1/4) (by norm_num) (fun y _ => (quarter y).le)
    apply (optimal_factor C).mp
    intro x hx
    have h := bound x hx
    rw [constant] at h
    simpa only [←constant,quarter] using h
  · intro large A seq half ε nonneg test x hx
    exact (population_stability seq half nonneg test x hx).trans (mul_le_mul_of_nonneg_right large nonneg)

#print axioms population_stability
#print axioms born_iff_reference
#print axioms optimal_response

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration
