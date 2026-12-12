import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Area
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import GaloisForLFunctions.PrimeTorusTheory.TheEnergyOfASquaredWord

/-! # Integrated speeds and regular crossings

Partition each sheet into injective pieces. At a fixed height,
the multiplicity counts all sheets together, even if several
pass through that height at the same parameter. -/

namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Function ENNReal
variable {I : Type} [Fintype I]
open private cover from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Area

def Multiplicity (S : I → Set ℝ) (f : I → ℝ → ℝ) (N : ℕ) :=
  ∀ (u : ℝ) {J : Type} [Fintype J] (i : J → I) (t : J → ℝ),
    Function.Injective (fun j => (i j,t j)) → (∀ j, t j ∈ S (i j)) →
    (∀ j, f (i j) (t j)=u) → Fintype.card J ≤ N

omit [Fintype I] in
private theorem overlap {S : I → Set ℝ} {f : I → ℝ → ℝ} {N : ℕ}
    {U : I → ℕ → Set ℝ} (hd : ∀ i, Pairwise (Disjoint on U i))
    (hu : ∀ i k, U i k ⊆ S i) (hc : Multiplicity S f N) (y : ℝ) :
    ∑' p : I × ℕ, (f p.1 '' U p.1 p.2).indicator (fun _ => (1:ℝ≥0∞)) y ≤ N := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let J := s.filter fun p => y ∈ f p.1 '' U p.1 p.2
  have hj (p : J) : ∃ x ∈ U p.val.1 p.val.2, f p.val.1 x=y :=
    (Finset.mem_filter.mp p.property).2
  choose t ht he using hj
  have hin : Function.Injective (fun p : J => (p.val.1,t p)) := by
    intro p q hpq
    obtain ⟨h,h'⟩ := Prod.mk.inj hpq
    refine Subtype.ext (Prod.ext h ?_)
    by_contra hne
    have hx : t p ∈ U p.val.1 q.val.2 := by rw [h,h']; exact ht q
    exact disjoint_left.mp (hd _ hne) (ht p) hx
  have hcard := hc y (fun p : J => p.val.1) t hin (fun p => hu _ _ (ht p)) he
  simp only [Set.indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Fintype.card_coe] at hcard
  exact Nat.cast_le.mpr hcard

private theorem local_inj {f : ℝ → ℝ} {x a : ℝ}
    (h : HasStrictDerivAt f a x) (ha : a ≠ 0) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ InjOn f V := by
  have he := h.hasStrictFDerivAt_equiv ha
  let e := he.toOpenPartialHomeomorph f
  exact ⟨e.source,e.open_source,he.mem_toOpenPartialHomeomorph_source,e.injOn⟩

private theorem single {S : Set ℝ} {f v : ℝ → ℝ} (hs : MeasurableSet S)
    (h : ∀ t ∈ S, HasDerivAt f (v t) t) (hi : InjOn f S) :
    MeasurableSet (f '' S) ∧ (∫⁻ t in S, ENNReal.ofReal |v t|) = volume (f '' S) := by
  let A (t : ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (v t)
  have ha (t) (ht : t ∈ S) : HasFDerivWithinAt f (A t) S t :=
    (h t ht).hasFDerivAt.hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hs ha hi,?_⟩
  simpa only [A,ContinuousLinearMap.det_smulRight,ContinuousLinearMap.id_apply,one_mul]
    using lintegral_abs_det_fderiv_eq_addHaar_image volume hs ha hi

/-- The total variation restricted to a measurable height band. -/
theorem variation {S : I → Set ℝ} {T : Set ℝ} {f v : I → ℝ → ℝ} {N : ℕ}
    (hs : ∀ i, MeasurableSet (S i)) (ht : MeasurableSet T)
    (hf : ∀ i, MapsTo (f i) (S i) T)
    (ha : ∀ i t, t ∈ S i → HasStrictDerivAt (f i) (v i t) t)
    (hn : ∀ i t, t ∈ S i → v i t ≠ 0)
    (hc : Multiplicity S f N) :
    (∑ i, ∫⁻ t in S i, ENNReal.ofReal |v i t|) ≤ N * volume T := by
  choose U hm hi hd hu using fun i => cover (hs i) (f:=f i)
    (fun t ht' => local_inj (ha i t ht') (hn i t ht'))
  have hsub (i k) : U i k ⊆ S i := by rw [←hu i]; exact subset_iUnion _ k
  let B (p : I × ℕ) := f p.1 '' U p.1 p.2
  have hB (i k) := single (hm i k) (v:=v i)
    (fun t ht' => (ha i t (hsub i k ht')).hasDerivAt) (hi i k)
  have he (i) : (∫⁻ t in S i, ENNReal.ofReal |v i t|) =
      ∑' k, volume (B (i,k)) := by
    rw [←hu i,lintegral_iUnion (hm i) (hd i)]
    exact tsum_congr fun k => (hB i k).2
  have hb (p : I × ℕ) : volume (B p) =
      ∫⁻ y, (B p).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    rw [lintegral_indicator (hB p.1 p.2).1,setLIntegral_const,one_mul]
  simp_rw [he]
  have he' : (∑' i, ∑' k, volume (B (i,k))) = ∑ i, ∑' k, volume (B (i,k)) := by
    rw [tsum_fintype]
  rw [←he',←ENNReal.tsum_prod (f:=fun i k => volume (B (i,k)))]
  simp_rw [hb]
  rw [←lintegral_tsum (fun p : I × ℕ => (measurable_const.indicator (hB p.1 p.2).1).aemeasurable),
    ←setLIntegral_const,←lintegral_indicator ht]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    exact overlap hd hsub hc y
  have hny (p) : y ∉ B p := by
    rintro ⟨x,hx,rfl⟩
    exact hy (hf p.1 (hsub _ _ hx))
  rw [indicator_of_notMem hy]
  have hz (p : I × ℕ) :
      (f p.1 '' U p.1 p.2).indicator (fun _ => (1:ℝ≥0∞)) y = 0 :=
    indicator_of_notMem (hny p) _
  dsimp only
  rw [tsum_congr hz,tsum_zero]
end

/-! ## A measurable variation test on the regular locus

Difference quotients at a fixed sequence of increments provide
a measurable version even before taking a coordinate slice.
They agree with the classical velocity on analytic branches. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Function ENNReal
variable {I : Type} [Fintype I]

def hstep (j : ℕ) : ℝ := 1/((j:ℝ)+1)

theorem hstep_zero : Tendsto hstep atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun j => (show 0 < hstep j by unfold hstep; positivity).ne'⟩

def sampleSlope {X : Type} (move : X → ℝ → X) (f : X → ℝ) (x : X) :=
  liminf (fun j => (hstep j)⁻¹ • (f (move x (hstep j))-f x)) atTop

theorem sample_measurable {X : Type} [MeasurableSpace X] {move : X → ℝ → X}
    (hm : ∀ t, Measurable fun x => move x t) {f : X → ℝ} (hf : Measurable f) :
    Measurable (sampleSlope move f) := by
  unfold sampleSlope
  simp only [smul_eq_mul]
  exact Measurable.liminf fun j => measurable_const.mul ((hf.comp (hm (hstep j))).sub hf)

theorem sample_eq {f : ℝ → ℝ} {v x : ℝ} (h : HasDerivAt f v x) :
    sampleSlope (· + ·) f x = v :=
  ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp hstep_zero).liminf_eq

def active {X : Type} (move : X → ℝ → X) (S : Set X) (b : ℝ) (f : X → ℝ) :=
  S ∩ {x | |f x| ≤ b} ∩ {x | 0 < |sampleSlope move f x|}

def expense {X : Type} (move : X → ℝ → X) (S : Set X) (b : ℝ) (f : X → ℝ) (x : X) :=
  (active move S b f).indicator (fun y => |sampleSlope move f y|) x

theorem measurable_active {X : Type} [MeasurableSpace X] {move : X → ℝ → X}
    (hm : ∀ t, Measurable fun x => move x t) {S : Set X} (hs : MeasurableSet S)
    (b : ℝ) {f : X → ℝ} (hf : Measurable f) : MeasurableSet (active move S b f) :=
  (hs.inter (measurableSet_le hf.abs measurable_const)).inter
    (measurableSet_lt measurable_const (sample_measurable hm hf).abs)

theorem measurable_expense {X : Type} [MeasurableSpace X] {move : X → ℝ → X}
    (hm : ∀ t, Measurable fun x => move x t) {S : Set X} (hs : MeasurableSet S)
    (b : ℝ) {f : X → ℝ} (hf : Measurable f) : Measurable (expense move S b f) :=
  (sample_measurable hm hf).abs.indicator (measurable_active hm hs b hf)

theorem expense_nonneg {X : Type} (move : X → ℝ → X) (S : Set X) (b : ℝ) (f : X → ℝ)
    (x : X) : 0 ≤ expense move S b f x := by
  classical
  rw [expense,indicator_apply]
  split <;> positivity

theorem expense_at {X : Type} {move : X → ℝ → X} {S : Set X} {x : X} (hx : x ∈ S)
    (b : ℝ) (f : X → ℝ) :
    expense move S b f x = if |f x| ≤ b then |sampleSlope move f x| else 0 := by
  classical
  rw [expense,indicator_apply]
  by_cases h : sampleSlope move f x=0
  · simp [h]
  simp only [active,mem_inter_iff,mem_setOf_eq,hx,abs_pos.mpr h,true_and,and_true]

abbrev marked (S : Set ℝ) (b : ℝ) (f : ℝ → ℝ) := active (· + ·) S b f

theorem cost {S : Set ℝ} {b : ℝ} {f : I → ℝ → ℝ} {N : ℕ}
    (hs : MeasurableSet S) (hm : ∀ i, Measurable (f i))
    (ha : ∀ i, ∀ t ∈ S, AnalyticAt ℝ (f i) t)
    (hc : Multiplicity (fun i => marked S b (f i)) f N) :
    (∫⁻ t, ENNReal.ofReal (∑ i, expense (· + ·) S b (f i) t)) ≤
      (N:ℝ≥0∞) * ENNReal.ofReal (2*b) := by
  have hm' (u : ℝ) : Measurable (fun x : ℝ => x+u) := measurable_id.add measurable_const
  let A i := marked S b (f i)
  let v i := sampleSlope (· + ·) (f i)
  have hA (i) : MeasurableSet (A i) := measurable_active hm' hs b (hm i)
  have ht (i) : MapsTo (f i) (A i) (Icc (-b) b) := fun _ h => abs_le.mp h.1.2
  have hd (i t) (h : t ∈ A i) : HasStrictDerivAt (f i) (v i t) t := by
    have he := (ha i t h.1.1).hasStrictDerivAt
    dsimp only [v]
    rw [sample_eq he.hasDerivAt]
    exact he
  have hn (i t) (h : t ∈ A i) : v i t ≠ 0 := abs_pos.mp h.2
  have he (i) : (∫⁻ t, ENNReal.ofReal (expense (· + ·) S b (f i) t)) =
      ∫⁻ t in A i, ENNReal.ofReal |v i t| := by
    rw [←lintegral_indicator (hA i)]
    apply lintegral_congr
    intro t
    classical
    by_cases h : t ∈ A i
    · rw [indicator_of_mem h,expense,show active (· + ·) S b (f i)=A i from rfl,indicator_of_mem h]
    simp only [expense,show active (· + ·) S b (f i)=A i from rfl,indicator_of_notMem h,
      ENNReal.ofReal_zero]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => expense_nonneg ..)]
  rw [lintegral_finsetSum _ (fun i _ => (measurable_expense hm' hs b (hm i)).ennreal_ofReal)]
  simp_rw [he]
  apply (variation hA measurableSet_Icc ht hd hn hc).trans_eq
  rw [Real.volume_Icc,sub_neg_eq_add,two_mul]
end

/-! ## Measuring speed by bounded signed projections

A vector of norm at most one has a signed projection of size
at most four for most sign choices. The fourth moment prevents
the discarded choices from carrying all the derivative. -/

noncomputable section
open Finset Real
open GaloisForLFunctions.PrimeTorusTheory
variable {I : Type} [Fintype I]

def tests (I : Type) [Fintype I] := (range (Fintype.card I)).powerset

def readSign (S : Finset ℕ) (a : I → ℝ) :=
  ∑ i, sgn S ((Fintype.equivFin I) i).val * a i

def square (a : I → ℝ) := ∑ i, a i ^ 2

private def extension (a : I → ℝ) (n : ℕ) :=
  if h : n < Fintype.card I then a ((Fintype.equivFin I).symm ⟨n,h⟩) else 0

private theorem read_ext (a : I → ℝ) (S : Finset ℕ) :
    (∑ n ∈ range (Fintype.card I), sgn S n * extension a n) = readSign S a := by
  rw [←Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro i
  simp only [extension,dif_pos (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]

private theorem square_ext (a : I → ℝ) :
    (∑ n ∈ range (Fintype.card I), (extension a n)^2) = square a := by
  rw [←Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (Fintype.equivFin I)
  intro i
  simp only [extension,dif_pos (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]

theorem tests_card (I : Type) [Fintype I] : (tests I).card = 2 ^ Fintype.card I := by
  rw [tests,card_powerset,card_range]

theorem signed_square (a : I → ℝ) :
    (∑ S ∈ tests I, (readSign S a)^2) = ((tests I).card:ℝ) * square a := by
  have h := sum_powerset_sq (range (Fintype.card I)) (extension a)
  rw [tests_card,Nat.cast_pow,Nat.cast_ofNat]
  simpa only [tests,read_ext,square_ext,card_range] using h

theorem signed_four (a : I → ℝ) :
    (∑ S ∈ tests I, (readSign S a)^4) ≤ ((tests I).card:ℝ) * (3 * (square a)^2) := by
  have h := sum_powerset_four (range (Fintype.card I)) (extension a)
  rw [tests_card,Nat.cast_pow,Nat.cast_ofNat]
  simpa only [tests,read_ext,square_ext,card_range] using h

def clipped (x y : ℝ) := if |y| ≤ 4 then |x| else 0

private theorem truncate (x y b : ℝ) (hb : 0 ≤ b) :
    16*b^2*x^2 ≤ 64*b^3*clipped x y + x^4 + 4*b^4*y^2 := by
  unfold clipped
  split
  · by_cases h : |x| ≤ 4*b
    · have hl := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*b^2*|x| by positivity)
      nlinarith only [hl,congrArg (fun z => 16*b^2*z) (sq_abs x),
        pow_nonneg (abs_nonneg x) 4,show 0≤x^4 by positivity,show 0≤4*b^4*y^2 by positivity]
    have hz := (pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2)
    rw [sq_abs] at hz
    nlinarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg x),
      show 0≤64*b^3*|x| by positivity,show 0≤4*b^4*y^2 by positivity]
  next h =>
    have hz := pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 2
    rw [sq_abs] at hz
    nlinarith only [sq_nonneg (x^2-8*b^2),mul_le_mul_of_nonneg_left hz (show 0≤b^4 by positivity)]

/-- A sign average controls the Euclidean speed without a factor
depending on the number of entries. -/
theorem clip_speed (a y : I → ℝ) (hy : square y ≤ 1) :
    ((tests I).card:ℝ) * Real.sqrt (square a) ≤
      8 * ∑ S ∈ tests I, clipped (readSign S a) (readSign S y) := by
  let b := Real.sqrt (square a)
  let L := ∑ S ∈ tests I, clipped (readSign S a) (readSign S y)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : b^2 = square a := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hl : 0 ≤ L := sum_nonneg fun _ _ => by unfold clipped; split <;> positivity
  change _ * b ≤ 8*L
  rcases hb.eq_or_lt with hz|hp
  · rw [←hz,mul_zero]; positivity
  have h := sum_le_sum (s:=tests I) fun S _ => truncate (readSign S a) (readSign S y) b hb
  rw [←mul_sum,signed_square,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,signed_square] at h
  have hk := signed_four a
  rw [←hsq] at h hk
  apply le_of_mul_le_mul_left _ (show 0 < 8*b^3 by positivity)
  have hj := mul_le_mul_of_nonneg_left hy
    (show 0≤4*b^4*((tests I).card:ℝ) by positivity)
  unfold L
  linarith only [h,hk,hj,show 0 ≤ ((tests I).card:ℝ)*b^4 by positivity]
end

#print axioms variation
#print axioms cost
#print axioms clip_speed
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LevelCurves
