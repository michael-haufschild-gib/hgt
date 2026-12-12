import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.CircuitDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical

/-! # Field curvature at one ordered energy

The two adjacent partial sums give a convex function with slopes
bounded by twice the rank. Its second difference pays for the
phase error on that row in every direction at once. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks
noncomputable section
open Repulsion UniformResponse
variable {n : ℕ}
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open private time_bound loss testedEnergy from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.PhysicalReadings

def rank (j : Index n) := (preceding j).card+1

theorem rank_eq (j : Index n) : rank j=((eigenIndex _).symm j).val+1 := by
  rw [rank,preceding,card_map,Fin.card_Iio]

theorem rank_pos (j : Index n) : 0 < (rank j:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)

def potential (j : Index n) (x : Coeff n) := edgeEnergy {j} (energies x)

def gradient (j : Index n) (x : Coeff n) (l : PathLabel n) :=
  edgeEnergy {j} (localValue x l)

theorem gradient_le (j : Index n) (x : Coeff n) (l : PathLabel n) :
    |gradient j x l| ≤ 2*(rank j:ℝ) := by
  have h (S : Finset (Index n)) : |cutEnergy S (localValue x l)| ≤ (S.card:ℝ) := by
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=S) fun i _ =>
      local_bound x l i).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one]))
  have hj : j ∉ preceding j := fun h => lt_irrefl _ (mem_Iio.mp (mem_map_equiv.mp h))
  rw [gradient,edgeEnergy,sum_singleton]
  apply (abs_add_le ..).trans ((add_le_add (h _) (h _)).trans ?_)
  rw [card_insert_of_notMem hj,rank,Nat.cast_add,Nat.cast_one]
  linarith

private theorem comparison (j : Index n) (x y : Coeff n) :
    let U := (generator x).2.isHermitian.eigenvectorUnitary
    edgeEnergy {j} (diagonalEnergy U (generator y).val) ≤ potential j y := by
  intro U
  let B := generator y
  let r := (eigenIndex (Index n)).symm
  let p := normSqMatrix (U⁻¹*B.2.isHermitian.eigenvectorUnitary).val
  let e := B.2.isHermitian.eigenvalues
  have hS (i) : i ∈ preceding j ↔ r i < r j := mem_map_equiv.trans mem_Iio
  obtain ⟨hn,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp
    (normSqMatrix_mem_doublyStochastic_of_unitary (U⁻¹*B.2.isHermitian.eigenvectorUnitary).2)
  have h := row_gap_le_adjacent_cuts (p:=p) hn hr hc e _ j (fun hj => lt_irrefl _ ((hS j).mp hj))
    (fun i hi => B.2.isHermitian.eigenvalues₀_antitone ((hS i).mp hi).le)
    (fun i hi => B.2.isHermitian.eigenvalues₀_antitone (le_of_not_gt (fun h => hi ((hS i).mpr h))))
  have hh := (show 0 ≤ rowMean p (fun i => |e i-e j|) j from
    sum_nonneg fun i _ => mul_nonneg (hn _ _) (abs_nonneg _)).trans h
  rw [diagonalEnergy_spectral U (generator y).2.isHermitian]
  change edgeEnergy {j} (rowMean p e) ≤ edgeEnergy {j} e
  simp only [edgeEnergy,sum_singleton,cutEnergy]
  unfold cutDeficit at hh
  linarith only [hh]

private theorem linear (j : Index n) (x y : Coeff n) :
    ∑ l, gradient j x l*y l =
      edgeEnergy {j} (diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
        (generator y).val) := by
  simp only [gradient,edgeEnergy,sum_singleton,cutEnergy,diagonal_form,add_mul,sum_add_distrib,
    sum_mul]
  congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

theorem supporting (j : Index n) : UniformResponse.supports (potential j) (gradient j) := by
  intro x y
  have he : (∑ l, gradient j x l*x l)=potential j x := by
    rw [linear]
    have hh : diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
        (generator x).val = energies x := by
      funext i
      change (frame (generator x) (generator x).val i i).re = _
      rw [frame_self,levels,diagonal_apply_eq,Complex.ofReal_re]
      rfl
    rw [hh]; rfl
  simp only [mul_sub,sum_sub_distrib,he]
  linarith only [(linear j x y).le.trans (comparison j x y)]

theorem continuous_potential (j : Index n) : Continuous (potential j) := by
  let L := 2*(rank j:ℝ)
  have h (x y : Coeff n) : potential j x-potential j y ≤ ∑ l, L*|x l-y l| := by
    have he : (∑ l, gradient j x l*(x l-y l))= -∑ l, gradient j x l*(y l-x l) := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by rw [←mul_neg,neg_sub]
    apply le_trans (b:=∑ l, gradient j x l*(x l-y l))
    · linarith only [he,supporting j x y]
    apply sum_le_sum
    intro l _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (gradient_le ..) (abs_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous fun y : Coeff n => ∑ l, L*|y l-x l| :=
    continuous_finsetSum _ fun l _ => continuous_const.mul ((continuous_apply l).sub continuous_const).abs
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hb := hd hy
  simp only [Real.dist_eq,sub_self,abs_zero,mul_zero,sum_const_zero,sub_zero] at hb
  rw [Real.dist_eq]
  have hl := h x y
  simp_rw [abs_sub_comm (x _) (y _)] at hl
  exact (abs_sub_le_iff.mpr ⟨h y x,hl⟩).trans_lt ((le_abs_self _).trans_lt hb)

def bad (j : Index n) (Q : ℝ) :=
  {x : Coeff n | ∃ y, (rank j:ℝ)*Q*mass y^2 < rise (potential j) x y}

theorem bad_open (j : Index n) (Q : ℝ) : IsOpen (bad j Q) := by
  have hc := continuous_potential j
  simp only [bad,Set.setOf_exists,rise]
  exact isOpen_iUnion fun y => isOpen_lt continuous_const
    (((hc.comp (continuous_id.add continuous_const)).add
      (hc.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hc))

theorem row_tail (j : Index n) {Q : ℝ} (hq : 0 < Q) :
    (fieldLaw n).real (bad j Q) ≤ 384*((n+2:ℕ):ℝ)/Q := by
  have hj := rank_pos j
  refine (failure (continuous_potential j) (mul_pos hj hq) (gradient_le j) (supporting j)).trans ?_
  apply (mul_le_mul_of_nonneg_right (SpectralJets.MomentResponse.FiniteDates.field_count n)
    (by positivity : 0 ≤ 16*(2*(rank j:ℝ))/((rank j:ℝ)*Q))).trans_eq
  field_simp
  <;> ring

theorem predict {x : Coeff n} {j : Index n} {Q : ℝ} (h : x ∉ bad j Q)
    (y : Coeff n) (t : ℝ) :
    phaseError (generator x).2.isHermitian.eigenvectorUnitary (generator (x+y)) t j ≤
      2*|t| *((rank j:ℝ)*Q*mass y^2) := by
  let z : FieldPair n := fun i => (x i,y i)
  have hp : rotated 1 1 z = x+y := by funext i; simp [rotated,z]
  have hm : rotated 1 (-1) z = x-y := by funext i; simp [rotated,z,sub_eq_add_neg]
  have hu := time_bound {j} 1 1 z t
  rw [readingError,sum_singleton,loss,hp,hm,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (show rise (potential j) x y ≤ _ from
    le_of_not_gt fun h' => h ⟨y,h'⟩) (by positivity))

#print axioms row_tail
#print axioms predict

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks

/-! ## A single system of error bounds for every energy rank

Dyadic thresholds integrate the weak tail up to a finite cap.
The harmonic sum over the ordered levels costs only the qubit
count. Consequently a choice of populations can be made after
the field, the date and the perturbation have all been selected. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks
noncomputable section
open Repulsion UniformResponse
variable {n : ℕ}

private theorem harmonic (k : ℕ) :
    (∑ i ∈ Finset.range (2^k), 1/((i+1:ℕ):ℝ)) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    refine add_le_add ih ?_
    have hp : 0 < ((2^k:ℕ):ℝ) := by positivity
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^k), 1/((2^k:ℕ):ℝ) :=
        sum_le_sum fun i _ => one_div_le_one_div_of_le hp (Nat.cast_le.mpr (by omega))
      _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self hp.ne']

theorem harmonic_ranks (n : ℕ) :
    ∑ j : Index n, 1/(rank j:ℝ) ≤ 2*((n+2:ℕ):ℝ) := by
  have he : Fintype.card (Index n)=2^(n+2) := by simp [Index]
  rw [←(eigenIndex (Index n)).sum_comp]
  simp only [rank_eq,Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1/((i+1:ℕ):ℝ)),he]
  apply (harmonic (n+2)).trans
  have : (1:ℝ) ≤ (n+2:ℕ) := by exact_mod_cast (by omega : 1 ≤ n+2)
  linarith

def ticket (j : Index n) (i : ℕ) :=
  (bad j (2^i)).indicator (fun _ => (2:ℝ)^(i+1))

def weight (x : Coeff n) (j : Index n) :=
  1+∑ i ∈ Finset.range (16*(n+2)+1), ticket j i x

def total (x : Coeff n) := ∑ j, (1/(rank j:ℝ))*weight x j
def ceiling (n : ℕ) := (2:ℝ)^16*((n+2:ℕ):ℝ)^5

theorem ticket_nonneg (j : Index n) (i : ℕ) (x : Coeff n) : 0 ≤ ticket j i x := by
  unfold ticket
  by_cases hx : x ∈ bad j (2^i)
  · rw [Set.indicator_of_mem hx];positivity
  rw [Set.indicator_of_notMem hx]

theorem weight_pos (x : Coeff n) (j : Index n) : 0 < weight x j :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => ticket_nonneg ..)

theorem total_nonneg (x : Coeff n) : 0 ≤ total x :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (weight_pos _ _).le

private theorem ticket_integrable (j : Index n) (i : ℕ) :
    Integrable (ticket j i) (fieldLaw n) :=
  (integrable_const _).indicator (bad_open j _).measurableSet

private theorem ticket_mean (j : Index n) (i : ℕ) :
    (∫ x, ticket j i x ∂fieldLaw n) ≤ 768*((n+2:ℕ):ℝ) := by
  rw [ticket,integral_indicator_const _ (bad_open j _).measurableSet,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (row_tail j (by positivity : (0:ℝ) < 2^i))
    (by positivity : 0 ≤ (2:ℝ)^(i+1))).trans_eq
  rw [pow_succ]
  field_simp
  <;> ring

private theorem weight_integrable (j : Index n) :
    Integrable (fun x => weight x j) (fieldLaw n) :=
  (integrable_const _).add (integrable_finsetSum _ fun _ _ => ticket_integrable j _)

private theorem weight_mean (j : Index n) :
    (∫ x, weight x j ∂fieldLaw n) ≤ 2^15*((n+2:ℕ):ℝ)^2 := by
  let S := Finset.range (16*(n+2)+1)
  have h : (∫ x, ∑ i ∈ S, ticket j i x ∂fieldLaw n) ≤ ∑ _ ∈ S, 768*((n+2:ℕ):ℝ) := by
    rw [integral_finsetSum _ fun _ _ => ticket_integrable j _]
    exact sum_le_sum fun i _ => ticket_mean j i
  unfold weight
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun _ _ => ticket_integrable j _),
    integral_const,probReal_univ,one_smul]
  apply (add_le_add le_rfl h).trans
  rw [sum_const,nsmul_eq_mul,show S.card=16*(n+2)+1 from card_range _]
  push_cast
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

theorem total_integrable (n : ℕ) : Integrable total (fieldLaw n) :=
  integrable_finsetSum _ fun j _ => (weight_integrable j).const_mul _

theorem total_mean (n : ℕ) :
    (∫ x, total x ∂fieldLaw n) ≤ 2^16*((n+2:ℕ):ℝ)^3 := by
  unfold total
  rw [integral_finsetSum _ fun j _ => (weight_integrable j).const_mul _]
  simp_rw [integral_const_mul]
  apply (sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (weight_mean j)
    (by positivity : (0:ℝ) ≤ 1/(rank j:ℝ))).trans
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (harmonic_ranks n)
    (by positivity : 0 ≤ 2^15*((n+2:ℕ):ℝ)^2)).trans_eq (by ring)

theorem total_tail (n : ℕ) :
    fieldLaw n {x | ceiling n ≤ total x} ≤ ENNReal.ofReal (1/((n+2:ℕ):ℝ)^2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  have hc : 0 < ceiling n := by unfold ceiling;positivity
  apply le_of_mul_le_mul_left _ hc
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all (fieldLaw n) total_nonneg)
    (total_integrable n) (ceiling n)
  exact (h.trans (total_mean n)).trans_eq (by unfold ceiling;field_simp)

theorem gaussian_total :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, total (draw n ω) < ceiling n := by
  let S n := {x | ceiling n ≤ total x}
  let A n := draw n ⁻¹' S n
  have hb (n : ℕ) : pathPauliDisorderLaw (A n) ≤ ENNReal.ofReal (1/((n+2:ℕ):ℝ)^2) := by
    apply (Measure.le_map_apply (μ:=pathPauliDisorderLaw)
      (BlockDilations.prefix_measure n).measurable.aemeasurable (S n)).trans
    rw [(BlockDilations.prefix_measure n).map_eq]
    exact total_tail n
  have hs := (summable_nat_add_iff 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hav : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n in atTop, ω ∉ A n := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hb)
  filter_upwards [hav] with ω hw
  filter_upwards [hw] with n hn
  exact lt_of_not_ge hn

private theorem covered {x : Coeff n} (j : Index n) {i : ℕ} (hi : i ≤ 16*(n+2))
    (h : x ∈ bad j (2^i)) : (2:ℝ)^(i+1) ≤ weight x j := by
  have ht := single_le_sum (s:=Finset.range (16*(n+2)+1)) (f:=fun k => ticket j k x)
    (fun _ _ => ticket_nonneg ..) (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine le_trans ?_ (ht.trans (le_add_of_nonneg_left zero_le_one))
  rw [ticket,Set.indicator_of_mem h]

private theorem final_scale {x : Coeff n} (h : total x < ceiling n) (j : Index n) :
    x ∉ bad j (2^(16*(n+2))) := by
  intro hh
  have h₁ : weight x j < (rank j:ℝ)*ceiling n := by
    have h₂ : (1/(rank j:ℝ))*weight x j ≤ total x :=
      single_le_sum (fun i _ => mul_nonneg (by positivity) (weight_pos x i).le) (mem_univ j)
    rw [one_div] at h₂
    exact (inv_mul_lt_iff₀ (rank_pos j)).mp (h₂.trans_lt h)
  have hd : (rank j:ℝ) ≤ 2^(n+2) := by
    have hi : rank j ≤ Fintype.card (Index n) := by
      rw [rank_eq]; exact ((eigenIndex _).symm j).isLt
    simpa [Index] using (Nat.cast_le (α:=ℝ)).mpr hi
  have hk : ((n+2:ℕ):ℝ) ≤ 2^(n+2) := by exact_mod_cast Nat.lt_two_pow_self.le
  apply (lt_of_le_of_lt (covered j le_rfl hh) h₁).not_ge
  unfold ceiling
  refine (mul_le_mul hd (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 5) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [←pow_mul,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem charged {x : Coeff n} (h : total x < ceiling n) (j : Index n) :
    x ∉ bad j (weight x j) := by
  have aux (i : ℕ) (hi : i ≤ 16*(n+2)) (hx : x ∉ bad j (2^i)) :
      x ∉ bad j (weight x j) := by
    induction i with
    | zero =>
      rintro ⟨y,hy⟩
      have hu : (2:ℝ)^0 ≤ weight x j := by
        rw [pow_zero]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ticket_nonneg ..)
      exact hx ⟨y,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
        (rank_pos j).le) (sq_nonneg _)) hy⟩
    | succ i ih =>
      by_cases hm : x ∈ bad j (2^i)
      · rintro ⟨y,hy⟩
        have hu := covered j (by omega) hm
        exact hx ⟨y,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
          (rank_pos j).le) (sq_nonneg _)) hy⟩
      exact ih (by omega) hm
  exact aux _ le_rfl (final_scale h j)

/-- One weight per row works simultaneously over every coupling
displacement and all real dates. -/
theorem gaussian_ranks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∃ c : Index n → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j < ceiling n) ∧
      ∀ (y : Coeff n) (t : ℝ) (j : Index n), let x := draw n ω
        phaseError (generator x).2.isHermitian.eigenvectorUnitary (generator (x+y)) t j ≤
          2*|t| *mass y^2*(rank j:ℝ)^2*c j := by
  filter_upwards [gaussian_total] with ω hw
  filter_upwards [hw] with n hn
  let x := draw n ω
  refine ⟨fun j => 1/(rank j:ℝ)*weight x j,fun j => mul_nonneg (by positivity)
    (weight_pos ..).le,hn,?_⟩
  intro y t j
  apply (predict (charged hn j) y t).trans_eq
  have := rank_pos j
  dsimp only [x]
  field_simp

#print axioms total_tail
#print axioms charged
#print axioms gaussian_ranks

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks
