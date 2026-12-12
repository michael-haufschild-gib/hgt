import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Distance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Line
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Slicing
import Mathlib.Topology.Algebra.MvPolynomial

/-! # High-probability lower bounds from moderate Gaussian mass

For degree at most K², complex growth of order (BK)^(K²) on
an ℓ¹ ball of radius 10000K rules out a large sublevel set at
(cK)^(K²), once the polynomial exceeds (AK)^(K²) with probability
at least 1/(8K²) inside a fixed energy ball. The loss from A to c
is independent of K. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open Growth Filter ProbabilityTheory
variable {I : Type} [Fintype I] {K : ℕ} {p : MvPolynomial I ℂ} {A B : ℝ}

def value (p : MvPolynomial I ℂ) (x : I → ℝ) := ‖MvPolynomial.eval (fun i => (x i:ℂ)) p‖

omit [Fintype I] in
theorem continuous_value (p : MvPolynomial I ℂ) : Continuous (value p) := by
  have hc : Continuous (fun x : I → ℝ => fun i => (x i:ℂ)) := by fun_prop
  exact (p.continuous_eval.comp hc).norm

def good (p : MvPolynomial I ℂ) (K : ℕ) (A : ℝ) : Set (I → ℝ) :=
  {x | energy x < 1024*(K:ℝ) ∧ (A*K)^(K^2) < value p x}

theorem open_good (p : MvPolynomial I ℂ) (K : ℕ) (A : ℝ) : IsOpen (good p K A) :=
  (isOpen_lt energy_continuous continuous_const).inter (isOpen_lt continuous_const (continuous_value p))

def bounded (p : MvPolynomial I ℂ) (K : ℕ) (B : ℝ) : Prop :=
  ∀ z : I → ℂ, (∑ i, ‖z i‖) ≤ 10000*(K:ℝ) → ‖MvPolynomial.eval z p‖ ≤ (B*K)^(K^2)

def base (A B : ℝ) := depth 209 A B

theorem base_pos (hA : 0 < A) (hB : 0 < B) : 0 < base A B := depth_pos _ hA hB

private theorem scaled (hK : 2 ≤ K) (hB : 0 < B) :
    depth 209 (A*K) (B*K) = base A B * K := by
  have hp : 0 < (K:ℝ) := by positivity
  unfold base depth
  rw [mul_pow,mul_pow,pow_succ (K:ℝ) 209]
  field_simp

private theorem one_line [DecidableEq I] (hK : 2 ≤ K) (hl : 2 ≤ radius K)
    (hn : (Fintype.card I:ℝ) ≤ 12*(K:ℝ))
    (hA : 0 < A) (hB : 0 < B) (hd : p.totalDegree ≤ K^2) (hb : bounded p K B)
    {a : ℝ} (ha : |1-a| ≤ 1/(K:ℝ)) {x y g : I → ℝ}
    (hx : energy x ≤ 64*(K:ℝ)) (hy : y ∈ good p K A) (hg : energy g ≤ 64*(K:ℝ))
    (s : Finset I) (hs : (s.card:ℝ) ≤ (K:ℝ)/radius K^2) (he : ∀ i ∉ s, y i = x i) :
    ((Finset.range (K^5)).filter fun j =>
      value p (perturb K a x (step (mesh K j) (aim K a x y) g)) <
        (base A B*K)^(K^2)).card ≤ K^2 := by
  let z := perturb K a x g
  let q := along p (line z y)
  have hdeg : q.natDegree ≤ K^2 := (along_degree hd (line_degree z y)).trans_eq (Nat.mul_one _)
  have heq : (A*K)^(K^2) ≤ ‖q.eval 1‖ := by
    unfold q
    rw [eval_along]
    simp_rw [line_value,mul_one,add_sub_cancel]
    exact hy.2.le
  have hl' : 1 ≤ radius K := le_trans (by norm_num) hl
  have hdist := distance hK hl' hn ha hx hy.1.le hg s hs he
  have hh (w : ℂ) (hw : ‖w-1‖ = 2*radius K+4) : ‖q.eval w‖ ≤ (B*K)^(K^2) := by
    unfold q
    rw [eval_along]
    exact hb _ (disk hl' hn hy.1.le hdist hw)
  have h := grid (by omega : 1 ≤ K) hl' (mesh_power hl) q hdeg
    (by positivity : 0 < A*K) (by positivity : 0 < B*K) heq hh
  rw [scaled hK hB] at h
  apply le_trans _ h
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hj,?_⟩
  unfold q z
  rw [eval_along]
  simp_rw [step_line (by omega : 0 < K)]
  exact hj'

private theorem section_bound [DecidableEq I] (hK : 2 ≤ K) (hl : 2 ≤ radius K)
    (hn : Fintype.card I ≤ 12*K) (hA : 0 < A) (hB : 0 < B) (hd : p.totalDegree ≤ K^2)
    (hb : bounded p K B) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ha'' : |1-a| ≤ 1/(K:ℝ))
    (hG : (good p K A).Nonempty) (x : I → ℝ) (hx : energy x ≤ 64*(K:ℝ))
    (hc : changes hG x ≤ (K:ℝ)/radius K^2) :
    (law I).real {g | value p (perturb K a x g) < (base A B*K)^(K^2)} ≤
      Real.exp 2 * (2/(K:ℝ)^2) := by
  obtain ⟨s,hs,y,hy,he⟩ := achieve hG x
  let E := {g | value p (perturb K a x g) < (base A B*K)^(K^2)}
  have hp : Continuous (perturb K a x) := by unfold perturb; fun_prop
  have hm : MeasurableSet E :=
    measurableSet_lt ((continuous_value p).comp hp).measurable measurable_const
  apply average hK hn (aim K a x y) (aim_energy hK ha ha' hx hy.1.le) E hm
  intro g hg
  convert one_line hK hl (by exact_mod_cast hn) hA hB hd hb ha'' hx hy hg s (hs.le.trans hc) he
    using 3
  rfl

def factor := 2 + 2 * Real.exp 2

theorem factor_pos : 0 < factor := by unfold factor; positivity

private theorem rotation (hK : 2 ≤ K) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a^2+(1/(K:ℝ))^2=1 ∧ |1-a| ≤ 1/(K:ℝ) := by
  let b := 1/(K:ℝ)
  let a := Real.sqrt (1-b^2)
  have h₀ : 0 ≤ b := by unfold b; positivity
  have h₁ : b ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ K by omega))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : a^2 = 1-b^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ h₀ h₁))
  have h₂ : a ≤ 1 := by nlinarith only [he,sq_nonneg b]
  refine ⟨a,ha,h₂,by change a^2+b^2=1; rw [he,sub_add_cancel],?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
  change 1-a ≤ b
  nlinarith only [he,mul_nonneg h₀ (sub_nonneg.mpr h₁),ha,h₁]

/-- The same constants work for every polynomial and dimension
at each sufficiently large K. -/
theorem power :
    ∀ᶠ K : ℕ in atTop, ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 12*K →
      ∀ {p : MvPolynomial ι ℂ} {A B : ℝ}, 0 < A → 0 < B →
        p.totalDegree ≤ K^2 → bounded p K B → 1/(8*(K:ℝ)^2) ≤ (law ι).real (good p K A) →
        (law ι).real {x | value p x < (base A B*K)^(K^2)} ≤ factor*(1/(K:ℝ)^2) := by
  classical
  filter_upwards [distance_tail,radius_large.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2] with K ht hl hK
  intro ι _ hn p A B hA hB hd hb hg
  have hp : 0 < (K:ℝ) := by positivity
  have hG : (good p K A).Nonempty := by
    by_contra! h
    rw [h,measureReal_empty] at hg
    exact (by positivity : 0 < 1/(8*(K:ℝ)^2)).not_ge hg
  let S := {x : ι → ℝ | (K:ℝ)/radius K^2 < changes hG x}
  let T := {x : ι → ℝ | 64*(K:ℝ) ≤ energy x}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (changes_measurable hG (open_good ..))
  have hT : MeasurableSet T := measurableSet_le measurable_const energy_continuous.measurable
  have hs : (law ι).real S ≤ 1/(K:ℝ)^2 := ht hn _ hG (open_good ..) hg
  have hcost := (measureReal_union_le (μ:=law ι) S T).trans
    (add_le_add hs (outside (by omega) hn))
  obtain ⟨a,ha,ha',he,ha''⟩ := rotation hK
  apply le_trans (sliced a _ he _ (S ∪ T)
    (measurableSet_lt (continuous_value p).measurable measurable_const)
    (hS.union hT) (by positivity : 0 ≤ Real.exp 2 * (2/(K:ℝ)^2)) ?_)
  · apply (add_le_add hcost le_rfl).trans_eq
    unfold factor
    ring
  · intro x hx
    exact section_bound hK hl hn hA hB hd hb ha ha' ha'' hG x
      (le_of_not_ge (fun h => hx (Or.inr h))) (le_of_not_gt (fun h => hx (Or.inl h)))

#print axioms power

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
