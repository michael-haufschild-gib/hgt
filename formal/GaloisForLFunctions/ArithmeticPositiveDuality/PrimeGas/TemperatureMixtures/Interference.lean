import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Partition

/-! # Adjacent-shell interference for thermal mixtures and classification of independent draws -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open Finset Set OccupationRefinement.NormalizedTrace

private def oddShell (k : ℕ) := (2*k).succPNat
private def evenShell (k : ℕ) := (2*k+1).succPNat

def difference (μ : Law) (s : ℂ) (k : ℕ) := dampedHeat μ s (oddShell k)-dampedHeat μ s (evenShell k)

def pairedDomain (μ : Law) (s : ℂ) := Summable fun k => ‖difference μ s k‖

def pairedOperator (μ : Law) (s : ℂ) (h : pairedDomain μ s) := diagonal _ h

private theorem odd_le (k : ℕ) : oddShell k ≤ evenShell k := by
  change 2*k+1 ≤ (2*k+1)+1; omega

private theorem even_le (k : ℕ) : evenShell k ≤ oddShell (k+1) := by
  change (2*k+1)+1 ≤ 2*(k+1)+1; omega

/-- Drops across the disjoint odd-even pairs sum to at most the total available attenuation. -/
private theorem drops (μ : Law) : Summable (fun k => weight μ (oddShell k)-weight μ (evenShell k)) := by
  have partial_bound (N : ℕ) : ∑ k ∈ range N, (weight μ (oddShell k)-weight μ (evenShell k)) ≤
      weight μ (oddShell 0)-weight μ (oddShell N) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,weight_antitone μ (even_le k)]
  apply summable_of_sum_range_le (fun k => sub_nonneg.mpr (weight_antitone μ (odd_le k)))
    (c := weight μ (oddShell 0))
  exact fun N => (partial_bound N).trans (sub_le_self _ (weight_mem μ _).1)

/-- Even a dispersed mixture has trace-class paired interference throughout Re(s)>0. -/
theorem paired_base (μ : Law) (s : ℂ) (hs : 0<s.re) : pairedDomain μ s := by
  have orig : Summable (fun k => ‖adjacentDifference s k‖) := by
    simp only [adjacentDifference_eq]
    exact (RiemannGaussian.summable_pairedEtaCoreSummand hs).norm
  apply (orig.add (drops μ)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  let o := oddShell k
  let e := evenShell k
  have attenuation : ‖heat s e‖ ≤ 1 := by
    rw [norm_heat,neg_mul,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs.le (Real.log_nonneg (by exact_mod_cast e.property)))
  have drop := sub_nonneg.mpr (weight_antitone μ (odd_le k))
  have expansion : difference μ s k = (weight μ o : ℂ)*adjacentDifference s k +
      ((weight μ o-weight μ e:ℝ):ℂ)*heat s e := by
    rw [difference,dampedHeat,dampedHeat,adjacentDifference,overlap_eq_heat,overlap_eq_heat,Complex.ofReal_sub]
    change _ = _*(heat s o-heat s e)+_
    ring
  rw [expansion]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_mem μ o).1,
    Real.norm_of_nonneg (show 0 ≤ weight μ o-weight μ e from drop)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (weight_mem μ o).2)
    (mul_le_of_le_one_right drop attenuation)

theorem shifted_difference (r : Level) (hr : 0<r.val) (s : ℂ) (k : ℕ) :
    difference (single r) s k = adjacentDifference (s+(temperature r:ℂ)) k := by
  rw [difference,single_heat r hr,single_heat r hr,adjacentDifference,overlap_eq_heat,overlap_eq_heat]
  rfl

theorem shifted_paired_domain (r : Level) (hr : 0<r.val) (s : ℂ) (hs : 0 < (s+(temperature r:ℂ)).re) :
    pairedDomain (single r) s := by
  simp only [pairedDomain,shifted_difference r hr,adjacentDifference_eq]
  exact (RiemannGaussian.summable_pairedEtaCoreSummand hs).norm

/-- The same translation that moves the split isometry line moves all strip zeros of the interference trace. -/
theorem shifted_zeros (r : Level) (hr : 0<r.val) (s : ℂ)
    (hs : 0 < (s+(temperature r:ℂ)).re ∧ (s+(temperature r:ℂ)).re < 1) :
    ContinuousLinearMap.opTrace (pairedOperator (single r) s (shifted_paired_domain r hr s hs.1)) = 0 ↔
      riemannZeta (s+(temperature r:ℂ)) = 0 := by
  let z : OpenStrip := ⟨s+(temperature r:ℂ),hs⟩
  have same : pairedOperator (single r) s (shifted_paired_domain r hr s hs.1) =
      adjacentOperator ⟨z.val,z.property.1⟩ := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext k
    rw [pairedOperator,diagonal_apply,shifted_difference r hr,adjacentOperator_apply]
  rw [same]
  exact adjacentTrace_zero_iff z

theorem vacuum_difference (s : ℂ) (k : ℕ) :
    difference (single vacuum) s k = if k=0 then 1 else 0 := by
  have even_ne : evenShell k ≠ 1 := by
    intro h
    have e := congrArg PNat.val h
    change (2*k+1)+1=1 at e
    omega
  rw [difference,vacuum_heat,vacuum_heat,if_neg even_ne,sub_zero]
  by_cases hk : k=0
  · subst k; rfl
  · have odd_ne : oddShell k ≠ 1 := by
      intro h
      have e := congrArg PNat.val h
      change 2*k+1=1 at e
      omega
    rw [if_neg odd_ne,if_neg hk]

/-- At the endpoint only the first adjacent pair survives, so the interference trace never vanishes. -/
theorem vacuum_interference (s : ℂ) : ∃ h : pairedDomain (single vacuum) s,
    ContinuousLinearMap.opTrace (pairedOperator (single vacuum) s h) = 1 := by
  have one := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have h : HasSum (difference (single vacuum) s) 1 := one.congr_fun (vacuum_difference s)
  refine ⟨h.summable.norm,?_⟩
  rw [pairedOperator,diagonal_trace,h.tsum_eq]

/-- Every finite thermal shift preserves the equivalence between RH and the zero-to-isometry implication. -/
theorem translated_rh (r : Level) (hr : 0 < r.val) :
    RiemannHypothesis ↔ ∀ (s : ℂ) (hs : 0 < (s+(temperature r:ℂ)).re ∧ (s+(temperature r:ℂ)).re < 1),
      ContinuousLinearMap.opTrace (pairedOperator (single r) s (shifted_paired_domain r hr s hs.1)) = 0 →
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = wave (single r) s f x := by
  constructor
  · intro rh s hs hz
    let z : OpenStrip := ⟨s+(temperature r:ℂ),hs⟩
    have root := (shifted_zeros r hr s hs).mp hz
    have raw := (rh_iff_trace_zero_forces_isometry.mp rh) z ((adjacentTrace_zero_iff z).mpr root)
    have line := (split_isometric_iff _).mp raw
    change (s+(temperature r:ℂ)).re=1/2 at line
    rw [Complex.add_re,Complex.ofReal_re] at line
    exact (shifted_isometry r hr s).mpr (eq_sub_iff_add_eq.mpr line)
  · intro all
    apply rh_iff_trace_zero_forces_isometry.mpr
    intro z hz
    let s := z.val-(temperature r:ℂ)
    have e : s+(temperature r:ℂ) = z.val := sub_add_cancel _ _
    have hs : 0 < (s+(temperature r:ℂ)).re ∧ (s+(temperature r:ℂ)).re < 1 := e.symm ▸ z.property
    have root := (adjacentTrace_zero_iff z).mp hz
    have hit := all s hs ((shifted_zeros r hr s hs).mpr (e.symm ▸ root))
    have line := (shifted_isometry r hr s).mp hit
    change (z.val-(temperature r:ℂ)).re=1/2-temperature r at line
    rw [Complex.sub_re,Complex.ofReal_re] at line
    exact (split_isometric_iff _).mpr (by linarith only [line])

def thermalLevel (a : Ici (0:ℝ)) : Level :=
  ⟨boltzmann a.val 2,(boltzmann_pos _ _).le,by
    rw [boltzmann,neg_mul,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg a.property log_two_pos.le)⟩

private theorem level_inverse (r : Level) (hr : 0<r.val) :
    thermalLevel ⟨temperature r,temperature_nonneg r⟩ = r := by
  apply Subtype.ext
  change Real.exp (-(-Real.log r.val / energy 2)*energy 2) = r.val
  rw [neg_div,neg_neg,div_mul_cancel₀ _ log_two_pos.ne',Real.exp_log hr]

private theorem temp_inverse (a : Ici (0:ℝ)) : temperature (thermalLevel a) = a.val := by
  change -Real.log (Real.exp (-a.val*energy 2))/energy 2 = a.val
  rw [Real.log_exp,neg_mul,neg_neg,mul_div_cancel_right₀ _ log_two_pos.ne']

private theorem single_injective : Function.Injective single := by
  intro r u h
  exact Subtype.ext (by simpa only [single_average] using congrArg average h)

/-- The only composition-preserving thermal mixtures are the vacuum and individual finite temperatures. -/
theorem thermal_classification (μ : Law) (s : ℂ) :
    (∀ i j, joint μ s i j = independent μ s i j) ↔
      μ=single vacuum ∨ ∃! a : Ici (0:ℝ), μ=single (thermalLevel a) := by
  rw [joint_iff]
  constructor
  · intro h
    have collapse := (defect_zero_iff μ).mp h
    by_cases hz : (center μ).val = 0
    · exact Or.inl (collapse.trans (congrArg single (Subtype.ext hz)))
    · have pos := lt_of_le_of_ne (center μ).property.1 (Ne.symm hz)
      right
      refine ⟨⟨temperature (center μ),temperature_nonneg _⟩,?_,?_⟩
      · exact collapse.trans (congrArg single (level_inverse (center μ) pos).symm)
      · intro a ha
        apply Subtype.ext
        have same := single_injective (ha.symm.trans collapse)
        exact (temp_inverse a).symm.trans (congrArg temperature same)
  · rintro (rfl | ⟨a,rfl,_⟩)
    · exact (multiplicative_iff _).mp (single_mul vacuum)
    · exact (multiplicative_iff _).mp (single_mul _)

#print axioms paired_base
#print axioms shifted_zeros
#print axioms vacuum_interference
#print axioms translated_rh
#print axioms thermal_classification

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
