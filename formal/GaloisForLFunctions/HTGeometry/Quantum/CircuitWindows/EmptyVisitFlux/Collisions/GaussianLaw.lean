import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.UniquePair
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.BeatClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.GaussianLaw

/-! # Exact mean number of affordable spectral collisions per scalar visit -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open ReturnExcursions.OriginalWait.PrecisionResponse SharpOccupation
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem pair_facts (w : I→ℝ) (i j : I) {T t : ℝ} (hT : 0≤T)
    (ht : t∈beatDates (w i-w j) T) : w j<w i ∧ 0<t ∧ flow w t i=flow w t j := by
  obtain ⟨n,hn,hdate⟩ := Finset.mem_image.mp ht
  obtain ⟨hn₀,hnT⟩ := Finset.mem_Icc.mp hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hbound := (Nat.cast_le.mpr hnT : (n:ℝ)≤_) |>.trans (Nat.floor_le (mul_nonneg hT (le_max_left ..)))
  have hg : 0<w i-w j := by
    by_contra! h
    rw [max_eq_left h,mul_zero] at hbound
    exact hn'.not_ge hbound
  change (n:ℝ)/(w i-w j)=t at hdate
  refine ⟨lt_of_sub_pos hg,hdate ▸ div_pos hn' hg,sub_eq_zero.mp ?_⟩
  rw [flow,flow,←AddCircle.coe_sub,←mul_sub,←(div_eq_iff hg.ne').mp hdate]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨(n:ℤ),by simp [zsmul_eq_mul]⟩

/-- Positive pair clocks on a full-rank spectrum are disjoint. The exact
finite-horizon counting identity is valid for every test of the dates. -/
theorem counted_once (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {T : ℝ} (hT : 0≤T) (test : ℝ→Prop) :
    let w := fun u => E u/(2*Real.pi)
    ((collisionDates w T).filter test).card=∑ p : I×I, ((beatDates (w p.1-w p.2) T).filter test).card := by
  intro w
  let A (p : I×I) := (beatDates (w p.1-w p.2) T).filter test
  have heq : (collisionDates w T).filter test=Finset.univ.biUnion A := by
    ext t
    simp only [collisionDates,A,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨⟨p,hp⟩,h⟩ => ⟨p,hp,h⟩,fun ⟨p,hp,h⟩ => ⟨⟨p,hp⟩,h⟩⟩
  have hdis : (↑(Finset.univ : Finset (I×I)) : Set (I×I)).PairwiseDisjoint A := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro t hp hq
    obtain ⟨hp',ht,ep⟩ := pair_facts w p.1 p.2 hT (Finset.mem_filter.mp hp).1
    obtain ⟨hq',_,eq⟩ := pair_facts w q.1 q.2 hT (Finset.mem_filter.mp hq).1
    have hπ : 0<2*Real.pi := by positivity
    exact hpq (unique_positive_collision E hi t ht p.1 p.2 q.1 q.2
      ((div_lt_div_iff_of_pos_right hπ).mp hp') ((div_lt_div_iff_of_pos_right hπ).mp hq') ep eq)
  exact heq ▸ Finset.card_biUnion hdis

/-- Distinct affordable pair collisions occur at the sum of the ordered
turn rates times the D−1-level scalar-fit probability. -/
theorem affordable_collision_rate (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (r : Icc (0:ℝ) (1/2)) :
    let w := fun u => E u/(2*Real.pi)
    Tendsto (fun T : ℝ => (((collisionDates w T).filter (fun t => flow w t∈enclosingUnitArc r)).card:ℝ)/T) atTop
      (𝓝 (((Fintype.card I-1:ℕ):ℝ)*((r:ℝ)^(Fintype.card I-2)*pairTurnRate E))) := by
  intro w
  have hh := tendsto_finsetSum Finset.univ (fun (p : I×I) _ => affordable_pair_rate E hi p.1 p.2 r)
  simp only [←Finset.mul_sum,pairTurnRate] at hh ⊢
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [counted_once E hi hT,Nat.cast_sum,Finset.sum_div]
  rfl

/-- The distinct full-turn clocks together have exactly the total pair
turn rate, including collisions outside scalar visits. -/
theorem collision_rate (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) :
    let w := fun u => E u/(2*Real.pi)
    Tendsto (fun T : ℝ => ((collisionDates w T).card:ℝ)/T) atTop (𝓝 (pairTurnRate E)) := by
  intro w
  have hp (p : I×I) : Tendsto (fun T : ℝ => ((beatDates (w p.1-w p.2) T).card:ℝ)/T) atTop
      (𝓝 (max 0 (E p.1-E p.2)/(2*Real.pi))) := by
    let g := w p.1-w p.2
    have hπ : 0<2*Real.pi := by positivity
    have hg : g=(E p.1-E p.2)/(2*Real.pi) := (sub_div ..).symm
    by_cases h : 0<g
    · have he := (div_pos_iff_of_pos_right hπ).mp (hg ▸ h)
      rw [max_eq_right he.le,←hg]
      have ht : Tendsto (fun T : ℝ => T*g) atTop atTop := tendsto_id.atTop_mul_const h
      have hfreq := (tendsto_nat_floor_div_atTop.comp ht).mul_const g
      rw [one_mul] at hfreq
      apply hfreq.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      change (↑⌊T*g⌋₊/(T*g))*g=((beatDates g T).card:ℝ)/T
      have hinj : Function.Injective (fun n : ℕ => (n:ℝ)/g) := by
        intro m n hmn
        exact_mod_cast (div_left_inj' h.ne').mp hmn
      rw [beatDates,Finset.card_image_of_injective _ hinj,max_eq_right h.le]
      simp only [Nat.card_Icc,Nat.add_one_sub_one]
      field_simp
    · have hz : E p.1-E p.2≤0 := le_of_not_gt fun he => h (hg ▸ div_pos he hπ)
      have hg' : w p.1-w p.2≤0 := le_of_not_gt h
      simp [beatDates,max_eq_left hg',max_eq_left hz]
  have hh := tendsto_finsetSum Finset.univ fun p _ => hp p
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have he : (collisionDates w T).card = ∑ p : I×I, (beatDates (w p.1-w p.2) T).card := by
    simpa using counted_once E hi hT (fun _ => True)
  rw [he,Nat.cast_sum,Finset.sum_div]

/-- Conditional on an affordable collision, the pair is selected
in proportion to its positive gap. This pair distribution is the same
at every scalar tolerance. -/
theorem affordable_collision_pair_share [Nontrivial I] (E : I→ℝ) (hi : MaximallyProjectiveEnergy E)
    {r : ℝ} (hr : 0<r) (hs : r<1/2) (i j : I) :
    let w := fun u => E u/(2*Real.pi)
    Tendsto (fun T : ℝ => ((affordablePair w i j r T).card:ℝ)/
      ((collisionDates w T).filter (fun t => flow w t∈enclosingUnitArc r)).card) atTop
      (𝓝 ((max 0 (E i-E j)/(2*Real.pi))/pairTurnRate E)) := by
  intro w
  let R : Icc (0:ℝ) (1/2) := ⟨r,hr.le,hs.le⟩
  have hD : 0<Fintype.card I-1 := by have := Fintype.one_lt_card (α:=I); omega
  have h₁ := Nat.cast_pos (α:=ℝ).mpr hD
  have h₂ := pow_pos hr (Fintype.card I-2)
  have h₃ := pair_rate_pos E hi
  have h := (affordable_pair_rate E hi i j R).div (affordable_collision_rate E hi R)
    (mul_pos h₁ (mul_pos h₂ h₃)).ne'
  change Tendsto _ _ (𝓝 ((↑(Fintype.card I-1:ℕ)*(r^_*(max 0 (E i-E j)/(2*Real.pi))))/
    (↑(Fintype.card I-1:ℕ)*(r^_*pairTurnRate E)))) at h
  rw [mul_div_mul_left _ _ h₁.ne',mul_div_mul_left _ _ h₂.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact div_div_div_cancel_right₀ hT.ne' _ _

/-- At every scalar tolerance below √2, the ratio of distinct affordable
collision dates to distinct positive entries tends exactly to D−1. -/
theorem gaussian_collisions_per_scalar_visit :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let w := fun l => E l/(2*Real.pi)
      ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), let r := physicalArc η
        Tendsto (fun T : ℝ => (((collisionDates w T).filter (fun t => t∈visitSet H 0 η)).card:ℝ)/(entryDates E r T).card)
          atTop (𝓝 ((2^K-1:ℕ):ℝ)) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K H E w η hη r
  have hi := maximallyProjectiveEnergy_neg (hspec k)
  have hx := (physicalArc_spec hη.1 hη.2).1
  let R : Icc (0:ℝ) (1/2) := ⟨r,hx.1.le,hx.2.le⟩
  have hden := entry_count_rate E hi hx.1 hx.2
  have hc := (affordable_collision_rate E hi R).div hden (mul_pos (pow_pos hx.1 _) (pair_rate_pos E hi)).ne'
  rw [mul_div_cancel_right₀ _ (mul_pos (pow_pos hx.1 _) (pair_rate_pos E hi)).ne'] at hc
  have hd : Fintype.card (Fin K→Bool)=2^K := by simp
  rw [hd] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hf : (collisionDates w T).filter (fun t => flow w t∈enclosingUnitArc (R:ℝ))=
      (collisionDates w T).filter (fun t => t∈visitSet H 0 η) := by
    ext t
    have he : flow w t∈enclosingUnitArc (R:ℝ) ↔ t∈visitSet H 0 η := physical_visit H hη.1 hη.2 t
    simp only [Finset.mem_filter,he]
  change (((((collisionDates w T).filter _).card:ℝ)/T)/(((entryDates E r T).card:ℝ)/T))=_
  rw [hf]
  exact div_div_div_cancel_right₀ hT.ne' _ _

/-- Conditioning on all genuine collision dates removes one level from
the scalar fit law. The remaining D−1 phases have the usual short-arc mass. -/
theorem gaussian_affordable_collision_fraction :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let w := fun l => E l/(2*Real.pi)
      ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), let r := physicalArc η
        Tendsto (fun T : ℝ => (((collisionDates w T).filter (fun t => t∈visitSet H 0 η)).card:ℝ)/(collisionDates w T).card)
          atTop (𝓝 (((2^K-1:ℕ):ℝ)*r^(2^K-2))) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K H E w η hη r
  have hi := maximallyProjectiveEnergy_neg (hspec k)
  have hx := (physicalArc_spec hη.1 hη.2).1
  let R : Icc (0:ℝ) (1/2) := ⟨r,hx.1.le,hx.2.le⟩
  have hp := pair_rate_pos E hi
  have h := (affordable_collision_rate E hi R).div (collision_rate E hi) hp.ne'
  rw [←mul_assoc,mul_div_cancel_right₀ _ hp.ne'] at h
  have hd : Fintype.card (Fin K→Bool)=2^K := by simp
  rw [hd] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hf : (collisionDates w T).filter (fun t => flow w t∈enclosingUnitArc (R:ℝ))=
      (collisionDates w T).filter (fun t => t∈visitSet H 0 η) := by
    ext t
    have he : flow w t∈enclosingUnitArc (R:ℝ) ↔ t∈visitSet H 0 η := physical_visit H hη.1 hη.2 t
    simp only [Finset.mem_filter,he]
  change (((((collisionDates w T).filter _).card:ℝ)/T)/(((collisionDates w T).card:ℝ)/T))=_
  rw [hf]
  exact div_div_div_cancel_right₀ hT.ne' _ _

#print axioms affordable_collision_pair_share
#print axioms counted_once
#print axioms collision_rate
#print axioms gaussian_affordable_collision_fraction
#print axioms affordable_collision_rate
#print axioms gaussian_collisions_per_scalar_visit
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
