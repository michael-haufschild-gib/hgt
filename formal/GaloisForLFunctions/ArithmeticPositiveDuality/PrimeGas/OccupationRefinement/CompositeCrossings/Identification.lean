import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings.Displacement

/-! # Identification of the real exponent from the times of exact zeta readings -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings

open Filter Set ModeCapacities PacketCalibration ScheduledOdds MovingTime
open scoped Topology

/-- Ratio between the two successive displacement coefficients, extended across the critical exponent. -/
def ratioLaw (c : ℝ) := 3*(1+(2:ℝ)^c)/(4*(2+(2:ℝ)^c))

theorem coefficient_ratio {c : ℝ} (off : c ≠ 1) :
    correction c / displacement c = ratioLaw c := by
  have nz : errorThree c ≠ 0 := by
    intro zero
    have pos := displacement_pos off
    rw [displacement,zero,zero_div] at pos
    exact lt_irrefl _ pos
  rw [correction,displacement,div_div_div_cancel_right₀ (slope_ne off)]
  apply (div_eq_iff nz).mpr
  let x := (2:ℝ)^c
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  change 1/(2+x)-1/4 = (3*(1+x)/(4*(2+x))) * (1/(1+x)-1/3)
  field_simp [(by linarith only [hx] : (2+x)≠0), (by linarith only [hx] : (1+x)≠0)]
  ring

theorem ratio_bounds (c : ℝ) : 3/8 < ratioLaw c ∧ ratioLaw c < 3/4 := by
  let x := (2:ℝ)^c
  have hx : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have den : 0 < 4*(2+x) := by linarith only [hx]
  change 3/8 < 3*(1+x)/(4*(2+x)) ∧ 3*(1+x)/(4*(2+x)) < 3/4
  exact ⟨(lt_div_iff₀ den).mpr (by linarith only [hx]),(div_lt_iff₀ den).mpr (by linarith only [hx])⟩

theorem ratio_strict : StrictMono ratioLaw := by
  intro c d cd
  have lt := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2) cd
  have den (a : ℝ) : 0 < 4*(2+(2:ℝ)^a) := by positivity
  exact (div_lt_div_iff₀ (den c) (den d)).mpr (by linarith only [lt])

/-- Explicit recovery of two to the real squared-amplitude exponent from its observed ratio. -/
theorem reconstruct {c : ℝ} (off : c ≠ 1) :
    let u := correction c / displacement c
    (8*u-3)/(3-4*u) = (2:ℝ)^c := by
  rw [coefficient_ratio off]
  have h := (ratio_bounds c).2
  apply (div_eq_iff (by linarith only [h] : 3-4*ratioLaw c ≠ 0)).mpr
  unfold ratioLaw
  have hx := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c
  field_simp [(by linarith only [hx] : (2+(2:ℝ)^c)≠0)]
  ring

private theorem critical_reads (s : ℂ) (line : s.re=1/2) (t : Duration) (b : TraceTemperature) :
    ScheduledOdds.thermalReading (homogeneous s) t b := by
  have pop := born_population _ ((homogeneous_born_iff s).mpr line) t
  have h := trace_of_population _ t pop (ScheduledOdds.prep b)
  have later := b.property.trans (lt_add_of_pos_right _ t.property)
  exact ⟨h.1.mpr later,h.2 later⟩

/-- A selected off-critical crossing curve identifies one off-critical real part.
Every critical amplitude also passes every test on that curve. -/
theorem compatible_iff {ι : Type*} {l : Filter ι} [l.NeBot] (s z : ℂ) (off : s.re ≠ 1/2)
    (b : ι → TraceTemperature) (grows : Tendsto b l atTop) (t : ι → Duration)
    (near : Tendsto (fun i => (t i).val) l (𝓝 1)) (below : ∀ᶠ i in l, (t i).val < 1)
    (source : ∀ᶠ i in l, ScheduledOdds.thermalReading (homogeneous s) (t i) (b i)) :
    (∀ᶠ i in l, ScheduledOdds.thermalReading (homogeneous z) (t i) (b i)) ↔ z.re=1/2 ∨ z.re=s.re := by
  constructor
  · intro hits
    by_cases line : z.re=1/2
    · exact Or.inl line
    have k := tendsto_nhds_unique (crossing_rate z line b grows t near below hits)
      (crossing_rate s off b grows t near below source)
    have h := second_limit z line b grows t near below hits
    rw [k] at h
    have v := tendsto_nhds_unique h (second_limit s off b grows t near below source)
    have oz : 2*z.re≠1 := fun e => line (by linarith only [e])
    have os : 2*s.re≠1 := fun e => off (by linarith only [e])
    have eqn : ratioLaw (2*z.re) = ratioLaw (2*s.re) := by
      rw [←coefficient_ratio oz,←coefficient_ratio os,k,v]
    have same := ratio_strict.injective eqn
    exact Or.inr (by linarith only [same])
  · rintro (line | same)
    · exact Eventually.of_forall (fun i => critical_reads z line (t i) (b i))
    · exact source.mono (fun i h => (reading_congr same.symm _ _).mp h)

/-- All observation times giving the exact thermal zeta reading in the window (a,1). -/
def exactTimes (s : ℂ) (a : Ioo (0:ℝ) 1) (b : TraceTemperature) : Set Duration :=
  {t | a.val < t.val ∧ t.val < 1 ∧ ScheduledOdds.thermalReading (homogeneous s) t b}

/-- Every sufficiently cold source crossing belongs to the target precisely for the
same real exponent or for a critical target accepting the entire window. -/
theorem inclusion_iff (s z : ℂ) (a : Ioo (0:ℝ) 1) :
    (∀ᶠ b : TraceTemperature in atTop, exactTimes s a b ⊆ exactTimes z a b) ↔ z.re=1/2 ∨ z.re=s.re := by
  constructor
  · intro cover
    by_cases line : s.re=1/2
    · let t : Duration := ⟨(a.val+1)/2, show 0<(a.val+1)/2 from div_pos (add_pos a.property.1 zero_lt_one) (by norm_num)⟩
      have bounds : a.val<t.val ∧ t.val<1 := by
        change a.val<(a.val+1)/2 ∧ (a.val+1)/2<1
        constructor <;> linarith only [a.property.2]
      apply Or.inl
      apply (fixed_time_iff z t).mp
      exact cover.mono (fun b h => (h (show t∈exactTimes s a b from
        ⟨bounds.1,bounds.2,critical_reads s line t b⟩)).2.2)
    · obtain ⟨t,hits,near,_⟩ := moving_time_crossings s line
      have source := hits.mono (fun _ h => h.1)
      have below := hits.mono (fun _ h => h.2)
      apply (compatible_iff s z line id tendsto_id t near below source).mp
      filter_upwards [cover,near.eventually_const_lt a.property.2,hits] with b h later hit
      exact (h (show t b ∈ exactTimes s a b from ⟨later,hit.2,hit.1⟩)).2.2
  · rintro h
    apply Eventually.of_forall
    intro b t ht
    refine ⟨ht.1,ht.2.1,?_⟩
    exact h.elim (fun line => critical_reads z line t b) (fun same => (reading_congr same.symm t b).mp ht.2.2)

/-- Full equality of the sets of exact times determines the real part, including
on the critical line, without measuring the size of any trace difference. -/
theorem exact_times_iff (s z : ℂ) (a : Ioo (0:ℝ) 1) :
    (∀ᶠ b : TraceTemperature in atTop, exactTimes s a b = exactTimes z a b) ↔ s.re=z.re := by
  constructor
  · intro same
    have forward := (inclusion_iff s z a).mp (same.mono fun _ e => e.le)
    have reverse := (inclusion_iff z s a).mp (same.mono fun _ e => e.ge)
    rcases forward with hz | h
    · exact reverse.elim (fun hs => hs.trans hz.symm) id
    · exact h.symm
  · intro h
    exact ((inclusion_iff s z a).mpr (Or.inr h.symm)).and ((inclusion_iff z s a).mpr (Or.inr h))
      |>.mono (fun _ p => Set.Subset.antisymm p.1 p.2)

#print axioms reconstruct
#print axioms compatible_iff
#print axioms inclusion_iff
#print axioms exact_times_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings
