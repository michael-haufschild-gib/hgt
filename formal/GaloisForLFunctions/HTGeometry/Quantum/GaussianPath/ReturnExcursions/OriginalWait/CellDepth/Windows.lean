import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CellDepth.Minimax
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.Depth.ExtremeClock.FirstCell

/-! # Finite winding tests for the original scalar return in a time window -/
open Set Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.ExtremeClock
open SharpOccupation PrecisionReturns
noncomputable section
variable {I : Type*} [Fintype I]

/-- Exact least width when only offsets between l and u are observable. -/
def windowDepth (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ) (l u : ℝ) : ℝ :=
  max (cellDepth θ h n) (max
    ((rising θ).sup' h fun p => intercept θ n p-u*slope θ p)
    ((rising θ).sup' h fun p => l*slope θ p-intercept θ n p))

theorem clipped_depth_iff (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ)
    {r l u : ℝ} (hr : 0≤r) (hlu : l≤u) :
    (∃ z∈offsets θ n r, z∈Icc l u) ↔ windowDepth θ h n l u≤r := by
  let a := intercept θ n
  let g := slope θ
  let lo := fun p => (a p-r)/g p
  let hi := fun p => (a p+r)/g p
  have hg (p) (hp : p∈rising θ) : 0<g p := sub_pos.mpr (mem_filter.mp hp).2
  have hI := offsets_eq_Icc θ h n hr
  have hD := offsets_nonempty_iff_depth θ h n hr
  rw [windowDepth,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨z,hz,hzu⟩
    have hz' : z∈Icc (lower θ h n r) (upper θ h n r) := hI ▸ hz
    refine ⟨hD.mp ⟨z,hz⟩,?_,?_⟩
    · apply sup'_le
      intro p hp
      have h₁ := (div_le_iff₀ (hg p hp)).mp (((le_sup' lo hp).trans hz'.1).trans hzu.2)
      change a p-r≤u*g p at h₁
      change a p-u*g p≤r
      linarith only [h₁]
    · apply sup'_le
      intro p hp
      have h₂ := (le_div_iff₀ (hg p hp)).mp ((hzu.1.trans hz'.2).trans (inf'_le hi hp))
      change l*g p≤a p+r at h₂
      change l*g p-a p≤r
      linarith only [h₂]
  · rintro ⟨hd,hl,hu⟩
    obtain ⟨z,hz⟩ := hD.mpr hd
    rw [hI] at hz
    have hlo : lower θ h n r≤u := by
      apply sup'_le
      intro p hp
      apply (div_le_iff₀ (hg p hp)).mpr
      have hh := (le_sup' (fun p => a p-u*g p) hp).trans hl
      change a p-r≤u*g p
      linarith only [hh]
    have hhi : l≤upper θ h n r := by
      apply le_inf'
      intro p hp
      apply (le_div_iff₀ (hg p hp)).mpr
      have hh := (le_sup' (fun p => l*g p-a p) hp).trans hu
      change l*g p≤a p+r
      linarith only [hh]
    exact ⟨max (lower θ h n r) l,hI.symm ▸ ⟨le_max_left ..,max_le (hz.1.trans hz.2) hhi⟩,
      le_max_right ..,max_le hlo hlu⟩

private theorem clock_window {N : ℕ} (H : selfAdjoint (SharpOccupation.Register N)) (p q : Fin N→Bool)
    (a b : ℝ) (hab : a≤b) {e : ℝ} (he : e∈Ioo (0:ℝ) (sqrt 2)) :
    let w (i : Fin N→Bool) := -H.2.isHermitian.eigenvalues i/(2*π)
    let W := w p-w q
    let θ (i) := (w i-w q)/W
    let r := physicalArc e
    w q<w p → (∀ i, w q≤w i ∧ w i≤w p) → ∀ h : (rising θ).Nonempty,
      firstVisit H a 0 e≤b ↔ ∃ n∈Finset.Icc ⌈a*W-r⌉ ⌊b*W+r⌋,
        windowDepth θ h n (a*W-n) (b*W-n)≤r := by
  intro w W θ r hw hb h
  have hW : 0<W := sub_pos.mpr hw
  have hp : θ p=1 := div_self hW.ne'
  have hq : θ q=0 := by simp only [θ,sub_self,zero_div]
  have hr := (physicalArc_spec he.1 he.2).1
  have hv := firstVisit_isLeast H a 0 he.1
  have hclip (n : ℤ) := clipped_depth_iff θ h n hr.1.le
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hab hW.le) (n:ℝ))
  constructor
  · intro hvb
    let v := firstVisit H a 0 e
    let n : ℤ := ⌊v*W+1/2⌋
    let z := v*W-(n:ℝ)
    have hn₀ : (n:ℝ)≤v*W+1/2 := Int.floor_le _
    have hn₁ : v*W+1/2<(n:ℝ)+1 := Int.lt_floor_add_one _
    have hz : z∈Ico (-(1/2):ℝ) (1/2) := ⟨by dsimp only [z]; linarith only [hn₀],
      by dsimp only [z]; linarith only [hn₁]⟩
    have hdate : v=((n:ℝ)+z)/W := (eq_div_iff hW.ne').mpr (by dsimp only [z]; ring)
    have hflow := (physical_visit H he.1 he.2 v).mpr hv.1.2
    have hfit := (visit_iff_offsets w p q hw hb hr.1.le hr.2 n hz).mp (hdate ▸ hflow)
    have hbound := offsets_bound hp hq n r hfit
    have h₁ := mul_le_mul_of_nonneg_right hv.1.1 hW.le
    have h₂ := mul_le_mul_of_nonneg_right hvb hW.le
    change a*W≤v*W at h₁
    change v*W≤b*W at h₂
    change -r≤v*W-(n:ℝ) ∧ v*W-(n:ℝ)≤r at hbound
    refine ⟨n,Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,
      (hclip n).mp ⟨z,hfit,sub_le_sub_right h₁ _,sub_le_sub_right h₂ _⟩⟩ <;>
      linarith only [hbound.1,hbound.2,h₁,h₂]
  · rintro ⟨n,_,hn⟩
    obtain ⟨z,hz,hl,hu⟩ := (hclip n).mpr hn
    have hbound := offsets_bound hp hq n r hz
    have hm : z∈Ico (-(1/2):ℝ) (1/2) := ⟨(neg_le_neg hr.2.le).trans hbound.1,hbound.2.trans_lt hr.2⟩
    have hfit := (physical_visit H he.1 he.2 _).mp ((visit_iff_offsets w p q hw hb hr.1.le hr.2 n hm).mpr hz)
    exact (hv.2 ⟨(le_div_iff₀ hW).mpr (by linarith only [hl]),hfit⟩).trans
      ((div_le_iff₀ hW).mpr (by linarith only [hu]))

/-- After the first crossing from identity, the actual scalar wait exceeds
L exactly when every listed cell has clipped least width above the target.
Both boundary cells are tested at their observed portion. -/
theorem gaussian_original_window_depth :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let H : selfAdjoint (SharpOccupation.Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget N
      let w (i : Fin N→Bool) := -H.2.isHermitian.eigenvalues i/(2*π)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∃ p q, let W := w p-w q
          let θ (i) := (w i-w q)/W
          ∃ h : (rising θ).Nonempty, 0<W ∧ ∀ e∈Ioo (0:ℝ) (sqrt 2), ∀ L≥(0:ℝ),
            let r := physicalArc e
            L<firstVisit H σ 0 e-σ ↔ ∀ n∈Finset.Icc ⌈σ*W-r⌉ ⌊(σ+L)*W+r⌋,
              r<windowDepth θ h n (σ*W-n) ((σ+L)*W-n) := by
  filter_upwards [gaussian_first_return_cell] with ω hω
  filter_upwards [hω] with k hk
  intro N H P w
  obtain ⟨σ,hσ,hcross,hbefore,p,q,hpq,hbounds,_⟩ := hk
  refine ⟨σ,hσ,hcross,hbefore,p,q,?_⟩
  let θ (i) := (w i-w q)/(w p-w q)
  have hw := sub_pos.mpr hpq
  have hp : θ p=1 := div_self hw.ne'
  have hq : θ q=0 := by simp only [θ,sub_self,zero_div]
  have h : (rising θ).Nonempty := ⟨(p,q),mem_filter.mpr ⟨mem_univ _,show θ q<θ p by rw [hp,hq]; exact zero_lt_one⟩⟩
  refine ⟨h,hw,?_⟩
  intro e he L hL r
  have hc := clock_window H p q σ (σ+L) (le_add_of_nonneg_right hL) he hpq hbounds h
  rw [lt_sub_iff_add_lt,add_comm L,←not_le,hc]
  push Not
  rfl

#print axioms clipped_depth_iff
#print axioms gaussian_original_window_depth
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.ExtremeClock
