import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.ReducedPacket
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates

/-! # Affordable collisions per unit physical time on one beat clock -/
open Filter Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open ReturnExcursions.OriginalWait.PrecisionResponse
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
open private tick_rate from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock

/-- The physical beat dates of a pair that also fit inside a scalar arc. -/
def affordablePair {I : Type*} [Fintype I] (w : I→ℝ) (i j : I) (r T : ℝ) : Finset ℝ :=
  (beatDates (w i-w j) T).filter (fun t => flow w t∈enclosingUnitArc r)

private theorem beats_eq_ticks (g T : ℝ) (hg : 0<g) (hT : 0≤T) :
    beatDates g T=(tickIndices (1/g) (1/g) T).image (fun k : ℕ => 1/g+(k:ℝ)*(1/g)) := by
  have hτ := one_div_pos.mpr hg
  ext t
  change (t∈(Finset.Icc 1 ⌊T*max 0 g⌋₊).image (fun k : ℕ => (k:ℝ)/g)) ↔ _
  rw [max_eq_right hg.le]
  simp only [Finset.mem_image,Finset.mem_Icc,mem_tickIndices hτ]
  constructor
  · rintro ⟨n,⟨hn,hbound⟩,rfl⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hb := (Nat.cast_le.mpr hbound : ((k+1:ℕ):ℝ)≤_) |>.trans (Nat.floor_le (mul_nonneg hT hg.le))
    have hfit := (div_le_iff₀ hg).mpr hb
    have he : 1/g+(k:ℝ)*(1/g)=((k+1:ℕ):ℝ)/g := by push_cast; ring
    exact ⟨k,he.symm ▸ hfit,he⟩
  · rintro ⟨k,hk,rfl⟩
    have he : ((k+1:ℕ):ℝ)/g=1/g+(k:ℝ)*(1/g) := by push_cast; ring
    exact ⟨k+1,⟨by omega,Nat.le_floor ((div_le_iff₀ hg).mp (he.symm ▸ hk))⟩,he⟩

/-- Each positive beat contributes its turn rate times the short-arc
probability of the packet after deletion of the coinciding level. -/
theorem affordable_pair_rate {I : Type*} [Fintype I] [DecidableEq I] (E : I→ℝ)
    (hi : MaximallyProjectiveEnergy E) (i j : I) (r : Icc (0:ℝ) (1/2)) :
    let w := fun u => E u/(2*Real.pi)
    Tendsto (fun T : ℝ => ((affordablePair w i j r T).card:ℝ)/T) atTop
      (𝓝 (((Fintype.card I-1:ℕ):ℝ)*((r:ℝ)^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi))))) := by
  intro w
  let g := w i-w j
  have hπ : 0<2*Real.pi := by positivity
  have hg : g=(E i-E j)/(2*Real.pi) := (sub_div ..).symm
  by_cases he : E j<E i
  swap
  · have hz : w i-w j≤0 := by
      change g≤0
      rw [hg]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt he)) hπ.le
    simp [affordablePair,beatDates,max_eq_left hz,max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  have hpos : 0<g := hg ▸ div_pos (sub_pos.mpr he) hπ
  let τ := 1/g
  have hτ : 0<τ := one_div_pos.mpr hpos
  have hs : 2*Real.pi/(E i-E j)=τ := by dsimp only [τ]; rw [hg]; field_simp
  let q := ((Fintype.card I-1:ℕ):ℝ)*(r:ℝ)^(Fintype.card I-2)
  let test (k : ℕ) := flow w (τ+(k:ℝ)*τ)∈enclosingUnitArc r
  have h := turn_fit_frequency E hi i j he r
  change Tendsto (fun N : ℕ => (countTicks (fun k => flow w _∈enclosingUnitArc r) (N+1):ℝ)/(N+1)) _ (𝓝 q) at h
  rw [hs] at h
  have hh := tick_rate test τ τ q hτ h
  have hc : q/τ=((Fintype.card I-1:ℕ):ℝ)*((r:ℝ)^(Fintype.card I-2)*(max 0 (E i-E j)/(2*Real.pi))) := by
    dsimp only [q,τ]
    rw [hg,max_eq_right (sub_pos.mpr he).le,div_div_eq_mul_div,div_one,mul_assoc]
  rw [hc] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hinj : Function.Injective (fun k : ℕ => τ+(k:ℝ)*τ) := by
    intro k l hk
    exact_mod_cast mul_right_cancel₀ hτ.ne' (add_left_cancel hk)
  change _=(((beatDates g T).filter (fun t => flow w t∈enclosingUnitArc r)).card:ℝ)/T
  rw [beats_eq_ticks g T hpos hT,Finset.filter_image,Finset.card_image_of_injective _ hinj]

#print axioms affordable_pair_rate
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
