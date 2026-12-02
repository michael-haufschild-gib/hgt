import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.NeighbourSupport
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.NeighbourTail

/-! # The independent Gaussian energy next to the measured weakest bonds -/

open MeasureTheory ProbabilityTheory Real Finset Set
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
variable {n N : ℕ}

/-- The energy next to the selected seams has the Gaussian moment
bound for 387 coordinates per buffer, independently of buffer length. -/
theorem neighbour_energy_tail (hN : 0<N) (R : ℝ) :
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    let μ := Measure.pi fun _ : PathLabel n => gaussianReal 0 1
    let p := owners (bondLabels (n:=n) hN)
    let T (z : PathLabel n→ℝ) := cutLabels (bufferedOwner (n:=n) hN (p z))
    μ.real {z | R≤energyOn (seamNeighbourhood (T z)\T z) z}≤
      (sqrt 2)^(387*((n+1)/(3*N)))/exp (R/4) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let J := {l : PathLabel n // candidateSite l}
  let I := {l : PathLabel n // ¬candidateSite l}
  let L (b : fullBuffers n N) (j : Fin N) (k : Fin 9) : J :=
    ⟨bondLabels hN b j k,bondLabels_candidate hN b j k⟩
  let p := owners L
  let T (y : fullBuffers n N→Fin N) := cutLabels (bufferedOwner (n:=n) hN y)
  let W y := seamNeighbourhood (T y)\T y
  let S (z : J→ℝ) : Finset I := univ.filter fun l => l.val∈W (p z)
  let val : I↪PathLabel n := ⟨Subtype.val,Subtype.val_injective⟩
  have hmap z : (S z).map val=W (p z) := by
    ext l
    constructor
    · intro hl
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hl
      exact (mem_filter.mp hi).2
    · intro hl
      let i : I := ⟨l,neighbour_outside_candidates hN (p z) hl⟩
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hl⟩,rfl⟩
  have hcard z : (S z).card≤387*((n+1)/(3*N)) := by
    rw [←card_map (f:=val),hmap]
    apply (Finset.card_le_card Finset.sdiff_subset).trans ((seamNeighbourhood_card _).trans ?_)
    exact (Nat.mul_le_mul_left 43 (cutLabel_count (n:=n) hN (p z))).trans_eq (by ring)
  have hS (i : I) : MeasurableSet {z | i∈S z} := by
    have he : {z | i∈S z}=⋃ y : fullBuffers n N→Fin N,
        if i.val∈W y then ownerCell L y else ∅ := by
      ext z
      simp only [Set.mem_setOf_eq,S,mem_filter,Finset.mem_univ,true_and,Set.mem_iUnion]
      constructor
      · intro hz
        exact ⟨p z,by rw [if_pos hz]; exact (ownerCell_iff ..).mpr rfl⟩
      · rintro ⟨y,hy⟩
        by_cases h : i.val∈W y
        · rw [if_pos h] at hy
          have heq : y=p z := (ownerCell_iff ..).mp hy
          exact heq ▸ h
        · rw [if_neg h] at hy
          exact hy.elim
    rw [he]
    apply MeasurableSet.iUnion
    intro y
    split
    · exact measurable_ownerCell L y
    · exact MeasurableSet.empty
  let ν := Measure.pi fun _ : J => gaussianReal 0 1
  let ξ := Measure.pi fun _ : I => gaussianReal 0 1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : PathLabel n => ℝ) candidateSite
  let E := {a : (J→ℝ)×(I→ℝ) | R≤∑ i∈S a.1, (a.2 i)^2}
  have htail : (ν.prod ξ).real E≤_ := selected_neighbour_tail ν S hS _ hcard R
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : PathLabel n => gaussianReal 0 1) candidateSite
  change ((ν.prod ξ) E).toReal≤_ at htail
  rw [←hp.map_eq,e.map_apply] at htail
  have hset : {z | R≤energyOn (W (owners (bondLabels (n:=n) hN) z)) z}=e ⁻¹' E := by
    ext z
    change (R≤energyOn (W (owners (bondLabels (n:=n) hN) z)) z) ↔
      R≤∑ i∈S (fun j : J => z j.val), (z i.val)^2
    rw [←show p (fun j : J => z j.val)=owners (bondLabels (n:=n) hN) z from rfl,
      energyOn,←hmap,Finset.sum_map]
    rfl
  change (Measure.pi fun _ : PathLabel n => gaussianReal 0 1).real
    {z | R≤energyOn (W (owners (bondLabels (n:=n) hN) z)) z}≤_
  rw [hset]
  exact htail

#print axioms neighbour_energy_tail
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
