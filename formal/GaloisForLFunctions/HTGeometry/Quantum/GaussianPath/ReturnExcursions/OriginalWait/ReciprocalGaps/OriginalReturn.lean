import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.BeatDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.ExponentialBulk
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.GaussianLaw

/-! # Near-full rational rank of collision dates around the original scalar return -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Set Real MeasureTheory Filter
open EmptyVisitFlux EmptyVisitFlux.PairClocks SharpOccupation FirstAscent.ThermodynamicEdges
open scoped Classical

/-- Translation of a rank-m rational schedule contributes at most one extra
dimension to the span of its absolute dates. -/
theorem affine_schedule {J : Type*} [Fintype J] {v : J→ℝ} (hi : LinearIndependent ℚ v)
    {m : ℕ} (c : ℝ) (g : Fin m → ℝ) (h : ∀ j, v j-c∈Submodule.span ℚ (Set.range g)) :
    Fintype.card J ≤ m + 1 := by
  let G (i : Option (Fin m)) := i.elim c g
  let L := Submodule.span ℚ (Set.range G)
  letI : FiniteDimensional ℚ L := FiniteDimensional.span_of_finite ℚ (Set.finite_range G)
  have hG : Submodule.span ℚ (Set.range g)≤L :=
    Submodule.span_mono (fun _ ⟨i,hi⟩ => ⟨some i,hi⟩)
  have hc : c∈L := Submodule.subset_span ⟨none,rfl⟩
  have hj (j) : v j∈L := by simpa only [sub_add_cancel] using L.add_mem (hG (h j)) hc
  have hle : Submodule.span ℚ (Set.range v)≤L :=
    Submodule.span_le.mpr fun _ ⟨j,hj'⟩ => hj' ▸ hj j
  calc Fintype.card J = Module.finrank ℚ (Submodule.span ℚ (Set.range v)) := (finrank_span_eq_card hi).symm
       _ ≤ Module.finrank ℚ L := Submodule.finrank_mono hle
       _ ≤ Fintype.card (Option (Fin m)) := finrank_range_le_card (R:=ℚ) G
       _ = _ := by simp

/-- A shifted rank-m schedule covers at most m+1 members of an independent
family, even if the covered subfamily is chosen after the visit. -/
theorem covered_count {J : Type*} [Fintype J] {v : J→ℝ} (hi : LinearIndependent ℚ v)
    {m : ℕ} (c : ℝ) (g : Fin m → ℝ) :
    (univ.filter fun j => v j-c∈Submodule.span ℚ (Set.range g)).card ≤ m + 1 := by
  let A := univ.filter fun j => v j-c∈Submodule.span ℚ (Set.range g)
  have h := affine_schedule (hi.comp (fun i : A => i.val) Subtype.val_injective) c g
    (fun i => (Finset.mem_filter.mp i.property).2)
  simpa only [Fintype.card_coe] using h

/-- All but an exponentially small fraction of eigenlines on a single anchor supply independent
positive beat dates in a bandwidth-scale window about the selected first scalar
fit. The same partner set works simultaneously for all subsemicircle errors. -/
theorem gaussian_original_independent_collision_dates :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w := fun i => -H.2.isHermitian.eigenvalues i/(2*π)
      let P := nearHilbertContinuousCircuitBudget K
      let W := physicalWidth ω (k+1)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∃ a : Bits K, ∃ S : Finset (Bits K), a∉S ∧ ((Finset.univ \ S).card:ℝ) ≤ 42*(2:ℝ)^K*exp (-c*K) ∧
          ∀ e∈Ioo (0:ℝ) (sqrt 2), let v := PrecisionReturns.firstVisit H σ 0 e
            let R := (2*π*physicalArc e)/(3*W/8)
            ∃ z : S→ℝ, (∀ j, z j∈neighbours w v R ∧ flow w (z j) a=flow w (z j) j.val) ∧
              LinearIndependent ℚ z ∧
              (∀ base : S, LinearIndependent ℚ (fun j : {i : S // i≠base} => z j.val-z base)) ∧
              ∀ m : ℕ, ∀ o : ℝ, ∀ g : Fin m → ℝ,
                (univ.filter fun j => z j-o∈Submodule.span ℚ (Set.range g)).card ≤ m + 1 := by
  obtain ⟨c,hc,hbulk⟩ := gaussian_exponential_partners
  obtain ⟨_,hcross⟩ := IncrementClocks.gaussian_path_first_crossing_near_dimension_wait
  refine ⟨c,hc,?_⟩
  filter_upwards [hbulk,hcross,gaussian_independent_rows,gaussian_path_all_prefixes_maximally_projective]
    with ω hb hc₀ hi hs
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hb,hc₀] with k hk hfirst
  intro K H w P W
  obtain ⟨σ,hσ,_,hσ₁,hσ₂,_,_⟩ := hfirst
  obtain ⟨hW,a,S,hgap,hcard⟩ := hk
  have hl : (1:ℝ)<σ := (one_le_pow₀ (by norm_num) : 1≤IncrementClocks.crossingWidth K).trans_lt hσ
  refine ⟨σ,zero_lt_one.trans hl,hσ₁,hσ₂,a,S,fun ha => (hgap a ha).1 rfl,hcard,?_⟩
  intro e he v R
  let E := H.2.isHermitian.eigenvalues
  let r := physicalArc e
  have harc := (physicalArc_spec he.1 he.2).1
  change 0<r ∧ r<1/2 at harc
  have hw : 0<3*W/8 := by change 16≤W at hW; linarith only [hW]
  have hR : 0≤R := div_nonneg (mul_nonneg two_pi_pos.le harc.1.le) hw.le
  have hR₁ : R<1 := by
    apply (div_lt_one hw).mpr
    change 16≤W at hW
    have hh := mul_lt_mul_of_pos_left harc.2 two_pi_pos
    linarith only [hh,hW,pi_lt_four]
  have hvisit := (PrecisionReturns.firstVisit_isLeast H σ 0 he.1).1
  have hf := (physical_visit H he.1 he.2 v).mpr hvisit.2
  have fast (j) (hj : j∈S) : j≠a ∧ r≤R*|w a-w j| := by
    have hgj := hgap j hj
    refine ⟨hgj.1,?_⟩
    have hwabs : |w a-w j| = |E a-E j|/(2*π) := by
      change |(-E a)/(2*π)- -E j/(2*π)|=_
      rw [←sub_div,abs_div,abs_of_pos two_pi_pos,neg_sub_neg,abs_sub_comm]
    rw [hwabs]
    calc r = R*((3*W/8)/(2*π)) := by
             have hWne : W≠0 := by change 16≤W at hW; linarith only [hW]
             dsimp only [R,r]; field_simp [hWne,two_pi_pos.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgj.2 two_pi_pos.le) hR
  obtain ⟨z,hz,hind⟩ := independent_beats E (hs k).injective a (hi (k+1) a) S harc.1.le hR
    (hR₁.trans (hl.trans_le hvisit.1)) hf fast
  refine ⟨z,hz,hind,fun base => ?_,fun _ o g => covered_count hind o g⟩
  · exact (affineIndependent_iff_linearIndependent_vsub ℚ z base).mp hind.affineIndependent

#print axioms covered_count
#print axioms gaussian_original_independent_collision_dates
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
