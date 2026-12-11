import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.ConditionalMidpoints

/-! # Sign frequencies among genuine scalar entries counted once -/

open Matrix Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation
noncomputable section

/-- Merging labeled record classes preserves their rate when excess label
multiplicity has vanishing density. The lower bound counts omitted records. -/
private theorem merge_records {I : Type*} [Fintype I] (F A : I → ℝ → Finset ℝ)
    (hsub : ∀ i T, A i T ⊆ F i T) (rate a : ℝ)
    (hF : Tendsto (fun T : ℝ => ((Finset.univ.biUnion fun i => F i T).card:ℝ)/T) atTop (𝓝 rate))
    (hM : Tendsto (fun T : ℝ => (∑ i, ((F i T).card:ℝ))/T) atTop (𝓝 rate))
    (hA : Tendsto (fun T : ℝ => (∑ i, ((A i T).card:ℝ))/T) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => ((Finset.univ.biUnion fun i => A i T).card:ℝ)/T) atTop (𝓝 a) := by
  classical
  have hlow := (hF.sub hM).add hA
  rw [sub_self,zero_add] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hA
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    let f := Finset.univ.biUnion fun i => F i T
    let b := Finset.univ.biUnion fun i => A i T
    have hbf : b ⊆ f := by
      intro t ht
      obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨i,hi,hsub i T h⟩
    have hh : f \ b ⊆ Finset.univ.biUnion fun i => F i T \ A i T := by
      intro t ht
      obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr
        ⟨hm,fun h => hn (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)⟩⟩
    have hc : (((f\b).card:ℕ):ℝ) ≤ ∑ i, (((F i T\A i T).card:ℕ):ℝ) := by
      exact_mod_cast (Finset.card_le_card hh).trans Finset.card_biUnion_le
    rw [Finset.card_sdiff_of_subset hbf,Nat.cast_sub (Finset.card_le_card hbf)] at hc
    simp_rw [Finset.card_sdiff_of_subset (hsub _ T),Nat.cast_sub (Finset.card_le_card (hsub _ T))] at hc
    rw [Finset.sum_sub_distrib] at hc
    change (f.card:ℝ)/T-(∑ i, ((F i T).card:ℝ))/T+(∑ i, ((A i T).card:ℝ))/T ≤ (b.card:ℝ)/T
    rw [←sub_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hT.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_biUnion_le
      (s:=Finset.univ) (t:=fun i => A i T))) hT.le

/-- Each anchored sign shadows half of the physical time to exactly a
2^-d share of genuine positive scalar entries, including all endpoint labels.
The assertion gives a disjoint certifying class of the stated density. -/
theorem all_entry_sign_family {K d : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (x : Fin d → Bool)
    [Nontrivial (Fin K → Bool)] :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let V := H.2.isHermitian.eigenvectorUnitary
    let r := physicalArc (1/10)
    let F := entryDates E r
    ∃ A : ℝ → Finset ℝ, (∀ T, A T ⊆ F T) ∧
      (∀ T, ∀ t ∈ A T, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
        z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5) ∧
      Tendsto (fun T : ℝ => ((A T).card:ℝ)/((F T).card:ℝ)) atTop (𝓝 (1/(2:ℝ)^d)) := by
  classical
  intro E V r F
  let I := Fin K → Bool
  let B (p : I×I) := markedDates E p.1 p.2 r (forwardUnitArc r)
  let D := Fintype.card I
  let rate (p : I×I) := r^(D-2)*(max 0 (E p.1-E p.2)/(2*Real.pi))
  let c := 1/(2:ℝ)^d
  have hr : r∈Ioo (0:ℝ) (1/2) := (physicalArc_spec (by norm_num : (0:ℝ)<1/10)
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)).1
  have hE := maximallyProjectiveEnergy_neg hi
  have hrate (p : I×I) : Tendsto (fun T : ℝ => ((B p T).card:ℝ)/T) atTop (𝓝 (rate p)) :=
    markedDates_rate E hE p.1 p.2 ⟨r,hr.1.le,hr.2.le⟩ _ (Or.inr rfl)
  have hfamily (p : I×I) : ∃ A : ℝ→Finset ℝ, (∀ T, A T ⊆ B p T) ∧
      (∀ T, ∀ t ∈ A T, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
        z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5) ∧
      Tendsto (fun T : ℝ => ((A T).card:ℝ)/T) atTop (𝓝 (c*rate p)) := by
    by_cases hg : E p.2<E p.1
    · obtain ⟨A,ha,hs,hf⟩ := sign_entry_family H hi e p.1 p.2 hg x
      refine ⟨A,ha,hs,(hf.mul (hrate p)).congr fun T => ?_⟩
      change (A T).card/(B p T).card*(((B p T).card:ℝ)/T)=(A T).card/T
      by_cases hb : (B p T).card=0
      · have he := Finset.card_le_card (ha T)
        change (A T).card ≤ (B p T).card at he
        rw [hb] at he
        simp [Nat.eq_zero_of_le_zero he,hb]
      · field_simp
    · refine ⟨fun _ => ∅,fun _ => Finset.empty_subset _,fun T t h => (Finset.notMem_empty t h).elim,?_⟩
      simp [rate,max_eq_left (sub_nonpos.mpr (le_of_not_gt hg))]
  choose A hA hs hlim using hfamily
  let S T := Finset.univ.biUnion fun p => A p T
  refine ⟨S,?_,?_,?_⟩
  · intro T t ht
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_biUnion.mpr ⟨p,hp,hA p T h⟩
  · intro T t ht
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp ht
    exact hs p T t h
  let v := r^(D-2)*pairTurnRate E
  have hv : 0<v := mul_pos (pow_pos hr.1 _) (pair_rate_pos E hE)
  have hvsum : ∑ p, rate p = v := by
    dsimp only [rate,v,pairTurnRate]; rw [Finset.mul_sum]
  have hfull : Tendsto (fun T : ℝ => ((F T).card:ℝ)/T) atTop (𝓝 v) :=
    entry_count_rate E hE hr.1 hr.2
  have hB : Tendsto (fun T : ℝ => (∑ p, ((B p T).card:ℝ))/T) atTop (𝓝 v) := by
    simp_rw [Finset.sum_div,←hvsum]
    exact tendsto_finsetSum _ fun p _ => hrate p
  have hC : Tendsto (fun T : ℝ => (∑ p, ((A p T).card:ℝ))/T) atTop (𝓝 (c*v)) := by
    simp_rw [Finset.sum_div,←hvsum,Finset.mul_sum]
    exact tendsto_finsetSum _ fun p _ => hlim p
  have h := (merge_records B A hA v (c*v) hfull hB hC).div hfull hv.ne'
  rw [mul_div_cancel_right₀ _ hv.ne'] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT; exact div_div_div_cancel_right₀ hT.ne' _ _)

#print axioms all_entry_sign_family
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
