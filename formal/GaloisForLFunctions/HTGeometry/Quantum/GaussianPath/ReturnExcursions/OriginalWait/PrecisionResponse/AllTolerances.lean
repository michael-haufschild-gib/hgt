import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.FirstCollision
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.CircuitWindows.PairPacking

/-! # A finite exact test for any scalar return window and tolerance -/

open Set MeasureTheory Filter Real Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
open EmptyVisitFlux SharpOccupation PrecisionReturns
open private collision_at_record from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.FirstCollision
open private pair_packing from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.CircuitWindows.PairPacking
noncomputable section

/-- The two endpoints and every positive pair collision in the window. -/
def windowTests {I : Type*} [Fintype I] (w : I→ℝ) (a b : ℝ) : Finset ℝ :=
  insert a (insert b ((collisionDates w b).filter (fun t => a≤t)))

/-- Each ordered energy pair pays at most one boundary tick in addition
to its completed turns. The bound depends only on elapsed time. -/
private theorem card_windowTests {I : Type*} [Fintype I] (E : I→ℝ) (hE : Function.Injective E)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    let w := fun j => E j/(2*π)
    ((windowTests w a b).card:ℝ) ≤ 2+(Fintype.card I:ℝ)^2+(b-a)*pairTurnRate E := by
  classical
  intro w
  have hw : Function.Injective w := fun _ _ h => hE ((div_left_inj' two_pi_pos.ne').mp h)
  let C := (collisionDates w b).filter fun t => a≤t
  let S (p : I×I) := (markedDates E p.1 p.2 0 univ b).filter fun t => t∈Icc a b
  have hsub : C ⊆ Finset.univ.biUnion S := by
    intro t ht
    obtain ⟨ht,hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht₀,htb,hn⟩ := (mem_collisionDates w hw (ha.trans hab)).mp ht
    simp only [Function.Injective,not_forall] at hn
    obtain ⟨i,j,heq,hne⟩ := hn
    have mark (i j : I) (hg : w j<w i) (hc : flow w t j=flow w t i) : t∈S (i,j) := by
      refine Finset.mem_filter.mpr ⟨(mem_markedDates E i j le_rfl zero_lt_one univ t b).mpr
        ⟨ht₀,htb,hg,?_,fun _ _ _ => trivial⟩,hat,htb⟩
      simpa only [AddCircle.coe_zero] using sub_eq_zero.mpr hc
    rcases lt_or_gt_of_ne (hw.ne hne) with h|h
    · exact Finset.mem_biUnion.mpr ⟨(j,i),Finset.mem_univ _,mark j i h heq⟩
    · exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,mark i j h heq.symm⟩
  have hcard : (C.card:ℝ)≤(Fintype.card I:ℝ)^2+(b-a)*pairTurnRate E := by
    calc
      _ ≤ ∑ p, ((S p).card:ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ p : I×I, ((b-a)*(max 0 (E p.1-E p.2)/(2*π))+1) :=
        Finset.sum_le_sum fun p _ => pair_packing E p.1 p.2 0 b a b hab univ
      _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
                            nsmul_eq_mul,mul_one,Fintype.card_prod,Nat.cast_mul,pairTurnRate,pow_two,add_comm]
  have hfin : (windowTests w a b).card≤C.card+2 := by
    change (insert a (insert b C)).card≤C.card+2
    have h₁ := Finset.card_insert_le a (insert b C)
    have h₂ := Finset.card_insert_le b C
    omega
  have hc : ((windowTests w a b).card:ℝ)≤C.card+2 := by exact_mod_cast hfin
  linarith only [hc,hcard]

/-- A positive compact interval contains a scalar fit iff one of its two
endpoints or a genuine pair collision fits at exactly the same error.
All windows and all subsemicircle errors work on one frozen draw. -/
theorem gaussian_scalar_window_tests :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun j => -H.2.isHermitian.eigenvalues j
      let w := fun j => E j/(2*π)
      ∀ a> (0:ℝ), ∀ b≥a, let F := windowTests w a b
        (F.card:ℝ)≤2+((2:ℝ)^K)^2+(b-a)*pairTurnRate E ∧ ∀ e∈Ioo (0:ℝ) (sqrt 2),
          firstVisit H a 0 e≤b ↔ ∃ z∈F, orbitCircuitDistance H 0 z≤e := by
  classical
  filter_upwards [UntouchedSites.gaussian_compact_gate_floor,gaussian_path_all_prefixes_maximally_projective]
    with ω hfloor hspec k
  intro K H E w a ha b hab F
  have hi := (maximallyProjectiveEnergy_neg (hspec k)).injective
  have hw : Function.Injective w := fun _ _ h => hi ((div_left_inj' two_pi_pos.ne').mp h)
  have hb := ha.trans_le hab
  refine ⟨?_,?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      using card_windowTests E hi ha.le hab
  intro e he
  let D := orbitCircuitDistance H 0
  have hv := firstVisit_isLeast H a 0 he.1
  constructor
  · intro hvb
    by_cases hat : D a≤e
    · exact ⟨a,Finset.mem_insert_self ..,hat⟩
    by_cases hbt : D b≤e
    · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hbt⟩
    obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
      (orbitCircuitDistance_lipschitz H 0).continuous.continuousOn
    let d := D m
    have hde : d≤e := (hmin ⟨hv.1.1,hvb⟩).trans ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hv.1.2)
    obtain ⟨κ,hκ,hno⟩ := hfloor k a b ha hab
    have hd : 0<d := hκ.trans (lt_of_not_ge fun hh => hno m hm 0 (by omega)
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hh))
    let z := firstVisit H a 0 d
    have hz := firstVisit_isLeast H a 0 hd
    have hzm : z ≤ m := hz.2 ⟨hm.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr le_rfl⟩
    have hmb : m<b := hm.2.lt_of_ne fun hh => hbt ((congrArg D hh).symm.trans_le hde)
    have hzb := hzm.trans_lt hmb
    have hc := collision_at_record H ⟨hd,hde.trans_lt he.2⟩ (hde.trans_lt (lt_of_not_ge hat))
      (fun _ ht => hmin ht) hzb
    have hzC := (mem_collisionDates w hw hb.le).mpr ⟨ha.trans_le hz.1.1,hzb.le,hc⟩
    exact ⟨z,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzC,hz.1.1⟩)),
      ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hz.1.2).trans hde⟩
  · rintro ⟨z,hz,hfit⟩
    have ht : z∈Icc a b := by
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨le_rfl,hab⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨hab,le_rfl⟩
      obtain ⟨hc,ha'⟩ := Finset.mem_filter.mp hz
      exact ⟨ha',((mem_collisionDates w hw hb.le).mp hc).2.1⟩
    exact (hv.2 ⟨ht.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr hfit⟩).trans ht.2

#print axioms gaussian_scalar_window_tests

/-- Even a tolerance chosen after the draw has a closed affordable collision
within two arc widths of the actual first scalar fit. -/
theorem gaussian_all_first_collision_clocks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      ∀ e∈Ioo (0:ℝ) (sqrt 2), ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a →
        ∀ i j, w j<w i → let v := firstVisit H a 0 e
          ∃ u, IsLeast {t | a≤t ∧ orbitCircuitDistance H 0 t≤e ∧ ¬Function.Injective (flow w t)} u ∧
            v≤u ∧ (u-v)*(w i-w j)≤2*physicalArc e := by
  classical
  filter_upwards [gaussian_scalar_window_tests,gaussian_path_all_prefixes_maximally_projective] with ω htest hi k
  intro K H w e he a ha hout i j hij v
  let r := physicalArc e
  let g := w i-w j
  have hg : 0<g := sub_pos.mpr hij
  have hv := firstVisit_isLeast H a 0 he.1
  have hr := (physicalArc_spec he.1 he.2).1
  have hw : Function.Injective w := fun _ _ hh => (hi k).injective (neg_injective ((div_left_inj' two_pi_pos.ne').mp hh))
  let A := {t | a≤t ∧ orbitCircuitDistance H 0 t≤e ∧ ¬Function.Injective (flow w t)}
  have reach (L : ℝ) (hL : 2*r<L) : ∃ z∈A, z<v+L/g := by
    let B := v+L/g
    have hvB : v<B := lt_add_of_pos_right _ (div_pos ((mul_pos two_pos hr.1).trans hL) hg)
    obtain ⟨b,hb,houtb⟩ : ∃ b∈Icc v B, e<orbitCircuitDistance H 0 b := by
      by_contra! hall
      have hy (t) (ht : t∈Icc v B) : flow w t∈enclosingUnitArc r := (physical_visit H he.1 he.2 t).mpr
        ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr (hall t ht))
      have h := travel_until_depth w hr.1.le le_rfl hr.2 hvB.le hy (hy _ ⟨hvB.le,le_rfl⟩) i j
      change (v+L/g-v)*g≤r+r at h
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hg.ne'] at h
      linarith only [h,hL]
    have hab := hv.1.1.trans hb.1
    obtain ⟨z,hz,hcheap⟩ := ((htest k a ha b hab).2 e he).mp hb.1
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hout.not_ge hcheap).elim
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (houtb.not_ge hcheap).elim
    obtain ⟨hc,haz⟩ := Finset.mem_filter.mp hz
    have hcol := (mem_collisionDates w hw (ha.le.trans hab)).mp hc
    exact ⟨z,⟨haz,hcheap,hcol.2.2⟩,
      (hcol.2.1.lt_of_ne (fun hh => houtb.not_ge (hh ▸ hcheap))).trans_le hb.2⟩
  obtain ⟨z,hz,hzB⟩ := reach 1 (by change 2*physicalArc e<1; linarith only [hr.2])
  let B := v+1/g
  let F := (collisionDates w B).filter (fun t => t∈A)
  have hB := (ha.trans_le hz.1).trans hzB
  have hzF : z∈F := Finset.mem_filter.mpr ⟨(mem_collisionDates w hw hB.le).mpr
    ⟨ha.trans_le hz.1,hzB.le,hz.2.2⟩,hz⟩
  let u := F.min' ⟨z,hzF⟩
  have hu : u∈A := (Finset.mem_filter.mp (F.min'_mem ⟨z,hzF⟩)).2
  have hleast : IsLeast A u := by
    refine ⟨hu,fun t ht => ?_⟩
    by_cases htB : t≤B
    · exact F.min'_le _ (Finset.mem_filter.mpr ⟨(mem_collisionDates w hw hB.le).mpr
        ⟨ha.trans_le ht.1,htB,ht.2.2⟩,ht⟩)
    · exact (F.min'_le _ hzF).trans (hzB.le.trans (le_of_not_ge htB))
  refine ⟨u,hleast,hv.2 ⟨hu.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr hu.2.1⟩,?_⟩
  by_contra! hbad
  obtain ⟨y,hy,hyu⟩ := reach ((u-v)*g) hbad
  rw [mul_div_cancel_right₀ _ hg.ne'] at hyu
  linarith only [hyu,hleast.2 hy]

#print axioms gaussian_all_first_collision_clocks
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
