import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.GaussianLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpanningOccupation.EntryBands
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage

/-! # Sampling affordable circuits on the union of positive pair clocks -/
open Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open ReturnExcursions.OriginalWait.PrecisionResponse SharpOccupation
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
open private band_measure from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpanningOccupation.EntryBands

private theorem gap_le_rate {I : Type*} [Fintype I] (E : I→ℝ) (i j : I) :
    (E i-E j)/(2*Real.pi)≤pairTurnRate E := by
  classical
  apply (div_le_div_of_nonneg_right (le_max_right 0 _) (by positivity)).trans
  exact Finset.single_le_sum (f:=fun p : I×I => max 0 (E p.1-E p.2)/(2*Real.pi))
    (fun _ _ => div_nonneg (le_max_left ..) (by positivity)) (Finset.mem_univ (i,j))

private theorem speed_le_rate {K : ℕ} (H : selfAdjoint (Register K)) :
    circuitHamiltonianSpectralWidth H/2 ≤ 4*pairTurnRate (fun j => -H.2.isHermitian.eigenvalues j) := by
  let e := H.2.isHermitian.eigenvalues
  let E := fun j => -e j
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty e
  have hπ : 0<2*Real.pi := by positivity
  have hg := (div_le_iff₀ hπ).mp (gap_le_rate E i j)
  have hR : 0≤pairTurnRate E := Finset.sum_nonneg (fun _ _ => div_nonneg (le_max_left ..) hπ.le)
  change (Finset.univ.sup' Finset.univ_nonempty e - Finset.univ.inf' Finset.univ_nonempty e)/2 ≤ 4*pairTurnRate E
  rw [hj,hi]
  change -e i - -e j ≤ pairTurnRate E*(2*Real.pi) at hg
  linarith only [hg,mul_le_mul_of_nonneg_right Real.pi_lt_four.le hR]

private theorem separated_ticks {g T v w : ℝ} (hg : 0<g)
    (hv : v∈beatDates g T) (hw : w∈beatDates g T) (h : v<w) : (1:ℝ)≤(w-v)*g := by
  obtain ⟨m,_,hm⟩ := Finset.mem_image.mp hv
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hw
  change (m:ℝ)/g=v at hm
  change (n:ℝ)/g=w at hn
  have hm' := (div_eq_iff hg.ne').mp hm
  have hn' := (div_eq_iff hg.ne').mp hn
  have hmn : (m:ℝ)<(n:ℝ) := hm' ▸ hn' ▸ mul_lt_mul_of_pos_right h hg
  have hmn' : m<n := by exact_mod_cast hmn
  have hsucc : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hmn')
  linarith only [hm',hn',hsucc]

/-- Enlarging the tolerance by δ at a cheap collision buys a disjoint
time band on its pair clock. Summing gives a finite-window comparison
which also applies to the minimum gate count on the whole degenerate spectrum. -/
theorem collision_packing {K : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (s : ℕ) (ε : ℝ)
    {δ T : ℝ} (hδ : δ∈Ioc (0:ℝ) 1) (hT : 0≤T) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    let w := fun l => E l/(2*Real.pi)
    let R := pairTurnRate E
    let h := δ/(4*R)
    (((collisionDates w T).filter (fun t => t∈visitSet H s ε)).card:ℝ)*(δ/8) ≤
      ((2:ℝ)^K)^2*R*volume.real (visitSet H s (ε+δ)∩Icc 0 (T+h)) := by
  intro E w R h
  have hmax := maximallyProjectiveEnergy_neg hi
  have hπ : 0<2*Real.pi := by positivity
  have hr₀ : 0≤R := Finset.sum_nonneg (fun _ _ => div_nonneg (le_max_left ..) hπ.le)
  by_cases hr : 0<R
  swap
  · have hz := le_antisymm (le_of_not_gt hr) hr₀
    have hn (p : (Fin K→Bool)×(Fin K→Bool)) : w p.1-w p.2≤0 := by
      rw [show w p.1-w p.2=(E p.1-E p.2)/(2*Real.pi) from (sub_div ..).symm]
      exact (gap_le_rate E _ _).trans_eq hz
    have hc : collisionDates w T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp ht
      simp [beatDates,max_eq_left (hn p)] at hp
    simp [hc,hz]
  have hh : 0<h := div_pos hδ.1 (by positivity)
  have he : h*(4*R)=δ := div_mul_cancel₀ _ (by positivity)
  have hshort : h*R≤1 := by linarith only [he,hδ.2]
  have hw : Function.Injective w := fun i j he => hmax.injective ((div_left_inj' hπ.ne').mp he)
  let M := volume.real (visitSet H s (ε+δ)∩Icc 0 (T+h))
  let G (p : (Fin K→Bool)×(Fin K→Bool)) := (beatDates (w p.1-w p.2) T).filter (fun t => t∈visitSet H s ε)
  have hp (p : (Fin K→Bool)×(Fin K→Bool)) : ((G p).card:ℝ)*(h/2)≤M := by
    let g := w p.1-w p.2
    have hag : g≤R := by
      change E p.1/(2*Real.pi)-E p.2/(2*Real.pi)≤_
      rw [←sub_div]
      exact gap_le_rate E p.1 p.2
    apply band_measure _ _ _ _ _ hh.le
    · intro v hv
      have hb : v∈collisionDates w T := Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,(Finset.mem_filter.mp hv).1⟩
      have ht := (mem_collisionDates w hw hT).mp hb
      exact ⟨ht.1.le,add_le_add_left ht.2.1 h⟩
    · intro v hv u hu hvu
      have hb := (Finset.mem_filter.mp hv).1
      have hg : 0<g := by
        by_contra! hn
        change v∈beatDates g T at hb
        simp [beatDates,max_eq_left hn] at hb
      have hs := separated_ticks hg hb (Finset.mem_filter.mp hu).1 hvu
      have hvg : h*g≤(u-v)*g := ((mul_le_mul_of_nonneg_left hag hh.le).trans hshort).trans hs
      linarith only [(mul_le_mul_iff_left₀ hg).mp hvg]
    · intro v hv t ht
      have h₀ : orbitCircuitDistance H s v≤ε :=
        (hasProjectiveCircuitApproximation_iff_infDist ..).mp (Finset.mem_filter.mp hv).2
      obtain ⟨L,hL,hlip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H s
      have hu := hlip.dist_le_mul (v+t) v
      have ht' : 0≤t := (half_pos hh).le.trans ht.1
      rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg ht'] at hu
      have hstep := mul_le_mul (hL.le.trans (speed_le_rate H)) ht.2 ht' (by positivity : 0≤4*R)
      apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
      change orbitCircuitDistance H s (v+t)≤ε+δ
      change (L:ℝ)*t≤4*R*h at hstep
      linarith only [(abs_le.mp hu).2,hstep,he,h₀]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hp p)
  rw [←Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hb
  rw [counted_once E hmax hT,Nat.cast_sum]
  change (∑ p, ((G p).card:ℝ))*(δ/8)≤_*R*M
  have h' := mul_le_mul_of_nonneg_right hb hr.le
  rw [mul_assoc,show h/2*R=δ/8 by linarith only [he]] at h'
  linarith only [h']

#print axioms collision_packing
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
