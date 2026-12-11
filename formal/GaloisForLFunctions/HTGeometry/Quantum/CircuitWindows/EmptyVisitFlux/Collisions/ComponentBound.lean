import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.ResidenceBound

/-! # At most one collision per pair during a scalar visit -/
open Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
open ReturnExcursions.OriginalWait.PrecisionResponse
open private beatDates from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
variable {I : Type*} [Fintype I]

private theorem in_one_period (g a b T : ℝ) (hg : 0<g) (h : (b-a)*g<1) :
    ((beatDates g T).filter (fun t => t∈Icc a b)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxb,hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyb,hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨m,_,hm⟩ := Finset.mem_image.mp hxb
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hyb
  change (m:ℝ)/g=x at hm
  change (n:ℝ)/g=y at hn
  have hm' := (div_eq_iff hg.ne').mp hm
  have hn' := (div_eq_iff hg.ne').mp hn
  have hmn : (m:ℝ)<(n:ℝ)+1 := by
    have h' := mul_le_mul_of_nonneg_right (show x-y≤b-a by linarith only [hx.2,hy.1]) hg.le
    linarith only [h,h',hm',hn']
  have hnm : (n:ℝ)<(m:ℝ)+1 := by
    have h' := mul_le_mul_of_nonneg_right (show y-x≤b-a by linarith only [hy.2,hx.1]) hg.le
    linarith only [h,h',hm',hn']
  have hm₁ : m<n+1 := by exact_mod_cast hmn
  have hn₁ : n < m+1 := by exact_mod_cast hnm
  have he : m=n := by omega
  exact hm.symm.trans (he ▸ hn)

private theorem fast_pairs_le (w : I→ℝ) :
    ((Finset.univ : Finset (I×I)).filter (fun p => w p.2<w p.1)).card ≤
      Fintype.card I*(Fintype.card I-1)/2 := by
  classical
  let S := (Finset.univ : Finset (I×I)).filter (fun p => w p.2<w p.1)
  let F := S.image Prod.swap
  have hd : Disjoint S F := by
    apply Finset.disjoint_left.mpr
    rintro p hp hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    exact (Finset.mem_filter.mp hq).2.not_gt (Finset.mem_filter.mp hp).2
  have hsub : S∪F⊆(Finset.univ : Finset I).offDiag := by
    intro p hp
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hp with hp|hp
    · exact fun eq => (Finset.mem_filter.mp hp).2.ne (congrArg w eq).symm
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact fun eq => (Finset.mem_filter.mp hq).2.ne (congrArg w eq)
  have hl := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.offDiag_card,Finset.card_univ] at hl
  have he : Fintype.card I*Fintype.card I-Fintype.card I=Fintype.card I*(Fintype.card I-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
  rw [he] at hl
  change S.card≤_
  omega

/-- A whole connected scalar interval contains at most one full relative
turn per unordered pair. This uniform bound includes partial boundary visits. -/
theorem scalar_interval_collision_bound (w : I→ℝ) {r a b T : ℝ} (hr : 0≤r) (hs : r<1/2)
    (hab : a≤b) (hv : ∀ t∈Icc a b, flow w t∈enclosingUnitArc r) :
    ((collisionDates w T).filter (fun t => t∈Icc a b)).card≤Fintype.card I*(Fintype.card I-1)/2 := by
  classical
  let S := (Finset.univ : Finset (I×I)).filter (fun p => w p.2<w p.1)
  let A (p : I×I) := (beatDates (w p.1-w p.2) T).filter (fun t => t∈Icc a b)
  have he : (collisionDates w T).filter (fun t => t∈Icc a b)=S.biUnion A := by
    ext t
    simp only [collisionDates,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and,S,A]
    constructor
    · rintro ⟨⟨p,hp⟩,ht⟩
      refine ⟨p,?_,hp,ht⟩
      by_contra! hn
      simp [beatDates,max_eq_left (sub_nonpos.mpr hn)] at hp
    · rintro ⟨p,_,hp,ht⟩
      exact ⟨⟨p,hp⟩,ht⟩
  rw [he]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _p∈S, 1 := Finset.sum_le_sum fun p hp => in_one_period _ _ _ _ (sub_pos.mpr (Finset.mem_filter.mp hp).2)
      (lt_of_le_of_lt (visit_interval_width hr hs hab hv p.1 p.2) (by linarith only [hs]))
    _ = S.card := by simp
    _ ≤ _ := fast_pairs_le w

#print axioms scalar_interval_collision_bound
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
