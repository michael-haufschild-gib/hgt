import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.UniquePair
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates

/-! # Distinct beat dates near any scalar fit -/
open Finset Set Real
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
open ReturnExcursions.OriginalWait.PrecisionResponse
open private phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc
noncomputable section
variable {I : Type*} [Fintype I]

/-- All distinct positive spectral collisions within R of t. -/
def neighbours (w : I→ℝ) (t R : ℝ) : Finset ℝ :=
  (collisionDates w (t+R)).filter fun z => t-R≤z

/-- Every sufficiently fast ordered pair contributes its own full-turn
date to the same physical window around a scalar fit. -/
theorem fast_pair_count (E : I→ℝ) (hE : MaximallyProjectiveEnergy E)
    (S : Finset (I×I)) {r t R : ℝ} (hr : 0≤r) (hR : 0≤R) (ht : R<t) :
    let w (i) := E i/(2*π)
    flow w t∈enclosingUnitArc r →
    (∀ p∈S, w p.2<w p.1 ∧ r≤R*(w p.1-w p.2)) →
      S.card≤(neighbours w t R).card := by
  classical
  intro w hfit hS
  choose n hn using fun p : I×I => integer_beats_of_fit w t hr hfit p.1 p.2
  let g (p : I×I) := w p.1-w p.2
  let u (p : I×I) := (n p:ℝ)/g p
  have data (p : I×I) (hp : p∈S) :
      u p∈Icc (t-R) (t+R) ∧ E p.2<E p.1 ∧ flow w (u p) p.1=flow w (u p) p.2 := by
    obtain ⟨hg,hfast⟩ := hS p hp
    have hg' : 0<g p := sub_pos.mpr hg
    have hturn : u p*g p=(n p:ℝ) := div_mul_cancel₀ _ hg'.ne'
    have hdist := (abs_le.mp (hn p))
    change -(r)≤t*g p-(n p:ℝ) ∧ t*g p-(n p:ℝ)≤r at hdist
    change r≤R*g p at hfast
    refine ⟨⟨(mul_le_mul_iff_of_pos_right hg').mp ?_,
      (mul_le_mul_iff_of_pos_right hg').mp ?_⟩,(div_lt_div_iff_of_pos_right two_pi_pos).mp hg,?_⟩
    · rw [hturn,sub_mul]; linarith only [hdist.2,hfast]
    · rw [hturn,add_mul]; linarith only [hdist.1,hfast]
    · apply sub_eq_zero.mp
      rw [←phase]
      change ((u p*g p:ℝ):UnitAddCircle)=0
      rw [hturn]
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨n p,by simp [zsmul_eq_mul]⟩
  have hpos : 0<t-R := sub_pos.mpr ht
  have hu (p) (hp : p∈S) : 0<u p := hpos.trans_le (data p hp).1.1
  have inj : Set.InjOn u (S:Set (I×I)) := by
    intro p hp q hq he
    obtain ⟨_,hpE,hp'⟩ := data p hp
    obtain ⟨_,hqE,hq'⟩ := data q hq
    exact Collisions.unique_positive_collision E hE (u p) (hu p hp) p.1 p.2 q.1 q.2 hpE hqE hp' (he ▸ hq')
  have hw : Function.Injective w := fun _ _ h => hE.injective ((div_left_inj' two_pi_pos.ne').mp h)
  have hsub : S.image u ⊆ neighbours w t R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hwin,hE',hcol⟩ := data p hp
    exact mem_filter.mpr ⟨(mem_collisionDates w hw ((hR.trans ht.le).trans (le_add_of_nonneg_right hR))).mpr
      ⟨hu p hp,hwin.2,fun hi => hE'.ne' (congrArg E (hi hcol))⟩,hwin.1⟩
  exact (card_image_of_injOn inj).symm.trans_le (card_le_card hsub)

#print axioms fast_pair_count
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
