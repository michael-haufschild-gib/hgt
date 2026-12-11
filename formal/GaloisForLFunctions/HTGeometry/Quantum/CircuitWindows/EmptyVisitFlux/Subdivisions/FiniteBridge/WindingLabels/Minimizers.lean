import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.FirstVisits
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.Lifts
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.OrderedWords

/-! # The one or two winding labels attaining the true first visit -/

open Filter MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
open SharpOccupation
noncomputable section
open private no_cross_relation half_tie from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.OrderedWords

/-- All the closed winding labels that contain a fixed physical date. -/
def labelsAt {d : ℕ} (w : Fin d → ℝ) (t : ℝ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun x => t∈cell w x

private theorem unequal_bits_tie {d : ℕ} {w : Fin d → ℝ} {t : ℝ} {x y : Fin d → Bool}
    (hx : t∈cell w x) (hy : t∈cell w y) {j : Fin d} (hxy : x j≠y j) :
    ∃ m : ℤ, 2*(t*turnSpeed w j)=(2*m+1:ℤ) := by
  obtain ⟨n,hn⟩ := lifts_of_mem w x hx
  obtain ⟨p,hp⟩ := lifts_of_mem w y hy
  apply half_tie (a := n j) (b := p j) _ (hn j).1 (hp j).1
  intro h
  have hv := (hn j).2.trans ((h ▸ (hp j).2).symm)
  exact hxy (by cases h₁ : x j <;> cases h₂ : y j <;> simp_all)

/-- Rational independence allows at most one coordinate to be at a winding
tie. Hence no more than two labels can share a physical date. -/
theorem labelsAt_card_le_two {d : ℕ} (w : Fin d → ℝ) (hw : RationallyIndependentFrequency w)
    (t : ℝ) : (labelsAt w t).card ≤ 2 := by
  classical
  let F := labelsAt w t
  have hcell {x} (hx : x∈F) : t∈cell w x := (Finset.mem_filter.mp hx).2
  by_cases ht : ∃ i : Fin d, ∃ m : ℤ, 2*(t*turnSpeed w i)=(2*m+1:ℤ)
  · obtain ⟨i,m,hm⟩ := ht
    have hinj : Set.InjOn (fun x : Fin d → Bool => x i) (↑F) := by
      intro x hx y hy he
      funext j
      by_contra! hj
      have hne : i≠j := fun h => hj (h ▸ he)
      obtain ⟨n,hn⟩ := unequal_bits_tie (hcell hx) (hcell hy) hj
      apply no_cross_relation (turnSpeed_independent hw) hne (a := 2*n+1) (b := 2*m+1) (by omega)
      rw [←hn,←hm]
      ring
    have hc : F.card ≤ (Finset.univ : Finset Bool).card :=
      Finset.card_le_card_of_injOn (fun x : Fin d → Bool => x i) (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ,Fintype.card_bool] using hc
  · have hc : F.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      funext j
      by_contra! hj
      exact ht ⟨j,unequal_bits_tie (hcell hx) (hcell hy) hj⟩)
    exact hc.trans (by decide)

/-- Two distinct labels occur exactly at a half-winding tie. -/
theorem labelsAt_card_eq_two_iff {d : ℕ} (w : Fin d → ℝ) (hw : RationallyIndependentFrequency w)
    (t : ℝ) : (labelsAt w t).card = 2 ↔ ∃ j, Real.cos (t*w j/2)=0 := by
  classical
  have hupper := labelsAt_card_le_two w hw t
  constructor
  · intro he
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (labelsAt w t).card)
    obtain ⟨j,hj⟩ : ∃ j, x j≠y j := Function.ne_iff.mp hne
    have hcx := (Finset.mem_filter.mp hx).2 j
    have hcy := (Finset.mem_filter.mp hy).2 j
    refine ⟨j,?_⟩
    cases hxj : x j <;> cases hyj : y j <;> simp_all only [Bool.false_eq_true,
      if_false,if_true,one_mul,neg_one_mul,ne_eq,not_true_eq_false] <;> linarith only [hcx,hcy]
  · rintro ⟨j,hj⟩
    obtain ⟨x,hx⟩ := exists_cell w t
    let y := Function.update x j (!(x j))
    have hmem (z : Fin d → Bool) (hz : t∈cell w z) : z∈labelsAt w t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have hy : t∈cell w y := by
      intro l
      by_cases h : l=j
      · subst l; rw [hj,mul_zero]
      · simpa only [y,Function.update_of_ne h] using hx l
    have hne : x≠y := by
      intro h
      have hh := congrFun h j
      simp only [y,Function.update_self] at hh
      cases hxj : x j <;> simp [hxj] at hh
    have hlow := Finset.one_lt_card.mpr ⟨x,hmem x hx,y,hmem y hy,hne⟩
    omega

/-- An attained marked clock minimizes exactly when its closed cell contains
the first affordable date. This gives an exact test even at winding ties. -/
theorem minimizing_iff {K d : ℕ} (H : selfAdjoint (Register K)) (e : (Fin K → Bool) ≃ Fin (d+1))
    (a : ℝ) (s : ℕ) (x : Fin d → Bool)
    (hm : IsLeast (affordableAfter H e a s x) (sInf (affordableAfter H e a s x))) :
    sInf (affordableAfter H e a s x)=PrecisionReturns.firstVisit H a s (1/10) ↔
      PrecisionReturns.firstVisit H a s (1/10) ∈ cell (frequency H e) x := by
  have hv := PrecisionReturns.firstVisit_isLeast H a s (by norm_num : (0:ℝ)<1/10)
  constructor
  · intro h
    exact h ▸ hm.1.2.1
  · intro hx
    exact le_antisymm (hm.2 ⟨hv.1.1,hx,hv.1.2⟩) (hv.2 ⟨hm.1.1,hm.1.2.2⟩)

/-- At every origin and every budget on all large prefixes, the complete
set of minimizing labels consists of the one or two labels of the first date. -/
theorem gaussian_winding_minimizers :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∃ e : (Fin K → Bool) ≃ Fin (d+1), ∀ (a : ℝ) (s : ℕ),
        let v := PrecisionReturns.firstVisit H a s (1/10)
        let F := Finset.univ.filter fun x => sInf (affordableAfter H e a s x)=v
        F=labelsAt (frequency H e) v ∧ F.Nonempty ∧ F.card ≤ 2 := by
  obtain ⟨_,h⟩ := gaussian_first_winding_visits
  filter_upwards [h] with ω hω
  filter_upwards [hω] with k hk
  intro K d H
  obtain ⟨e,hi,he⟩ := hk
  refine ⟨e,?_⟩
  intro a s v F
  have heq : F=labelsAt (frequency H e) v := by
    ext x
    simpa only [F,labelsAt,Finset.mem_filter,Finset.mem_univ,true_and] using
      minimizing_iff H e a s x (((he a s).1 x).1)
  obtain ⟨x,hx⟩ := exists_cell (frequency H e) v
  refine ⟨heq,⟨x,?_⟩,heq ▸ labelsAt_card_le_two _ hi v⟩
  rw [heq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩

#print axioms gaussian_winding_minimizers
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
