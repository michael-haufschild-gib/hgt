import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact second finite difference of a sorted isolated doublet -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- Perturb an isolated tie by an amount smaller than the other gaps. Sorting
interchanges just the tied pair on the negative side, giving an exact signed
coordinate difference without taking a derivative at the crossing. -/
theorem sorted_switch {N : ℕ} (v d : Fin N→ℝ) {a b : Fin N} (hab : a<b) {h : ℝ} (hh : 0<h)
    (htie : v a=v b) (hgap : ∀ i j, i<j → (i=a ∧ j=b) ∨ v i+h≤v j)
    (hd : ∀ i, 0≤d i ∧ d i≤h) (ha : d a=0) (hb : d b=h) (i : Fin N) :
    let plus := fun k => v k+d k
    let minus := fun k => v k-d k
    (plus ∘ Tuple.sort plus) i+(minus ∘ Tuple.sort minus) i-2*v i=
      (if i=b then h else 0)-(if i=a then h else 0) := by
  classical
  intro plus minus
  let σ := Equiv.swap a b
  have hmplus : Monotone (plus ∘ Equiv.refl _) := by
    apply monotone_iff_forall_lt.mpr
    intro j k hjk
    change v j+d j≤v k+d k
    rcases hgap j k hjk with ⟨rfl,rfl⟩|hg
    · rw [htie,ha,hb,add_zero]; exact le_add_of_nonneg_right hh.le
    · linarith only [hg,(hd j).2,(hd k).1]
  have hsv (j : Fin N) : v (σ j)=v j := by
    by_cases hja : j=a
    · simpa [σ,hja] using htie.symm
    by_cases hjb : j=b
    · simpa [σ,hjb] using htie
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hmminus : Monotone (minus ∘ σ) := by
    apply monotone_iff_forall_lt.mpr
    intro j k hjk
    change v (σ j)-d (σ j)≤v (σ k)-d (σ k)
    rw [hsv,hsv]
    rcases hgap j k hjk with ⟨rfl,rfl⟩|hg
    · simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right,htie,hb,ha,sub_zero]
      exact sub_le_self _ hh.le
    · linarith only [hg,(hd (σ j)).1,(hd (σ k)).2]
  rw [←Tuple.comp_sort_eq_comp_iff_monotone.mpr hmplus,←Tuple.comp_sort_eq_comp_iff_monotone.mpr hmminus]
  change v i+d i+(v (σ i)-d (σ i))-2*v i=_
  rw [hsv]
  by_cases hia : i=a
  · simp only [hia,σ,Equiv.swap_apply_left,ha,hb,if_neg hab.ne,if_true]; ring
  by_cases hib : i=b
  · simp only [hib,σ,Equiv.swap_apply_right,ha,hb,if_neg hab.ne.symm,if_true]; ring
  · simp only [σ,Equiv.swap_apply_of_ne_of_ne hia hib,if_neg hia,if_neg hib]; ring

#print axioms sorted_switch
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
