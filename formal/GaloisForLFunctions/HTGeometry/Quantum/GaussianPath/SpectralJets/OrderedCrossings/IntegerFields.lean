import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

/-! # Bounded integer fields separating a finite family of linear measurements -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- One nonzero linear equation fixes a chosen coordinate once all other
coordinates are known. Fewer than M such equations cannot cover an M-grid. -/
theorem avoiding_grid {n M : ℕ} {J : Type*} [Fintype J] (A : J→Fin (n+1)→ℤ)
    (hA : ∀ j, ∃ i, A j i ≠ 0) (hM : Fintype.card J < M) :
    ∃ v : Fin (n+1)→Fin M, ∀ j, ∑ i, A j i*(v i:ℕ) ≠ 0 := by
  classical
  let F (j : J) (v : Fin (n+1)→Fin M) := ∑ i, A j i*(v i:ℕ)
  let bad (j : J) := univ.filter (fun v => F j v=0)
  have hcard (j : J) : (bad j).card ≤ M^n := by
    obtain ⟨i,hi⟩ := hA j
    let π (v : bad j) (k : {l : Fin (n+1) // l≠i}) := v.val k.val
    have hin : Function.Injective π := by
      intro x y he
      apply Subtype.ext
      funext k
      by_cases hk : k=i
      · subst k
        have hx := (mem_filter.mp x.property).2
        have hy := (mem_filter.mp y.property).2
        have hrest : (∑ k∈univ.erase i, A j k*(x.val k:ℕ)) = ∑ k∈univ.erase i, A j k*(y.val k:ℕ) := by
          apply sum_congr rfl
          intro k hk
          rw [show x.val k=y.val k from congrFun he ⟨k,(mem_erase.mp hk).1⟩]
        dsimp only [F] at hx hy
        rw [←sum_erase_add _ _ (mem_univ i)] at hx hy
        have hprod : A j i*(x.val i:ℕ)=A j i*(y.val i:ℕ) := by linarith only [hx,hy,hrest]
        have heq := mul_left_cancel₀ hi hprod
        exact Fin.ext (by exact_mod_cast heq)
      · exact congrFun he ⟨k,hk⟩
    have hh := Fintype.card_le_of_injective π hin
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
      Fintype.card_fin,Nat.add_sub_cancel] using hh
  have hb : (univ.biUnion bad).card < Fintype.card (Fin (n+1)→Fin M) := calc
    _ ≤ ∑ j, (bad j).card := card_biUnion_le
    _ ≤ ∑ _j : J, M^n := sum_le_sum fun j _ => hcard j
    _ < _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,pow_succ]
      change Fintype.card J*M^n < M^n*M
      rw [mul_comm (Fintype.card J)]
      exact Nat.mul_lt_mul_of_pos_left hM (Nat.pow_pos (by omega) : 0<M^n)
  obtain ⟨v,hv⟩ : ∃ v, v∉univ.biUnion bad := by
    by_contra! hall
    have he : univ.biUnion bad=univ := eq_univ_of_forall hall
    simp only [he,card_univ,lt_self_iff_false] at hb
  refine ⟨v,fun j hj => hv (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

#print axioms avoiding_grid
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
