import GaloisForLFunctions.HilbertMetric.Kernels.IncomingTrial

/-!
# Dimension of the constrained part of the update

With n+1 distinct controls, one external input space and exactly the
first n steps of controllability are specified inside the input ports.
The update is fully determined on its ports at the first repeated rank.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

theorem ports_size {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (P : Submodule ℝ V) :
    finrank ℝ (P.prod (⊤ : Submodule ℝ W)) = finrank ℝ P + finrank ℝ W := by
  let f := P.subtype.prodMap (LinearMap.id : End ℝ W)
  have hi : Function.Injective f := by
    intro x y e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext h₁) h₂
  have he := LinearMap.finrank_range_of_inj hi
  unfold f at he
  rw [LinearMap.range_prodMap,Submodule.range_subtype,
    LinearMap.range_id,finrank_prod] at he
  exact he

variable [Fintype ι]

theorem trials_size (h : Depth N L) {S : Finset ℝ} (hs : S.Nonempty) :
    finrank ℝ (trials h S) = finrank ℝ (reach h (S.card-1)) + Fintype.card ι := by
  letI := h.finite
  obtain ⟨t,ht⟩ := hs
  have he := (Submodule.equivMapOfInjective (removeTrial h t) (remove_inj h t)
    (trials h (insert t (S.erase t)))).finrank_eq
  rw [remove_span h (Finset.notMem_erase t S),ports_size,size_seen,finrank_pi,
    Finset.insert_erase ht,show (S.erase t).card = S.card-1 from
      by have := Finset.card_erase_add_one ht;omega] at he
  exact he

theorem trials_full (h : Depth N L) {S : Finset ℝ} (hs : S.Nonempty) :
    trials h S = ⊤ ↔ horizon h < S.card := by
  letI := h.finite
  have hm := Finset.card_pos.mpr hs
  rw [Submodule.eq_top_iff_finrank_eq,trials_size h hs,finrank_prod,finrank_pi,
    Nat.add_right_cancel_iff,← Submodule.eq_top_iff_finrank_eq,← horizon_iff]
  omega

end Memory

end
end HilbertMetric.PolynomialFrame
