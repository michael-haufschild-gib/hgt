import GaloisForLFunctions.HilbertMetric.Kernels.TriangleScale

/-!
# Proper observations and volume orders of the triangle

Every proper restriction is independent of the coupling. Even the
list of orders of all principal Gram determinants, including the
full one, is independent of the coupling.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
theorem all_sites_loss [Fintype ι] (A : Subalgebra ℝ (Orders ι N))
    (ha : ∀ u, (fun _ : ι => u) ∈ A) :
    loss (onSites (liftLaw A) Finset.univ) = loss (liftLaw A) := by
  have hi : Function.Injective (restrictTo A Finset.univ) := by
    intro x y h
    exact Subtype.ext (funext fun i => congrFun h ⟨i,Finset.mem_univ i⟩)
  have h := (onSites_depth (lift_depth A ha) Finset.univ).size
  rw [onSites_jets,LinearMap.finrank_range_of_inj hi,Fintype.card_coe,Finset.card_univ] at h
  exact Nat.add_right_cancel (h.trans (lift_loss A ha).symm)

namespace Triangle
open Bend

theorem single (r : ℝ) (i : Label) :
    onSites (liftLaw (system r)) {i} = ⊤ := by
  rw [system,family_law]
  apply top_unique
  intro y _
  refine ⟨_,base (y ⟨i,Finset.mem_singleton_self _⟩),?_⟩
  funext j
  exact congrArg y (Subtype.ext (Finset.mem_singleton.mp j.property).symm)

theorem empty (r : ℝ) : onSites (liftLaw (system r)) ∅ = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨0,(liftLaw _).zero_mem,funext fun i => False.elim (Finset.notMem_empty _ i.property)⟩

theorem proper {S : Finset Label} (h : S ≠ Finset.univ) (r s : ℝ) :
    onSites (liftLaw (system r)) S = onSites (liftLaw (system s)) S := by
  have hc : S.card < 3 := (Finset.card_lt_iff_ne_univ S).mpr h
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with he | he | he
  · rw [Finset.card_eq_zero.mp he,empty,empty]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
    rw [single,single]
  · obtain ⟨i,j,hn,rfl⟩ := Finset.card_eq_two.mp he
    exact same_pairs hn _ _

theorem same_orders (r s : ℝ) (S : Finset Label) :
    loss (onSites (liftLaw (system r)) S) = loss (onSites (liftLaw (system s)) S) := by
  by_cases h : S = Finset.univ
  · rw [h,all_sites_loss (system r) (diagonal_in _ _),all_sites_loss (system s) (diagonal_in _ _),
      volume_loss,volume_loss]
  · rw [proper h r s]

theorem volume_orders (S : Finset Label) :
    ∃ m : ℕ, ∀ r : ℝ, ∃ p : ℝ[X], (∀ t, 0 < eval t p) ∧
        (principal (shape r) S).det = X^(2*m) * p := by
  refine ⟨loss (onSites (liftLaw (system 0)) S), fun r => ?_⟩
  rw [same_orders 0 r]
  exact volumes (system r) (diagonal_in _ _) S

end Triangle

end
end HilbertMetric.PolynomialFrame
