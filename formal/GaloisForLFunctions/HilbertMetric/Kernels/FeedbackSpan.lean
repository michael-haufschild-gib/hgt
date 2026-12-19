import GaloisForLFunctions.HilbertMetric.Kernels.AddFeedback

/-!
# Transport from measurements to ordinary input histories

The product of the cancelling maps commutes with the time step and
changes each letter only by a shifted reachable state. Hence it takes
the observed states at any n controls onto the states filled in n steps.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def Transport (h : Depth N L) (S : Finset ℝ) (D : End ℝ (State L)) :=
  Function.Injective D ∧ D.comp (advance h) = (advance h).comp D ∧
  (seen h S).map D = reach h S.card ∧
  ∀ a, D (input L a)-input L a ∈ (reach h S.card).map (advance h)

theorem same_start {P : Submodule ℝ (State L)} {D : End ℝ (State L)}
    (e : ∀ a, D (input L a)-input L a ∈ P) :
    (LinearMap.range (input L)).map D ⊔ P = LinearMap.range (input L) ⊔ P := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,e a,add_sub_cancel _ _⟩
  · refine sup_le ?_ le_sup_right
    rintro _ ⟨a,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,_,P.neg_mem (e a),
      by rw [← sub_eq_add_neg,sub_sub_cancel]⟩

theorem next_start {h : Depth N L} {S : Finset ℝ} {D : End ℝ (State L)}
    (u : Transport h S D) (t : ℝ) (a : ι → ℝ) :
    (D.comp (cancelAt h t)) (input L a) - input L a ∈
      (reach h (S.card+1)).map (advance h) := by
  have he := u.2.2.2 a
  have hi : D (input L a) ∈ reach h (S.card+1) :=
    Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,he,add_sub_cancel _ _⟩
  have hd : D (advance h (input L a)) = advance h (D (input L a)) :=
    LinearMap.congr_fun u.2.1 _
  rw [LinearMap.comp_apply,cancel_value,map_sub,map_smul,hd,sub_right_comm]
  exact Submodule.sub_mem _ (Submodule.map_mono (grow h S.card) he)
    (Submodule.smul_mem _ _ ⟨_,hi,rfl⟩)

theorem transport (h : Depth N L) (S : Finset ℝ) :
    ∃ D, Transport h S D := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id,fun _ _ e => e,rfl,?_,?_⟩
    · rw [Submodule.map_id,Finset.card_empty,reach]
      exact bot_unique ((seen_le _ _ _).mpr (by simp))
    intro a
    rw [LinearMap.id_apply,sub_self]
    exact Submodule.zero_mem _
  | @insert t S ht ih =>
    obtain ⟨D,u⟩ := ih
    refine ⟨D.comp (cancelAt h t),u.1.comp (cancel_injective h t),?_,?_,?_⟩
    · apply LinearMap.ext
      intro x
      have e : cancelAt h t (advance h x) = advance h (cancelAt h t x) :=
        LinearMap.congr_fun (cancel_commute h t) x
      change D (cancelAt h t (advance h x)) = advance h (D (cancelAt h t x))
      rw [e]
      exact LinearMap.congr_fun u.2.1 _
    · rw [Finset.card_insert_of_notMem ht,Submodule.map_comp,insert_seen h ht,Submodule.map_sup,
        ← Submodule.map_comp (advance h),u.2.1,Submodule.map_comp,u.2.2.1]
      exact same_start u.2.2.2
    · rw [Finset.card_insert_of_notMem ht]
      exact next_start u t

theorem size_seen (h : Depth N L) (S : Finset ℝ) :
    finrank ℝ (seen h S) = finrank ℝ (reach h S.card) := by
  obtain ⟨D,u⟩ := transport h S
  rw [← u.2.2.1]
  exact (Submodule.equivMapOfInjective D u.1 (seen h S)).finrank_eq

end Memory

end
end HilbertMetric.PolynomialFrame
