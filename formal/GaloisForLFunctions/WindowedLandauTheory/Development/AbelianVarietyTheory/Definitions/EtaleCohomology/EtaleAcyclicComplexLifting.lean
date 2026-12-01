import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! In a bounded-below acyclic complex, vanishing positive Ext for the
terms gives vanishing positive Ext for the cycles by dimension shifting.
Maps into cycles then lift from the previous term. -/

noncomputable section

open CategoryTheory Limits Abelian CochainComplex

namespace GlobalTheory.EtC

section DimensionShifting

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

omit [HasExt C] in
private theorem cycles_shortExact (M : CochainComplex C ℤ) (k j : ℤ)
    (hkj : k + 1 = j) (hM : M.ExactAt j) :
    ∃ h : M.iCycles k ≫ M.toCycles k j = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have hw : M.iCycles k ≫ M.toCycles k j = 0 := by
    rw [← cancel_mono (M.iCycles j)]
    simp
  have hp : (ComplexShape.up ℤ).prev j = k := by simp; omega
  have he : Epi (M.toCycles k j) := by
    subst hp
    exact hM.epi_toCycles
  have hlim : IsLimit (KernelFork.ofι (M.iCycles k) hw) :=
    KernelFork.IsLimit.ofι _ _ (fun φ hφ => M.liftCycles φ j (by simp; omega) (by
        have := congrArg (· ≫ M.iCycles j) hφ
        simpa using this))
      (fun φ hφ => by simp) (fun φ hφ m hm => by rw [← cancel_mono (M.iCycles k)]; simpa using hm)
  exact ⟨hw, ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hlim) inferInstance he⟩

private theorem ext_eq_zero_of_shortExact (A : C) {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : ∀ k : ℕ, Subsingleton (Ext.{w} A S.X₁ (k + 1)))
    (h₂ : ∀ k : ℕ, Subsingleton (Ext.{w} A S.X₂ (k + 1))) (n : ℕ) :
    Subsingleton (Ext.{w} A S.X₃ (n + 1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  have hzero : x.comp hS.extClass rfl = (0 : Ext.{w} A S.X₁ (n + 2)) :=
    (h₁ (n + 1)).elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ A hS x rfl hzero
  rw [(h₂ n).elim y 0, Ext.zero_comp] at hy
  exact hy.symm

theorem acyclic_lift_from (A : C) (M : CochainComplex C ℤ) (a : ℤ) [M.IsStrictlyGE a]
    (hM : M.Acyclic) (hExt : ∀ t (n : ℕ), Subsingleton (Ext.{w} A (M.X t) (n + 1)))
    (k : ℤ) (f : A ⟶ M.X (k + 1)) (hf : f ≫ M.d (k + 1) (k + 1 + 1) = 0) :
    ∃ g : A ⟶ M.X k, g ≫ M.d k (k + 1) = f := by
  have hbase (k : ℤ) (hk : k ≤ a) : IsZero (M.cycles k) := by
    obtain ⟨hz, hs⟩ := cycles_shortExact M (k - 1) k (by omega) (hM k)
    letI : Epi (M.toCycles (k - 1) k) := hs.epi_g
    exact IsZero.of_epi (M.toCycles (k - 1) k) (M.isZero_of_isStrictlyGE a (k - 1) (by omega))
  have hac (k : ℤ) (hk : a ≤ k) (n : ℕ) : Subsingleton (Ext.{w} A (M.cycles k) (n + 1)) := by
    induction k, hk using Int.leInduction generalizing n with
    | base =>
      letI := (hbase a le_rfl).injective
      exact Ext.subsingleton_of_injective A _ n
    | succ k hk ih =>
      obtain ⟨_, hS⟩ := cycles_shortExact M k (k + 1) rfl (hM (k + 1))
      exact ext_eq_zero_of_shortExact A hS ih (hExt k) n
  have hZ : Subsingleton (Ext.{w} A (M.cycles k) 1) := by
    by_cases hk : a ≤ k
    · exact hac k hk 0
    · letI := (hbase k (by omega)).injective
      exact Ext.subsingleton_of_injective A _ 0
  obtain ⟨hz, hs⟩ := cycles_shortExact M k (k + 1) rfl (hM (k + 1))
  let S := ShortComplex.mk (M.iCycles k) (M.toCycles k (k + 1)) hz
  let y : A ⟶ S.X₃ := M.liftCycles f (k + 1 + 1) (by simp) hf
  have hy : (Ext.mk₀ y).comp hs.extClass rfl = (0 : Ext.{w} A (M.cycles k) 1) := hZ.elim _ _
  obtain ⟨z, h⟩ := Ext.covariant_sequence_exact₃ A hs (Ext.mk₀ y) rfl hy
  obtain ⟨g, rfl⟩ := Ext.mk₀_bijective A S.X₂ |>.2 z
  have hg : g ≫ S.g = y := Ext.mk₀_bijective A S.X₃ |>.1 (by
    rw [Ext.mk₀_comp_mk₀] at h
    exact h)

  refine ⟨g, ?_⟩
  have h := congrArg (· ≫ M.iCycles (k + 1)) hg
  simpa only [S, y, Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.liftCycles_i] using h

end DimensionShifting

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.acyclic_lift_from
