import GaloisForLFunctions.HilbertMetric.Kernels.TriangleInputs

/-!
# All reachability ranks for the triangle

The rank sequence from zero through four controls is (0,2,4,5,6)
at zero tilt and (0,2,4,6,6) at nonzero tilt. The total dimension
is six throughout the family.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

theorem pair_size {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (P : Submodule ℝ V) (Q : Submodule ℝ W) :
    finrank ℝ (P.prod Q) = finrank ℝ P + finrank ℝ Q := by
  let f := P.subtype.prodMap Q.subtype
  have hi : Function.Injective f := by
    intro x y e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have he := LinearMap.finrank_range_of_inj hi
  unfold f at he
  rw [LinearMap.range_prodMap,Submodule.range_subtype,Submodule.range_subtype,finrank_prod] at he
  exact he

theorem two_states (r : ℝ) : finrank ℝ (reach (depth_four r) 1) = 2 := by
  have he : filled r 1 =
      (⊤ : Submodule ℝ Duo).prod ((⊥ : Submodule ℝ Duo).prod (⊥ : Submodule ℝ Duo)) := by
    ext ⟨a,b,c⟩
    rw [filled_one]
    exact ⟨fun h => ⟨Submodule.mem_top,h⟩,fun h => h.2⟩
  rw [filled_size,he,pair_size,pair_size,finrank_top,finrank_bot]
  simp only [Duo,finrank_prod,finrank_self]

theorem four_states (r : ℝ) : finrank ℝ (reach (depth_four r) 2) = 4 := by
  have he : filled r 2 =
      (⊤ : Submodule ℝ Duo).prod ((⊤ : Submodule ℝ Duo).prod (⊥ : Submodule ℝ Duo)) := by
    ext ⟨a,b,c⟩
    rw [filled_two]
    exact ⟨fun h => ⟨Submodule.mem_top,Submodule.mem_top,h⟩,fun h => h.2.2⟩
  rw [filled_size,he,pair_size,pair_size,finrank_top,finrank_bot]
  simp only [Duo,finrank_prod,finrank_self]

theorem third_rank (r : ℝ) :
    finrank ℝ (reach (depth_four r) 3) = if r = 0 then 5 else 6 := by
  rw [filled_size]
  split
  · rename_i e
    subst r
    have he : filled 0 3 = (⊤ : Submodule ℝ Duo).prod
        ((⊤ : Submodule ℝ Duo).prod ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ))) := by
      ext ⟨a,b,x,y⟩
      rw [filled_three,or_iff_right (not_not.mpr rfl)]
      exact ⟨fun h => ⟨Submodule.mem_top,Submodule.mem_top,Submodule.mem_top,h⟩,
        fun h => h.2.2.2⟩
    rw [he,pair_size,pair_size,pair_size,finrank_top,finrank_top,finrank_bot]
    simp only [Duo,finrank_prod,finrank_self]
  · rename_i e
    have he : filled r 3 = ⊤ := by
      apply top_unique
      rintro ⟨a,b,c⟩ _
      exact (filled_three _ _ _ _).mpr (Or.inl e)
    rw [he,finrank_top]
    simp only [Six,Duo,finrank_prod,finrank_self]

theorem six_states (r : ℝ) (n : ℕ) (hn : 4 ≤ n) :
    finrank ℝ (reach (depth_four r) n) = 6 := by
  have h := depth_four r
  rw [(horizon_iff h n).mp ((horizon_bound h).trans hn),finrank_top]
  exact volume_loss r

end Triangle

end
end HilbertMetric.PolynomialFrame
