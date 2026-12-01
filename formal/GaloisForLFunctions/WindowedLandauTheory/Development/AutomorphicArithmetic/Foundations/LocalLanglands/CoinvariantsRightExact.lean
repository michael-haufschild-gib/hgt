import Mathlib.RepresentationTheory.Coinvariants

/-! A surjection of representations maps the span of coinvariant
relations onto the span of relations of the target. This proves
right exactness directly on the linear quotient. -/

noncomputable section

namespace Representation.Coinvariants

variable {k G U V W : Type*} [Field k] [Group G]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {π : Representation k G U}
    {ρ : Representation k G V} {σ : Representation k G W}

theorem map_ker_eq_of_surjective (g : IntertwiningMap ρ σ) (hg : Function.Surjective g) :
    (ker ρ).map g.toLinearMap = ker σ := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, x⟩, rfl⟩
    change g (ρ a x - x) ∈ ker σ
    rw [map_sub, IntertwiningMap.isIntertwining ρ σ g]
    exact sub_mem_ker a (g x)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, w⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hg w
    refine ⟨ρ a x - x, sub_mem_ker a x, ?_⟩
    change g (ρ a x - x) = σ a (g x) - g x
    rw [map_sub, IntertwiningMap.isIntertwining ρ σ g]

theorem map_surjective (g : IntertwiningMap ρ σ) (hg : Function.Surjective g) :
    Function.Surjective (map ρ σ g) := by
  intro y
  obtain ⟨w, rfl⟩ := mk_surjective σ y
  obtain ⟨v, rfl⟩ := hg w
  exact ⟨mk ρ v, map_mk g v⟩

theorem range_map_eq_ker_map (f : IntertwiningMap π ρ) (g : IntertwiningMap ρ σ)
    (h : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    (hg : Function.Surjective g) :
    LinearMap.range (map π ρ f) = LinearMap.ker (map ρ σ g) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := mk_surjective π x
    have hu : f u ∈ LinearMap.ker g.toLinearMap := by
      rw [← h]
      exact ⟨u, rfl⟩
    have h0 : g (f u) = 0 := hu
    rw [LinearMap.mem_ker, map_mk, map_mk, h0, map_zero]
  · intro y hy
    obtain ⟨v, rfl⟩ := mk_surjective ρ y
    have hv : g v ∈ ker σ := by
      rw [LinearMap.mem_ker, map_mk, mk_eq_zero] at hy
      exact hy
    rw [← map_ker_eq_of_surjective g hg] at hv
    obtain ⟨z, hz, heg⟩ := hv
    have he' : v - z ∈ LinearMap.ker g.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact heg.symm
    rw [← h] at he'
    obtain ⟨u, he⟩ := he'
    change f u = v - z at he
    refine ⟨mk π u, ?_⟩
    rw [map_mk, he, map_sub, (mk_eq_zero _).mpr hz, sub_zero]

end Representation.Coinvariants

#print axioms Representation.Coinvariants.range_map_eq_ker_map
