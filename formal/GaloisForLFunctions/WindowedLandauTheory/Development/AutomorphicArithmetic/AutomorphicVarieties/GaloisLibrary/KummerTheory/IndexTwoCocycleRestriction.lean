import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem

/-! For a subgroup of index at most two, a cocycle vanishing on the
subgroup is determined by its value at a coset representative. That
value is fixed by the subgroup and negated by the representative. -/

noncomputable section

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

variable (ρ : Representation R G M) (H : Subgroup G)

omit [TopologicalSpace G] in
theorem exists_indexTwoRepresentative (hH : H.index ∣ 2) :
    H.Normal ∧ ∃ γ : G, γ * γ ∈ H ∧ ∀ g : G, g ∈ H ∨ g * γ ∈ H := by
  rcases (Nat.dvd_prime Nat.prime_two).mp hH with h | h
  · rw [Subgroup.index_eq_one] at h
    subst H
    exact ⟨inferInstance, 1, trivial, fun _ => Or.inl trivial⟩
  · obtain ⟨γ, hγ⟩ := Subgroup.index_eq_two_iff.mp h
    have hγout : γ ∉ H := by
      rcases hγ 1 with h₁ | h₁
      · exact (h₁.2 H.one_mem).elim
      · simpa only [one_mul] using h₁.2
    exact ⟨Subgroup.normal_of_index_eq_two h, γ, ((hγ γ).or.resolve_right hγout),
      fun g => (hγ g).or.symm⟩

/-- The continuous cocycles vanishing on the subgroup. -/
abbrev VanishingCocycles :=
  LinearMap.ker (restrictCocycles1 ρ H.subtype continuous_subtype_val)

variable {ρ H}

theorem vanishingCocycles_apply_of_mem (z : VanishingCocycles ρ H)
    {g : G} (hg : g ∈ H) : z.val.val g = 0 := by
  have h := congrArg (fun c : Z1 (ρ.comp H.subtype) => c.val ⟨g, hg⟩)
    (LinearMap.mem_ker.mp z.property)
  exact h

theorem vanishingCocycles_eval_mem_invariants (hH : H.Normal) (γ : G)
    (z : VanishingCocycles ρ H) : z.val.val γ ∈ H0 (ρ.comp H.subtype) := by
  intro u
  have hu : γ⁻¹ * u.val * γ ∈ H := by
    simpa only [inv_inv] using hH.conj_mem u.val u.property γ⁻¹
  have hc : u.val * γ = γ * (γ⁻¹ * u.val * γ) := by simp [mul_assoc]
  have hl := z.val.property.2 u.val γ
  have hr := z.val.property.2 γ (γ⁻¹ * u.val * γ)
  rw [vanishingCocycles_apply_of_mem z u.property, zero_add] at hl
  rw [vanishingCocycles_apply_of_mem z hu, map_zero, add_zero] at hr
  exact hl.symm.trans ((congrArg z.val.val hc).trans hr)

theorem vanishingCocycles_eq_zero_of_eval {γ : G}
    (hγ : ∀ g : G, g ∈ H ∨ g * γ ∈ H)
    (z : VanishingCocycles ρ H) (hz : z.val.val γ = 0) : z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rcases hγ g with hg | hg
  · exact vanishingCocycles_apply_of_mem z hg
  · have h := z.val.property.2 g γ
    rw [vanishingCocycles_apply_of_mem z hg, hz, map_zero, add_zero] at h
    exact h.symm

theorem vanishingCocycles_eval_neg {γ : G} (hγ : γ * γ ∈ H)
    (z : VanishingCocycles ρ H) : ρ γ (z.val.val γ) = -z.val.val γ := by
  have h := z.val.property.2 γ γ
  rw [vanishingCocycles_apply_of_mem z hγ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

variable (ρ H)

theorem coboundary_mem_Z1 (hρ : ContAction ρ) (m : M) : d0 ρ m ∈ Z1 ρ := by
  refine ⟨(hρ.comp (continuous_id.prodMk continuous_const)).sub continuous_const, ?_⟩
  intro g h
  rw [amitsur_d0_apply, amitsur_d0_apply, amitsur_d0_apply,
    map_mul, Module.End.mul_apply, map_sub]
  abel

/-- Coboundaries of subgroup-invariant vectors vanish on the subgroup. -/
def vanishingCoboundary (hρ : ContAction ρ) :
    H0 (ρ.comp H.subtype) →ₗ[R] VanishingCocycles ρ H where
  toFun m := ⟨⟨d0 ρ m.val, coboundary_mem_Z1 ρ hρ m.val⟩, by
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      funext u
      change ρ u.val m.val - m.val = 0
      exact sub_eq_zero.mpr (m.property u)⟩
  map_add' m n := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (d0 ρ) m.val n.val
  map_smul' a m := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (d0 ρ) a m.val

@[simp]
theorem vanishingCoboundary_apply (hρ : ContAction ρ)
    (m : H0 (ρ.comp H.subtype)) (g : G) :
    (vanishingCoboundary ρ H hρ m).val.val g = ρ g m.val - m.val := rfl

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.vanishingCocycles_eval_neg
#print axioms ReciprocityTheory.Gal.vanishingCoboundary
