import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.LocallyConstantCochainFactorization

/-! A locally constant cochain descends simultaneously through a
cofinal system of group quotients and a directed union of coefficients. -/

namespace GroundTheory.ProfCoh

variable {I G B : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {H : I → Type*} [∀ p, Group (H p)] (φ : ∀ p, G →* H p)
  (hφ : ∀ p, Function.Surjective (φ p))
  (hker : ∀ {p q : I}, p ≤ q → (φ q).ker ≤ (φ p).ker)
  (hcofinal : ∀ U : OpenNormalSubgroup G, ∃ p, (φ p).ker ≤ (U : Subgroup G))

include hφ hker hcofinal in
theorem exists_level_factor_of_isLocallyConstant {n : ℕ}
    (A : I → Type*) (of : ∀ p, A p → B)
    (hex : ∀ a : B, ∃ p z, of p z = a)
    (hmono : ∀ {p q : I}, p ≤ q → ∀ z : A p, ∃ w : A q, of q w = of p z)
    (f : (Fin n → G) → B) (hf : IsLocallyConstant f) :
    ∃ (p : I) (g : (Fin n → H p) → A p), ∀ σ, of p (g (⇑(φ p) ∘ σ)) = f σ := by
  classical
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_pi_of_isLocallyConstant hf
  obtain ⟨p₀, hp₀⟩ := hcofinal U
  have hfin : (Set.range f).Finite := hf.range_finite
  choose lev z hz using hex
  obtain ⟨p, hp⟩ := Finset.exists_le (insert p₀ (hfin.toFinset.image lev))
  have hkerle : (φ p).ker ≤ (U : Subgroup G) :=
    (hker (hp p₀ (Finset.mem_insert_self _ _))).trans hp₀
  have hval (g : Fin n → G) : ∃ a : A p, of p a = f g := by
    have hm : f g ∈ hfin.toFinset := by simp
    obtain ⟨a, ha⟩ := hmono (hp _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lev hm))) (z (f g))
    exact ⟨a, ha.trans (hz (f g))⟩
  choose a ha using hval
  let lift (g : Fin n → H p) : Fin n → G := Function.surjInv (hφ p) ∘ g
  refine ⟨p, fun g => a (lift g), fun σ => ?_⟩
  rw [ha]
  refine hU _ _ fun i => hkerle (MonoidHom.mem_ker.2 ?_)
  rw [map_mul, map_inv]
  change (φ p (Function.surjInv (hφ p) (φ p (σ i))))⁻¹ * φ p (σ i) = 1
  rw [Function.surjInv_eq (hφ p) (φ p (σ i)), inv_mul_cancel]

end GroundTheory.ProfCoh
