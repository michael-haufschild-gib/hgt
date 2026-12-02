import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.PeriodicCohomologyProducts

/-! Reindexing a cyclic group along an isomorphism preserves the
generator difference, norm and their kernel-mod-image groups. -/

noncomputable section

namespace GroundTheory.Global

open GroundTheory.GroupCoh

section ChangeOfGroup

variable {k H G V W : Type*} [CommRing k] [Group H] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ' : Representation k H V} {ρ : Representation k G W}

theorem cycSubOne_mulEquiv (e : H →* G) (f : V ≃+ W) (hf : ∀ h x, f (ρ' h x) = ρ (e h) (f x))
    (τ : H) (x : V) : f (cycSubOne ρ' τ x) = cycSubOne ρ (e τ) (f x) := by
  rw [cycSubOne_apply, cycSubOne_apply, map_sub, hf]

variable [Fintype H] [Fintype G]

theorem cycNorm_mulEquiv (e : H ≃* G) (f : V ≃+ W) (hf : ∀ h x, f (ρ' h x) = ρ (e h) (f x))
    (x : V) : f (cycNorm ρ' x) = cycNorm ρ (f x) := by
  rw [cycNorm_apply, cycNorm_apply, map_sum]
  simp_rw [hf]
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl

def cycTateZeroEquivOfMulEquiv (e : H ≃* G) (f : V ≃+ W) (hf : ∀ h x, f (ρ' h x) = ρ (e h) (f x))
    (τ : H) : CycTateZero ρ' τ ≃+ CycTateZero ρ (e τ) :=
  kerModRangeCongr f (cycSubOne_mulEquiv e.toMonoidHom f hf τ) (cycNorm_mulEquiv e f hf)

def cycTateNegOneEquivOfMulEquiv (e : H ≃* G) (f : V ≃+ W)
    (hf : ∀ h x, f (ρ' h x) = ρ (e h) (f x)) (τ : H) :
    CycTateNegOne ρ' τ ≃+ CycTateNegOne ρ (e τ) :=
  kerModRangeCongr f (cycNorm_mulEquiv e f hf) (cycSubOne_mulEquiv e.toMonoidHom f hf τ)

theorem cycHerbrand_eq_of_mulEquiv (e : H ≃* G) (f : V ≃+ W)
    (hf : ∀ h x, f (ρ' h x) = ρ (e h) (f x)) (τ : H) :
    (HasHerbrandQuotient (cycSubOne ρ' τ) (cycNorm ρ') ↔
      HasHerbrandQuotient (cycSubOne ρ (e τ)) (cycNorm ρ)) ∧
    cycHerbrand ρ' τ = cycHerbrand ρ (e τ) := by
  have e0 := (cycTateZeroEquivOfMulEquiv e f hf τ).toEquiv
  have e1 := (cycTateNegOneEquivOfMulEquiv e f hf τ).toEquiv
  refine ⟨?_, ?_⟩
  · exact ⟨fun h ↦ ⟨Finite.of_equiv _ e0 (h := h.1), Finite.of_equiv _ e1 (h := h.2)⟩,
      fun h ↦ ⟨Finite.of_equiv _ e0.symm (h := h.1), Finite.of_equiv _ e1.symm (h := h.2)⟩⟩
  · rw [cycHerbrand_eq, cycHerbrand_eq, Nat.card_congr e0, Nat.card_congr e1]

omit [Fintype H] [Fintype G] in

theorem mem_zpowers_mulEquiv (e : H ≃* G) {τ : H} (hτ : ∀ h, h ∈ Subgroup.zpowers τ) (g : G) :
    g ∈ Subgroup.zpowers (e τ) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hτ (e.symm g))
  refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
  rw [← map_zpow, hn, MulEquiv.apply_symm_apply]

end ChangeOfGroup

end GroundTheory.Global

#print axioms GroundTheory.Global.cycHerbrand_eq_of_mulEquiv
