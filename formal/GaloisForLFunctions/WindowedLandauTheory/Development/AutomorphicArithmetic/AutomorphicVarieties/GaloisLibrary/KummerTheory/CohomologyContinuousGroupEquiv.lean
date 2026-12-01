import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ContinuousConstSMulQuotient
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.RingTheory.Length

/-! A continuous group isomorphism transports continuous first
cohomology and the local conditions given by subgroup restriction. -/

noncomputable section

namespace ReciprocityTheory.Gal

variable {R A G M : Type*} [CommRing R] [Group A] [Group G] [TopologicalSpace A]
    [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem resH1_injective_of_surjective (ρ : Representation R G M) (f : A →* G)
    (hf : Continuous f) (hs : Function.Surjective f) : Function.Injective (resH1 ρ f hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨m, hm⟩ := (mem_coboundaries1 (ρ.comp f) _).mp hx
  refine (mem_coboundaries1 ρ _).mpr ⟨m, fun g => ?_⟩
  obtain ⟨a, rfl⟩ := hs g
  exact hm a

variable (ρ : Representation R G M) (e : A ≃ₜ* G)

theorem resH1_surjective_of_continuousMulEquiv :
    Function.Surjective (resH1 ρ e.toMonoidHom e.continuous) := by
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let w : Z1 ρ := ⟨z.val ∘ e.symm, z.property.1.comp e.symm.continuous, fun g h => by
    have hc := z.property.2 (e.symm g) (e.symm h)
    change z.val (e.symm (g * h)) = z.val (e.symm g) + ρ g (z.val (e.symm h))
    rw [map_mul]
    change z.val (e.symm g * e.symm h) = z.val (e.symm g) +
      ρ (e (e.symm g)) (z.val (e.symm h)) at hc
    rwa [e.apply_symm_apply] at hc⟩
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  rw [resH1, Submodule.mapQ_apply]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext a
  exact congrArg z.val (e.symm_apply_apply a)

def continuousMulEquivH1 : H1 ρ ≃ₗ[R] H1 (ρ.comp e.toMonoidHom) :=
  LinearEquiv.ofBijective (resH1 ρ e.toMonoidHom e.continuous)
    ⟨resH1_injective_of_surjective ρ _ e.continuous e.surjective,
      resH1_surjective_of_continuousMulEquiv ρ e⟩

theorem resH1_continuousMulEquiv_comap_eq_zero_iff (K : Subgroup G) (x : H1 ρ) :
    resH1 (ρ.comp e.toMonoidHom) (K.comap e.toMonoidHom).subtype continuous_subtype_val
      (continuousMulEquivH1 ρ e x) = 0 ↔
      resH1 ρ K.subtype continuous_subtype_val x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change resH1 (ρ.comp e.toMonoidHom) (K.comap e.toMonoidHom).subtype continuous_subtype_val
    (resH1 ρ e.toMonoidHom e.continuous (Submodule.Quotient.mk z)) = 0 ↔ _
  simp only [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_coboundaries1]
  refine exists_congr fun m => ⟨fun h y => ?_, fun h a => ?_⟩
  · let a : K.comap e.toMonoidHom := ⟨e.symm y.val, by
      change e (e.symm y.val) ∈ K
      rw [e.apply_symm_apply]
      exact y.property⟩
    have hEq : e a.val = y.val := e.apply_symm_apply y.val
    have ha : z.val (e a.val) = ρ (e a.val) m - m := h a
    rw [hEq] at ha
    exact ha
  · exact h ⟨e a.val, a.property⟩

theorem length_sha1_eq_of_continuousMulEquiv {ι : Type*} (K : ι → Subgroup G) :
    Module.length R (Sha1 ρ (fun i => (K i).subtype) (fun _ => continuous_subtype_val)) =
      Module.length R (Sha1 (ρ.comp e.toMonoidHom)
        (fun i => ((K i).comap e.toMonoidHom).subtype) (fun _ => continuous_subtype_val)) := by
  let P := Sha1 ρ (fun i => (K i).subtype) (fun _ => continuous_subtype_val)
  let Q := Sha1 (ρ.comp e.toMonoidHom)
    (fun i => ((K i).comap e.toMonoidHom).subtype) (fun _ => continuous_subtype_val)
  let Φ := continuousMulEquivH1 ρ e
  have hPQ (x : H1 ρ) : Φ x ∈ Q ↔ x ∈ P := by
    change (Φ x ∈ (⨅ i : ι, (resH1 _ ((K i).comap e.toMonoidHom).subtype continuous_subtype_val).ker)) ↔
      x ∈ (⨅ i : ι, (resH1 ρ (K i).subtype continuous_subtype_val).ker)
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall_congr' (fun i => resH1_continuousMulEquiv_comap_eq_zero_iff ρ e (K i) x)
  have he : P.map Φ.toLinearMap = Q := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    change Φ.symm x ∈ P ↔ x ∈ Q
    rw [← hPQ, LinearEquiv.apply_symm_apply]
  exact ((Φ.submoduleMap P).trans (LinearEquiv.ofEq _ _ he)).length_eq

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.resH1_continuousMulEquiv_comap_eq_zero_iff

#print axioms ReciprocityTheory.Gal.length_sha1_eq_of_continuousMulEquiv
