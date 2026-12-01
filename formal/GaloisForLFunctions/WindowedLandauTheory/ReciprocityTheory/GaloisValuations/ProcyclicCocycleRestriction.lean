import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IndexTwoCocycleRestriction
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! A cocycle vanishing on the kernel of a compact cyclic-image
quotient is determined by its value on a lift of a topological
generator. Surjective coboundary evaluation gives injective restriction
on first cohomology. -/

noncomputable section

namespace ReciprocityTheory.Gal

variable {R G U M : Type*} [CommRing R] [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

private theorem cocycle_zero_of_generator (ρ : Representation R G M) (φ : G →* U)
    (hφ : Continuous φ) (γ : G) (hgen : φ.range ≤ (Subgroup.zpowers (φ γ)).topologicalClosure)
    (z : Z1 ρ) (hker : ∀ g ∈ φ.ker, z.val g = 0) (hγ : z.val γ = 0) :
    z = 0 := by
  have hzero : z.val 1 = 0 := by
    have h := z.property.2 1 1
    simp only [one_mul, map_one, Module.End.one_apply] at h
    exact left_eq_add.mp h
  let Z : Subgroup G :=
    { carrier := {g | z.val g = 0}
      one_mem' := hzero
      mul_mem' := by
        intro g h hg hh
        change z.val g = 0 at hg
        change z.val h = 0 at hh
        change z.val (g * h) = 0
        rw [z.property.2, hg, hh, map_zero, add_zero]
      inv_mem' := by
        intro g hg
        change z.val g = 0 at hg
        have hz := z.property.2 g g⁻¹
        rw [mul_inv_cancel, hzero, hg, zero_add] at hz
        have h := congrArg (ρ g⁻¹) hz.symm
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at h
        exact h }
  have hZ : IsClosed (Z : Set G) := isClosed_singleton.preimage z.property.1
  have hclosed : IsClosed (Z.map φ : Set U) := hZ.isCompact.image hφ |>.isClosed
  have hle : φ.range ≤ Z.map φ := hgen.trans (Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (show φ γ ∈ Z.map φ from ⟨γ, hγ, rfl⟩)) hclosed)
  apply Subtype.ext
  funext g
  obtain ⟨h, hh, he⟩ := hle (show φ g ∈ φ.range from ⟨g, rfl⟩)
  have hk : h⁻¹ * g ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have hg : g ∈ Z := by
    simpa only [mul_inv_cancel_left] using Z.mul_mem hh (hker _ hk)
  exact hg

theorem resH1_injective_of_procyclic_image (ρ : Representation R G M) (hρ : ContAction ρ)
    (φ : G →* U) (hφ : Continuous φ) (γ : G)
    (hgen : φ.range ≤ (Subgroup.zpowers (φ γ)).topologicalClosure)
    (htriv : ∀ g ∈ φ.ker, ρ g = 1) (hγ : Function.Surjective fun m : M => ρ γ m - m) :
    Function.Injective (resH1 ρ φ.ker.subtype continuous_subtype_val) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  have hvanish : ∀ g ∈ φ.ker, z.val g = 0 := by
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).mp hx
    intro g hg
    have h := hm ⟨g, hg⟩
    change z.val g = ρ g m - m at h
    simpa only [htriv g hg, Module.End.one_apply, sub_self] using h
  obtain ⟨m, hm⟩ := hγ (z.val γ)
  let b : Z1 ρ := ⟨d0 ρ m, coboundary_mem_Z1 ρ hρ m⟩
  have hb (g : G) : b.val g = ρ g m - m := rfl
  have he := cocycle_zero_of_generator ρ φ hφ γ hgen (z - b) (by
    intro g hg
    change z.val g - b.val g = 0
    rw [hvanish g hg, hb, htriv g hg, Module.End.one_apply, sub_self, sub_zero]) (by
    change z.val γ - b.val γ = 0
    rw [hb]
    exact sub_eq_zero.mpr hm.symm)
  rw [sub_eq_zero] at he
  rw [Submodule.Quotient.mk_eq_zero]
  exact (mem_coboundaries1 ρ z).mpr ⟨m, fun g => by rw [he, hb]⟩

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.resH1_injective_of_procyclic_image
