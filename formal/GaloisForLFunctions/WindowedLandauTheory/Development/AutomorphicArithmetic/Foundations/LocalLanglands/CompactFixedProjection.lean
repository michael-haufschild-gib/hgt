import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactSmoothInvariants
import Mathlib.LinearAlgebra.Projection

/-! Compact averaging is the projection onto invariants along
the coinvariant relations. It commutes with the normalizer. -/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
  (K : Subgroup G) (hK : IsCompact (K : Set G))

include hρ hK in
private theorem compactFixed_isCompl :
    IsCompl (invariants (ρ.comp K.subtype)) (Coinvariants.ker (ρ.comp K.subtype)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact invariants_isCompl_coinvariantKer_of_compact (ρ.comp K.subtype)
    (fun v => (hρ v).preimage continuous_subtype_val)

def compactFixedProjection : Module.End ℂ V :=
  Submodule.projection _ _ (compactFixed_isCompl ρ hρ K hK)

theorem compactFixedProjection_fixed (x : V) :
    compactFixedProjection ρ hρ K hK x ∈ invariants (ρ.comp K.subtype) :=
  Submodule.projection_apply_mem _ _

theorem compactFixedProjection_eq_self {x : V} (hx : x ∈ invariants (ρ.comp K.subtype)) :
    compactFixedProjection ρ hρ K hK x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem compactFixedProjection_act (k : K) (x : V) :
    compactFixedProjection ρ hρ K hK (ρ k.val x) = compactFixedProjection ρ hρ K hK x := by
  have hz : ρ k.val x - x ∈ Coinvariants.ker (ρ.comp K.subtype) :=
    Coinvariants.sub_mem_ker k x
  have hzero := (Submodule.projection_apply_eq_zero_iff (compactFixed_isCompl ρ hρ K hK)).mpr hz
  change compactFixedProjection ρ hρ K hK (ρ k.val x - x) = 0 at hzero
  simpa only [map_sub, sub_eq_zero] using hzero

theorem compactFixedProjection_normalizer {g : G}
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ K) (hg' : ∀ k ∈ K, g⁻¹ * k * g ∈ K) (x : V) :
    compactFixedProjection ρ hρ K hK (ρ g x) = ρ g (compactFixedProjection ρ hρ K hK x) := by
  let P := compactFixedProjection ρ hρ K hK
  let r : Representation ℂ K V := ρ.comp K.subtype
  have hcomm (a b : G) (w : V) : ρ a (ρ b w) = ρ (a * b * a⁻¹) (ρ a w) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel_right]
  have hfixed : ρ g (P x) ∈ r.invariants := by
    intro k
    change ρ k.val (ρ g (P x)) = _
    have h := compactFixedProjection_fixed ρ hρ K hK x
    have hk := h (⟨g⁻¹ * k.val * g, hg' k.val k.2⟩ : K)
    change ρ (g⁻¹ * k.val * g) (P x) = P x at hk
    have h' := congrArg (ρ g) hk
    have he : g * (g⁻¹ * k.val * g) * g⁻¹ = k.val := by group
    rw [hcomm g (g⁻¹ * k.val * g), he] at h'
    exact h'
  have hmap : Coinvariants.ker r ≤ (Coinvariants.ker r).comap (ρ g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, w⟩, rfl⟩
    change ρ g (ρ k.val w - w) ∈ Coinvariants.ker r
    rw [map_sub, hcomm]
    exact Coinvariants.sub_mem_ker (⟨g * k.val * g⁻¹, hg k.val k.2⟩ : K) (ρ g w)
  have hx : x - P x ∈ Coinvariants.ker r :=
    Submodule.sub_projection_mem (compactFixed_isCompl ρ hρ K hK) x
  have hz := (Submodule.projection_apply_eq_zero_iff (compactFixed_isCompl ρ hρ K hK)).mpr (hmap hx)
  change P (ρ g (x - P x)) = 0 at hz
  have hf : P (ρ g (P x)) = ρ g (P x) := compactFixedProjection_eq_self ρ hρ K hK hfixed
  rw [map_sub, map_sub, hf, sub_eq_zero] at hz
  exact hz

end Representation

#print axioms Representation.compactFixedProjection_normalizer
