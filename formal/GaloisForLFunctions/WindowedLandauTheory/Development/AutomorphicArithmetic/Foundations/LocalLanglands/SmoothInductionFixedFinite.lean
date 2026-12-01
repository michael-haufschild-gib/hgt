import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RepresentationTheory.Invariants

/-! With a compact set of representatives for the inducing
subgroup's left cosets, fixed vectors of smooth induction are
controlled by finitely many evaluations. -/

noncomputable section

namespace Representation

universe u

variable {G : Type u} {H V : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] (f : H →* G) (ρ : Representation ℂ H V)

/-- The subgroup of the inducing group whose action at (g) is
identified with right translation by a member of (K). -/
def inductionEvaluationSubgroup (K : Subgroup G) (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp f)

abbrev smoothInductionFixed (K : Subgroup G) : Submodule ℂ ↥((coind f ρ).smoothVectors) :=
  restrictedInvariants (V := ↥((coind f ρ).smoothVectors)) (smoothInduction f ρ) K

private theorem smoothInduction_fixed_apply
    (K : Subgroup G) (u : ↥(smoothInductionFixed f ρ K))
    (k : K) (g : G) : u.val.val.val (g * k.val) = u.val.val.val g := by
  exact congrArg (fun a : (coind f ρ).smoothVectors => a.val.val g) (u.2 k)

private def inductionEvaluation (K : Subgroup G) (g : G) :
    ↥(smoothInductionFixed f ρ K) →ₗ[ℂ]
      (invariants (ρ.comp (inductionEvaluationSubgroup f K g).subtype)) where
  toFun u := ⟨u.val.val.val g, fun h => by
    have hk : (g⁻¹ * f h.val * g) ∈ K := by
      have hm : (MulAut.conj g⁻¹) (f h.val) ∈ K := h.2
      simpa only [MulAut.conj_apply, inv_inv] using hm
    let k : K := ⟨g⁻¹ * f h.val * g, hk⟩
    change ρ h.val (u.val.val.val g) = _
    rw [← smoothInduction_equivariance f ρ u.val h.val g]
    have he : f h.val * g = g * k.val := by simp [k, mul_assoc]
    rw [he]
    exact smoothInduction_fixed_apply f ρ K u k g⟩
  map_add' u v := Subtype.ext rfl
  map_smul' c u := Subtype.ext rfl

theorem exists_finite_induction_representatives (C K : Subgroup G)
    (hC : IsCompact (C : Set G)) (hK : IsOpen (K : Set G))
    (hdecomp : ∀ g : G, ∃ h : H, ∃ c : C, g = f h * c.val) :
    ∃ (I : Type u) (_ : Finite I) (g : I → G),
      ∀ x : G, ∃ (j : I) (h : H) (k : K), x = f h * g j * k.val := by
  let U := K.comap C.subtype
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hU : IsOpen (U : Set C) := hK.preimage continuous_subtype_val
  letI : Finite (C ⧸ U) := U.quotient_finite_of_isOpen hU
  refine ⟨C ⧸ U, inferInstance, fun q => q.out.val, fun x => ?_⟩
  obtain ⟨h, c, rfl⟩ := hdecomp x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U c
  let k : K := ⟨(u.val : C).val⁻¹, K.inv_mem u.2⟩
  refine ⟨(c : C ⧸ U), h, k, ?_⟩
  change f h * c.val = f h * (c : C ⧸ U).out.val * k.val
  rw [hu]
  simp [k, mul_assoc]

theorem finiteDimensional_smoothInduction_fixed (C K : Subgroup G)
    (hC : IsCompact (C : Set G)) (hK : IsOpen (K : Set G))
    (hdecomp : ∀ g : G, ∃ h : H, ∃ c : C, g = f h * c.val)
    (hf : ∀ g : G, FiniteDimensional ℂ (invariants (ρ.comp (inductionEvaluationSubgroup f K g).subtype))) :
    Module.Finite ℂ ↥(smoothInductionFixed f ρ K) := by
  obtain ⟨I, hI, g, hg⟩ := exists_finite_induction_representatives f C K hC hK hdecomp
  letI : Fintype I := Fintype.ofFinite I
  let e : ↥(smoothInductionFixed f ρ K) →ₗ[ℂ]
      (∀ j : I, ↥(invariants (ρ.comp (inductionEvaluationSubgroup f K (g j)).subtype))) :=
    LinearMap.pi (fun j => inductionEvaluation f ρ K (g j))
  have hinj : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change u.val.val.val x = v.val.val.val x
    obtain ⟨j, h, k, rfl⟩ := hg x
    rw [smoothInduction_fixed_apply f ρ K u k, smoothInduction_fixed_apply f ρ K v k,
      smoothInduction_equivariance f ρ u.val, smoothInduction_equivariance f ρ v.val]
    exact congrArg (ρ h) (congrArg (fun w => (w j).val) huv)
  letI (j : I) : FiniteDimensional ℂ
      ↥(invariants (ρ.comp (inductionEvaluationSubgroup f K (g j)).subtype)) := hf (g j)
  exact Module.Finite.of_injective e hinj

end Representation

#print axioms Representation.finiteDimensional_smoothInduction_fixed
