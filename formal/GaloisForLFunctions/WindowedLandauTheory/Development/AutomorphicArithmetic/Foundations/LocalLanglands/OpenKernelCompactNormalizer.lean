import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Group
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveraging

/-! A compact open subgroup of the kernel has an open normalizer
in the ambient group. Compactness makes the conjugation neighborhood
uniform over the whole subgroup. -/

noncomputable section

open Set

namespace Representation

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : G →* M) (K : CompactOpenSubgroup f.ker)

theorem isOpen_normalizer_kernelCompactOpen :
    IsOpen ((Subgroup.normalizer (K.val.toSubgroup.map f.ker.subtype : Set G)) : Set G) := by
  let C : G × f.ker → f.ker := fun x => kernelConjugation f x.1 x.2
  have hC : Continuous C := by
    change Continuous fun x : G × f.ker =>
      (⟨x.1 * x.2.val * x.1⁻¹, _⟩ : f.ker)
    exact ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv).subtype_mk _
  have hbase : ({1} : Set G) ×ˢ (K.val : Set f.ker) ⊆ C ⁻¹' (K.val : Set f.ker) := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩
    have hg' : g = 1 := hg
    subst g
    have hx' : kernelConjugation f (1 : G) x = x := Subtype.ext (by simp only [kernelConjugation_apply_val, one_mul, inv_one, mul_one])
    change kernelConjugation f 1 x ∈ K.val
    rwa [hx']
  obtain ⟨U, V, hU, _, hU1, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton K.2
    (K.val.isOpen'.preimage hC) hbase
  have hom (g : G) (hg : g ∈ U) {z : G} (hz : z ∈ K.val.toSubgroup.map f.ker.subtype) :
      g * z * g⁻¹ ∈ K.val.toSubgroup.map f.ker.subtype := by
    obtain ⟨x, hx, rfl⟩ := hz
    have ht : (g, x) ∈ C ⁻¹' (K.val : Set f.ker) :=
      hUV (show (g, x) ∈ U ×ˢ V from ⟨hg, hKV hx⟩)
    exact ⟨kernelConjugation f g x, ht, rfl⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((hU.inter (hU.preimage continuous_inv)).mem_nhds
    ⟨hU1 (by simp), by simpa only [Set.mem_preimage, inv_one] using hU1 (by simp)⟩) ?_
  rintro g ⟨hg, hgi⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨hom g hg, fun hx => ?_⟩
  have he := hom g⁻¹ hgi hx
  convert he using 1
  group

theorem conjugateKernelCompactOpen_eq_of_mem_normalizer
    {g : G} (hg : g ∈ (Subgroup.normalizer (K.val.toSubgroup.map f.ker.subtype : Set G))) :
    conjugateKernelCompactOpen f g K = K := by
  apply Subtype.ext
  apply OpenSubgroup.ext
  intro x
  change x ∈ K.val.toSubgroup.map (kernelConjugation f g).toMonoidHom ↔ x ∈ K.val
  have hx (y : f.ker) : y.val ∈ K.val.toSubgroup.map f.ker.subtype ↔ y ∈ K.val := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact (Subtype.ext he : z = y) ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hx _).mp ((Subgroup.mem_normalizer_iff.mp hg y.val).mp ((hx y).mpr hy))
  · intro hx'
    refine ⟨(kernelConjugation f g).symm x, (hx _).mp ?_, (kernelConjugation f g).apply_symm_apply x⟩
    exact ((Subgroup.mem_normalizer_iff'').mp hg x.val).mp ((hx x).mpr hx')

end Representation

#print axioms Representation.isOpen_normalizer_kernelCompactOpen
