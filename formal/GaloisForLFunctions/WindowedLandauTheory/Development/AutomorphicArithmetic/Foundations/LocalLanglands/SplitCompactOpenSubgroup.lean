import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveraging
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactOpenInvariantUnderCompactAction
import Mathlib.Tactic.Group

/-! A compact open subgroup of the quotient and an invariant compact open
subgroup of the kernel define a compact open subgroup of the split group. -/

noncomputable section

namespace Representation

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)

private def kernelPart (g : G) : f.ker :=
  ⟨g * (s (f g))⁻¹, by
    change f (g * (s (f g))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel]⟩

private theorem kernelPart_mul_section (n : f.ker) (m : M) :
    kernelPart f s hs (n.val * s m) = n := by
  apply Subtype.ext
  change n.val * s m * (s (f (n.val * s m)))⁻¹ = n.val
  rw [map_mul, n.2, hs, one_mul, mul_inv_cancel_right]

private theorem kernelPart_section (g : G) : (kernelPart f s hs g).val * s (f g) = g :=
  inv_mul_cancel_right g (s (f g))

variable (J : CompactOpenSubgroup M) (K : CompactOpenSubgroup f.ker)
    (hK : ∀ (j : J.val.toSubgroup) (n : f.ker), n ∈ K.val →
      kernelConjugation f (s j.val) n ∈ K.val)

private def splitSubgroup : Subgroup G where
  carrier := {g | ∃ n : f.ker, n ∈ K.val ∧ ∃ j : M, j ∈ J.val ∧ g = n.val * s j}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, by rw [map_one]; exact (mul_one (1 : G)).symm⟩
  mul_mem' := by
    rintro _ _ ⟨n, hn, j, hj, rfl⟩ ⟨n', hn', j', hj', rfl⟩
    refine ⟨n * kernelConjugation f (s j) n', mul_mem hn (hK ⟨j, hj⟩ n' hn'),
      j * j', mul_mem hj hj', ?_⟩
    change (n.val * s j) * (n'.val * s j') =
      (n.val * (s j * n'.val * (s j)⁻¹)) * s (j * j')
    rw [map_mul]
    group
  inv_mem' := by
    rintro _ ⟨n, hn, j, hj, rfl⟩
    refine ⟨kernelConjugation f (s j⁻¹) n⁻¹, hK ⟨j⁻¹, inv_mem hj⟩ n⁻¹ (inv_mem hn),
      j⁻¹, inv_mem hj, ?_⟩
    change (n.val * s j)⁻¹ = (s j⁻¹ * n.val⁻¹ * (s j⁻¹)⁻¹) * s j⁻¹
    rw [map_inv]
    group

private theorem splitSubgroup_mem_iff (g : G) :
    g ∈ splitSubgroup f s J K hK ↔ kernelPart f s hs g ∈ K.val ∧ f g ∈ J.val := by
  constructor
  · rintro ⟨n, hn, j, hj, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [kernelPart_mul_section]
    · change f (n.val * s j) ∈ J.val
      rwa [map_mul, n.2, hs, one_mul]
  · intro hg
    exact ⟨kernelPart f s hs g, hg.1, f g, hg.2, (kernelPart_section f s hs g).symm⟩

def splitCompactOpenSubgroup (hf : Continuous f) (hsec : Continuous s) : CompactOpenSubgroup G where
  val := ⟨splitSubgroup f s J K hK, by
    have hpart : Continuous (kernelPart f s hs) :=
      (continuous_id.mul (hsec.comp hf).inv).subtype_mk _
    have he : (splitSubgroup f s J K hK : Set G) =
        (kernelPart f s hs ⁻¹' (K.val : Set f.ker)) ∩ f ⁻¹' (J.val : Set M) :=
      Set.ext (splitSubgroup_mem_iff f s hs J K hK)
    change IsOpen (splitSubgroup f s J K hK : Set G)
    rw [he]
    exact (K.val.isOpen'.preimage hpart).inter (J.val.isOpen'.preimage hf)⟩
  property := by
    let e : f.ker × M → G := fun x => x.1.val * s x.2
    have he : Continuous e := (continuous_subtype_val.comp continuous_fst).mul (hsec.comp continuous_snd)
    convert (K.2.prod J.2).image he using 1
    ext g
    constructor
    · rintro ⟨n, hn, j, hj, rfl⟩
      exact ⟨(n, j), ⟨hn, hj⟩, rfl⟩
    · rintro ⟨⟨n, j⟩, ⟨hn, hj⟩, rfl⟩
      exact ⟨n, hn, j, hj, rfl⟩

variable (hf : Continuous f) (hsec : Continuous s)

theorem mem_splitCompactOpenSubgroup (g : G) :
    g ∈ (splitCompactOpenSubgroup f s hs J K hK hf hsec).val ↔
      ∃ n : f.ker, n ∈ K.val ∧ ∃ j : M, j ∈ J.val ∧ g = n.val * s j :=
  Iff.rfl

theorem kernel_mem_splitCompactOpenSubgroup_iff (n : f.ker) :
    n.val ∈ (splitCompactOpenSubgroup f s hs J K hK hf hsec).val ↔ n ∈ K.val := by
  change n.val ∈ splitSubgroup f s J K hK ↔ _
  rw [splitSubgroup_mem_iff f s hs J K hK]
  have hn : kernelPart f s hs n.val = n := by
    apply Subtype.ext
    change n.val * (s (f n.val))⁻¹ = n.val
    rw [n.2, map_one, inv_one, mul_one]
  rw [hn, n.2]
  exact and_iff_left J.val.toSubgroup.one_mem

include hsec K in
theorem exists_kernelCompactOpen_normalized_section
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ L : CompactOpenSubgroup f.ker, C ⊆ L.val) :
    ∃ L : CompactOpenSubgroup f.ker, ∀ (j : J.val.toSubgroup) (n : f.ker), n ∈ L.val →
      kernelConjugation f (s j.val) n ∈ L.val := by
  let a := (kernelConjugationHom f).comp (s.comp J.val.toSubgroup.subtype)
  letI : CompactSpace J.val.toSubgroup := isCompact_iff_compactSpace.mp J.2
  have ha : Continuous (fun x : J.val.toSubgroup × f.ker => a x.1 x.2) := by
    have h := hsec.comp (continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst : J.val.toSubgroup × f.ker → J.val.toSubgroup)))
    exact ((h.mul (continuous_subtype_val.comp continuous_snd)).mul h.inv).subtype_mk _
  obtain ⟨L, _, hL⟩ := exists_invariant_compactOpen_enlargement a ha cofinal K
  refine ⟨L, fun j n hn => ?_⟩
  change a j n ∈ L.val.toSubgroup
  rw [← hL j]
  exact ⟨n, hn, rfl⟩

end Representation

#print axioms Representation.splitCompactOpenSubgroup
