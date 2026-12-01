import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.DescendingSubgroupCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global
import Mathlib.FieldTheory.Galois.Infinite

/-! The Krull topology supplies the open normal subgroup needed to
extend characters of descending closed absolute Galois subgroups. -/

noncomputable section

open NumberField IntermediateField WindowedLandauTheory.ConjugateSelfDual
open scoped Topology

namespace UpperTheory.V.Kum

variable {F Ω D : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    [Group D] (H : Subgroup (G F Ω)) (L : ℕ → Subgroup (G F Ω))

theorem extend_absolute_character
    (hL : Antitone L) (hc : ∀ n, IsClosed (L n : Set (G F Ω)))
    (hH : (H : Set (G F Ω)) = ⋂ n, (L n : Set (G F Ω)))
    (χ : H →* D) (hχ : IsOpen (χ.ker : Set H))
    (C : Set (G F Ω)) (hC : IsClosed C) (hvanish : ∀ x : H, x.val ∈ C → χ x = 1) :
    ∃ n, ∃ ψ : L n →* D, IsOpen (ψ.ker : Set (L n)) ∧
      (∀ x : L n, x.val ∈ C → ψ x = 1) ∧
      ∀ x : H, ∀ hx : x.val ∈ L n, ψ ⟨x.val, hx⟩ = χ x := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp hχ
  have h1 : (1 : G F Ω) ∈ O := by
    change (1 : H) ∈ Subtype.val ⁻¹' O
    rw [he]
    exact χ.ker.one_mem
  obtain ⟨E, hfin, hnormal, hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω O).mp (hO.mem_nhds h1)
  letI := hfin
  letI := hnormal
  letI : E.fixingSubgroup.Normal := by rw [← IntermediateField.restrictNormalHom_ker]; infer_instance
  apply extend_character_on_descending_subgroups H L hL hc hH E.fixingSubgroup E.fixingSubgroup_isOpen
    χ _ C hC hvanish
  intro x hx
  change x ∈ (χ.ker : Set H)
  rw [← he]
  exact hsub hx

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.extend_absolute_character
