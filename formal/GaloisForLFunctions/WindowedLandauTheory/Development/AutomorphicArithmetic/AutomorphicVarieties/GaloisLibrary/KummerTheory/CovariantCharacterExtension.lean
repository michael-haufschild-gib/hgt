import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenNormal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.DescendingSubgroupCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.EquivariantCharacterRefinement

/-! Extension of covariant characters along nested closed normal subgroups.
A closed part of the prescribed vanishing set suffices when the rest
already lies in the intersection. -/

namespace UpperTheory.V.Kum

open Topology

variable {Γ D : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group D] [TopologicalSpace D] [DiscreteTopology D]

structure IsCovariantCharacter (T : Set Γ) (ρ : Γ → D → D)
    (H : Subgroup Γ) (hH : H.Normal) (χ : H →* D) : Prop where
  open_ker : IsOpen (χ.ker : Set H)
  kills (x : H) : x.val ∈ T → χ x = 1
  equivariant (g : Γ) (x : H) : χ ⟨g * x.val * g⁻¹, hH.conj_mem x.val x.2 g⟩ = ρ g (χ x)

omit [IsTopologicalGroup Γ] [TopologicalSpace D] [DiscreteTopology D] in
theorem IsCovariantCharacter.restrict {T : Set Γ} {ρ : Γ → D → D}
    {U V : Subgroup Γ} {hU : U.Normal} {hV : V.Normal}
    (h : U ≤ V) {χ : V →* D} (hχ : IsCovariantCharacter T ρ V hV χ) :
    IsCovariantCharacter T ρ U hU (χ.comp (Subgroup.inclusion h)) :=
  ⟨hχ.open_ker.preimage (continuous_subtype_val.subtype_mk _),
    fun x hx => hχ.kills (Subgroup.inclusion h x) hx,
    fun g x => hχ.equivariant g (Subgroup.inclusion h x)⟩

theorem exists_covariant_character_extension [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    {T C : Set Γ} (hC : IsClosed C) (hCT : C ⊆ T)
    {ρ : Γ → D → D} (hρ : Continuous (Function.uncurry ρ))
    (H : Subgroup Γ) [H.Normal] (K : ℕ → Subgroup Γ) (hK : Antitone K)
    (hnorm : ∀ n, (K n).Normal) (hclosed : ∀ n, IsClosed (K n : Set Γ))
    (hH : (H : Set Γ) = ⋂ n, (K n : Set Γ)) (hTH : T \ C ⊆ (H : Set Γ))
    (χ : H →* D) (hχ : IsCovariantCharacter T ρ H inferInstance χ) :
    ∃ n, ∃ ψ : K n →* D, IsCovariantCharacter T ρ (K n) (hnorm n) ψ ∧
      ∀ (x : H) (hx : x.val ∈ K n), ψ ⟨x.val, hx⟩ = χ x := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp hχ.open_ker
  have h1 : (1 : Γ) ∈ O := by
    change (1 : H) ∈ Subtype.val ⁻¹' O
    rw [he]
    exact χ.ker.one_mem
  obtain ⟨N, -, hN⟩ :=
    (GroundTheory.ProfCoh.OpenNormalSubgroup.hasBasis_nhds_one (G := Γ)).mem_iff.mp (hO.mem_nhds h1)
  have hker : (N : Subgroup Γ).comap H.subtype ≤ χ.ker := by
    intro x hx
    change x ∈ (χ.ker : Set H)
    rw [← he]
    exact hN hx
  obtain ⟨n, ψ, hψ, hψC, hψH⟩ := extend_character_on_descending_subgroups H K hK hclosed hH
    (N : Subgroup Γ) N.toOpenSubgroup.isOpen χ hker C hC (fun x hx => hχ.kills x (hCT hx))
  obtain ⟨m, hm⟩ := exists_equivariant_character_refinement H K hK hnorm hclosed hH n χ ψ hψ hψH
    ρ hρ hχ.equivariant
  have hle : K (n + m) ≤ K n := hK (Nat.le_add_right n m)
  let i := Subgroup.inclusion hle
  refine ⟨n + m, ψ.comp i, ⟨hψ.preimage (continuous_subtype_val.subtype_mk _), ?_, hm⟩, ?_⟩
  · intro x hx
    by_cases h : x.val ∈ C
    · exact hψC (i x) h
    · let y : H := ⟨x.val, hTH ⟨hx, h⟩⟩
      exact (hψH y (hle x.2)).trans (hχ.kills y hx)
  · exact fun x hx => hψH x (hle hx)

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_covariant_character_extension
