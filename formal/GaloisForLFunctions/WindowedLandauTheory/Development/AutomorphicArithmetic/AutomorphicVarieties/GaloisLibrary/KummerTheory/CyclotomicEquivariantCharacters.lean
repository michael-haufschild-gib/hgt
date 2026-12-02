import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.InertiaAtDivisorsCompact
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CovariantCharacterExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicQuotientDivisibility

/-! Equivariant unramified characters with values in the p-adic torsion module descend
to finite levels of the cyclotomic tower. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.LDataCardLeFinrank Multiplicative Topology

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
  (l : ℕ) [Fact l.Prime] (E : ℕ)

def cyclotomicTwistOnCharacterValues (g : G F Ω) (d : Multiplicative (QZ l)) :
    Multiplicative (QZ l) :=
  ofAdd (absoluteQzTwist F Ω l (E : ℤ) g (toAdd d))

private theorem continuous_cyclotomicTwistOnCharacterValues :
    Continuous (Function.uncurry (cyclotomicTwistOnCharacterValues (F := F) (Ω := Ω) l E)) :=
  contAction_absoluteQzTwist F Ω l (E : ℤ)

private def inertiaUnion : Set (G F Ω) :=
  {σ | ∃ A : ValuationSubring Ω, σ ∈ Ine (F := F) A}

abbrev IsCyclotomicEquivariantCharacter (H : Subgroup (G F Ω)) (hH : H.Normal)
    (χ : H →* Multiplicative (QZ l)) : Prop :=
  IsCovariantCharacter inertiaUnion (cyclotomicTwistOnCharacterValues l E) H hH χ

theorem IsCyclotomicEquivariantCharacter.unramified {H : Subgroup (G F Ω)} {hH : H.Normal}
    {χ : H →* Multiplicative (QZ l)} (hχ : IsCyclotomicEquivariantCharacter l E H hH χ)
    (A : ValuationSubring Ω) (x : H) (hx : x.val ∈ Ine (F := F) A) : χ x = 1 :=
  hχ.kills x ⟨A, hx⟩

variable [IsAlgClosure F Ω]

local notation "K" => cyclotomicFixingSubgroup F Ω l
local notation "H" => MonoidHom.ker (cycZ F Ω l)
local notation "D" => Multiplicative (QZ l)

theorem cyclotomicFixingSubgroup_normal (n : ℕ) : (K n).Normal := by
  rw [cyclotomicFixingSubgroup_eq_ker_cycMod]
  infer_instance

theorem cyclotomicKernel_le_fixingSubgroup (n : ℕ) : H ≤ K n := by
  rw [← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ]
  exact iInf_le K n

theorem restrict_cyclotomicEquivariantCharacter
    {U V : Subgroup (G F Ω)} {hU : U.Normal} {hV : V.Normal}
    (h : U ≤ V) {χ : V →* D} (hχ : IsCyclotomicEquivariantCharacter l E V hV χ) :
    IsCyclotomicEquivariantCharacter l E U hU (χ.comp (Subgroup.inclusion h)) :=
  IsCovariantCharacter.restrict h hχ

private theorem exists_equivariant_character_extension
    (χ : H →* D) (hχ : IsCyclotomicEquivariantCharacter l E H inferInstance χ) :
    ∃ n, ∃ θ : K n →* D,
      IsCyclotomicEquivariantCharacter l E (K n) (cyclotomicFixingSubgroup_normal l n) θ ∧
      ∀ (x : H) (hx : x.val ∈ K n), θ ⟨x.val, hx⟩ = χ x := by
  have hH : (H : Set (G F Ω)) = ⋂ n, (K n : Set (G F Ω)) := by
    rw [← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ F Ω l]
    exact Subgroup.coe_iInf
  let C : Set (G F Ω) :=
    {σ | ∃ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 ∧ σ ∈ Ine (F := F) A}
  have hC : IsClosed C :=
    (isCompact_inertia_at_divisors (F := F) (Ω := Ω) (Fact.out : l.Prime).ne_zero).isClosed
  have hCT : C ⊆ inertiaUnion := fun _ ⟨A, _, hx⟩ => ⟨A, hx⟩
  have hTH : inertiaUnion \ C ⊆ (H : Set (G F Ω)) := by
    rintro σ ⟨⟨A, hx⟩, hn⟩
    have hA : ¬ A.valuation (l : Ω) < 1 := fun ht => hn ⟨A, ht, hx⟩
    rw [← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ F Ω l]
    exact inertia_le_infiniteCyclotomicFixingSubgroup F Ω l A hA hx
  exact exists_covariant_character_extension hC hCT (continuous_cyclotomicTwistOnCharacterValues l E)
    H K (cyclotomicFixingSubgroup_antitone F Ω l) (cyclotomicFixingSubgroup_normal l)
    (isClosed_cyclotomicFixingSubgroup F Ω l) hH hTH χ hχ

private theorem exists_character_power_smul_eq_zero {T : Type*} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T] (θ : T →* D) (hθ : IsOpen (θ.ker : Set T)) :
    ∃ r : ℕ, ∀ x, (l : ℤ_[l]) ^ r • toAdd (θ x) = 0 := by
  classical
  have hfinite : (Set.range θ).Finite := (isCompact_range (continuous_character_of_open_ker θ hθ)).finite
    (isDiscrete_iff_discreteTopology.mpr inferInstance)
  have hex (d : Set.range θ) : ∃ r : ℕ, (l : ℤ_[l]) ^ r • toAdd d.val = 0 := by
    obtain ⟨r, hr⟩ := (qzBasic l).2.1 (toAdd d.val)
    exact ⟨r, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hr]⟩
  choose r hr using hex
  letI := hfinite.fintype
  refine ⟨Finset.univ.sup r, fun x => ?_⟩
  let d : Set.range θ := ⟨θ x, ⟨x, rfl⟩⟩
  have hd : r d ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ d)
  change (l : ℤ_[l]) ^ Finset.univ.sup r • toAdd d.val = 0
  rw [← Nat.sub_add_cancel hd, pow_add, mul_smul, hr d, smul_zero]

theorem exists_cyclotomicEquivariantCharacter_extension (b : ℕ)
    (χ : H →* D) (hχ : IsCyclotomicEquivariantCharacter l E H inferInstance χ) :
    ∃ n, b ≤ n ∧ ∃ ψ : K n →* D,
      IsCyclotomicEquivariantCharacter l E (K n) (cyclotomicFixingSubgroup_normal l n) ψ ∧
      (∀ x, (l : ℤ_[l]) ^ n • toAdd (ψ x) = 0) ∧
      ψ.comp (Subgroup.inclusion (cyclotomicKernel_le_fixingSubgroup l n)) = χ := by
  obtain ⟨n, θ, hθ, he⟩ := exists_equivariant_character_extension l E χ hχ
  letI : CompactSpace (K n) := isCompact_iff_compactSpace.mp
    (isClosed_cyclotomicFixingSubgroup F Ω l n).isCompact
  obtain ⟨r, hr⟩ := exists_character_power_smul_eq_zero l θ hθ.open_ker
  let s := max (max b n) r
  have hn : n ≤ s := (le_max_right b n).trans (le_max_left _ _)
  have hle : K s ≤ K n := cyclotomicFixingSubgroup_antitone F Ω l hn
  let sub := Subgroup.inclusion hle
  refine ⟨s, (le_max_left b n).trans (le_max_left _ _), θ.comp sub,
    restrict_cyclotomicEquivariantCharacter l E hle hθ, ?_, ?_⟩
  · intro x
    have hd : r ≤ s := le_max_right _ _
    change (l : ℤ_[l]) ^ s • toAdd (θ (sub x)) = 0
    calc
      _ = (l : ℤ_[l]) ^ (s - r + r) • toAdd (θ (sub x)) :=
        congrArg (fun m : ℕ => (l : ℤ_[l]) ^ m • toAdd (θ (sub x))) (Nat.sub_add_cancel hd).symm
      _ = 0 := by rw [pow_add, mul_smul, hr (sub x), smul_zero]
  · exact MonoidHom.ext fun x => he x (hle (cyclotomicKernel_le_fixingSubgroup l s x.2))

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_cyclotomicEquivariantCharacter_extension
