import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.PGroupCohomologyVanishing
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyPrimeToIndex
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyRepresentatives
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyCocycleRepresentatives
import Mathlib.GroupTheory.Sylow

/-! For finite characteristic-p coefficients, vanishing on
constant coefficients over all open subgroups implies vanishing for
every discrete action. Restriction to a Sylow preimage reduces the
action to that of a finite p-group. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Limits MonoidalCategory Representation

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

local notation "k" => ZMod p

private theorem finite_and_vanishing_cohomology_of_finite_coefficients (n : ℕ)
    (hconstant : ∀ U : OpenSubgroup G, Finite (cohomology (𝟙_ (Rep.{0} k (U : Subgroup G))) n))
    (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A] :
    Finite (cohomology A n) ∧ ((∀ U : OpenSubgroup G,
      IsZero (cohomology (𝟙_ (Rep.{0} k (U : Subgroup G))) n)) → IsZero (cohomology A n)) := by
  classical
  have hfix (a : A) : ∃ N : OpenNormalSubgroup G,
      ∀ g : (N : Subgroup G), A.ρ g.val a = a := by
    obtain ⟨N, _, hN⟩ := OpenNormalSubgroup.hasBasis_nhds_one.mem_iff.mp
      ((isOpen_stabilizer A a).mem_nhds (one_mem (stabilizer A.ρ a)))
    exact ⟨N, fun g => hN g.prop⟩
  choose Ns hNs using hfix
  obtain ⟨N, hN⟩ := OpenNormalSubgroup.exists_le_of_finite Ns
  let N₀ : Subgroup G := N
  letI : Representation.IsTrivial (A.ρ.comp N₀.subtype) :=
    ⟨fun g => LinearMap.ext fun a => hNs a ⟨g.val, hN a g.prop⟩⟩
  let P := G ⧸ N₀
  let φ : G →* P := QuotientGroup.mk' N₀
  letI : Finite P := inferInstanceAs (Finite (G ⧸ (N : Subgroup G)))
  letI : DiscreteTopology P := inferInstanceAs (DiscreteTopology (G ⧸ (N : Subgroup G)))
  let B := Rep.of (A.ρ.ofQuotient N₀)
  let S : Sylow p P := Classical.choice inferInstance
  let S₀ : Subgroup P := S
  have hφ : Continuous φ := continuous_quotientGroup_mk' N₀
  let U : OpenSubgroup G :=
    ⟨S₀.comap φ, (isOpen_discrete (S₀ : Set P)).preimage hφ⟩
  let ψ : (U : Subgroup G) →* S₀ := (φ.comp (U : Subgroup G).subtype).codRestrict S₀ fun g => g.prop
  have hψ : Continuous ψ := (hφ.comp continuous_subtype_val).subtype_mk _
  have hindex : ¬ p ∣ (U : Subgroup G).index := by
    change ¬ p ∣ (S₀.comap φ).index
    rw [S₀.index_comap_of_surjective (QuotientGroup.mk'_surjective N₀)]
    exact S.not_dvd_index
  let C := Rep.res S₀.subtype B
  letI : Finite C := inferInstanceAs (Finite A)
  have hC := finite_and_isZero_cohomology_res_of_isPGroup ψ hψ S.isPGroup' n (hconstant U) C
  letI : Finite (cohomology (Rep.res (U : Subgroup G).subtype A) n) := hC.1
  have hinj := cohomologyRes_injective_of_prime_not_dvd_index U hindex A n
  refine ⟨Finite.of_injective _ hinj, fun hz => ?_⟩
  have hU : IsZero (cohomology (Rep.res (U : Subgroup G).subtype A) n) := hC.2 (hz U)
  have hzero := ModuleCat.isZero_iff_subsingleton.1 hU
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => hinj (hzero.elim _ _)⟩

theorem finite_cohomology_of_finite_coefficients (n : ℕ)
    (hconstant : ∀ U : OpenSubgroup G, Finite (cohomology (𝟙_ (Rep.{0} k (U : Subgroup G))) n))
    (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A] : Finite (cohomology A n) :=
  (finite_and_vanishing_cohomology_of_finite_coefficients n hconstant A).1

theorem isZero_cohomology_of_finite_coefficients (n : ℕ)
    (hconstant : ∀ U : OpenSubgroup G, IsZero (cohomology (𝟙_ (Rep.{0} k (U : Subgroup G))) n))
    (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A] : IsZero (cohomology A n) :=
  (finite_and_vanishing_cohomology_of_finite_coefficients n (fun U => by
    letI := ModuleCat.isZero_iff_subsingleton.1 (hconstant U)
    infer_instance) A).2 hconstant

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_cohomology_of_finite_coefficients

#print axioms GroundTheory.ProfCoh.finite_cohomology_of_finite_coefficients
