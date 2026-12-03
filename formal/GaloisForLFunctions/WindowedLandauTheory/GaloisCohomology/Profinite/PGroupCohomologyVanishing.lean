import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.PGroupFixedVector
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyExactSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientCardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Fixed lines of successive quotients propagate finiteness and vanishing
from constant coefficients to representations of finite p-groups. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Limits Representation

variable {p : ℕ} [Fact p.Prime] {G P : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group P] [TopologicalSpace P] [DiscreteTopology P]
  (φ : G →* P) (hφ : Continuous φ)

local notation "k" => ZMod p

include hφ in
omit [IsTopologicalGroup G] in
private theorem isDiscreteRep_res_discrete (A : Rep.{0} k P) : IsDiscreteRep (Rep.res φ A) := by
  letI : IsDiscreteRep A := ⟨fun _ => isOpen_discrete _⟩
  exact IsDiscreteRep.res hφ A

local instance : IsDiscreteRep (Rep.trivial k G k) := by
  refine ⟨fun a => ?_⟩
  have h : (stabilizer (Rep.trivial k G k).ρ a : Set G) = Set.univ := by
    ext g
    simp [mem_stabilizer]
  rw [h]
  exact isOpen_univ

theorem finite_and_isZero_cohomology_res_of_isPGroup
    (hP : IsPGroup p P) (n : ℕ) (hfin : Finite (cohomology (Rep.trivial k G k) n))
    (A : Rep.{0} k P) [Finite A] :
    letI := isDiscreteRep_res_discrete φ hφ A
    Finite (cohomology (Rep.res φ A) n) ∧
      (IsZero (cohomology (Rep.trivial k G k) n) → IsZero (cohomology (Rep.res φ A) n)) := by
  have main (r : ℕ) : ∀ (B : Rep.{0} k P) [Finite B], Module.finrank k B = r →
      letI := isDiscreteRep_res_discrete φ hφ B
      Finite (cohomology (Rep.res φ B) n) ∧
        (IsZero (cohomology (Rep.trivial k G k) n) → IsZero (cohomology (Rep.res φ B) n)) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro B hfinite hr
      let T := Rep.res φ B
      letI : IsDiscreteRep T := isDiscreteRep_res_discrete φ hφ B
      by_cases hs : Subsingleton B
      · letI : Subsingleton T := hs
        have hid : (𝟙 T : T ⟶ T) = 0 := by
          ext x
          exact Subsingleton.elim _ _
        have hzero := congrArg (fun f : T ⟶ T => cohomologyMap f n) hid
        rw [cohomologyMap_id, cohomologyMap_zero] at hzero
        have hT := (IsZero.iff_id_eq_zero _).2 hzero
        letI := ModuleCat.isZero_iff_subsingleton.1 hT
        exact ⟨inferInstance, fun _ => hT⟩
      · letI : Nontrivial B := not_subsingleton_iff_nontrivial.mp hs
        obtain ⟨x, hx, hfix⟩ := B.ρ.exists_ne_zero_mem_invariants_of_isPGroup hP
        let e := LinearMap.toSpanSingleton k B x
        have he : Function.Injective e := smul_left_injective k hx
        have hefix (g : P) (a : k) : B.ρ g (e a) = e a := by
          change B.ρ g (a • x) = a • x
          rw [map_smul, (mem_invariants B.ρ x).1 hfix g]
        let U := LinearMap.range e
        have hU (g : P) : U ≤ U.comap (B.ρ g) := by
          rintro _ ⟨a, rfl⟩
          exact ⟨a, (hefix g a).symm⟩
        let C := Rep.of (B.ρ.quotient U hU)
        let R := Rep.res φ C
        letI : IsDiscreteRep R := isDiscreteRep_res_discrete φ hφ C
        letI : Finite C := Finite.of_surjective U.mkQ U.mkQ_surjective
        letI : Nontrivial U :=
          ⟨⟨⟨e 1, ⟨1, rfl⟩⟩, 0, fun h =>
            one_ne_zero (he ((congrArg Subtype.val h).trans (map_zero e).symm))⟩⟩
        have hdim : Module.finrank k C < r := by
          have hadd := U.finrank_quotient_add_finrank
          have hpos : 0 < Module.finrank k U := Module.finrank_pos
          change Module.finrank k C + Module.finrank k U = Module.finrank k B at hadd
          omega
        have hR := ih (Module.finrank k C) hdim C rfl
        let f : Rep.trivial k G k ⟶ T := Rep.ofHom ⟨e, fun g => LinearMap.ext fun a =>
          (hefix (φ g) a).symm⟩
        let q : T ⟶ R := Rep.ofHom ⟨U.mkQ, fun _ => LinearMap.ext fun _ => rfl⟩
        let X := ShortComplex.mk f q (by
          apply Rep.hom_ext
          apply IntertwiningMap.ext
          apply LinearMap.ext
          intro a
          change U.mkQ (e a) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨a, rfl⟩)
        have hX : X.ShortExact := shortExact_of_injective_of_surjective X he
          (fun b hb => by
            change U.mkQ b = 0 at hb
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
            exact hb) U.mkQ_surjective
        letI := hfin
        letI := hR.1
        have hker : ((cohomologyMap q n).hom.toAddMonoidHom).ker =
            ((cohomologyMap f n).hom.toAddMonoidHom).range :=
          congrArg Submodule.toAddSubgroup (cohomology_exact₂ hX n).moduleCat_range_eq_ker.symm
        refine ⟨GroundTheory.GroupCoh.finite_of_exact _ _ hker, fun htriv => ?_⟩
        have h₁ := ModuleCat.isZero_iff_subsingleton.1 htriv
        have h₃ := ModuleCat.isZero_iff_subsingleton.1 (hR.2 htriv)
        apply ModuleCat.isZero_iff_subsingleton.2
        have hz (z : cohomology T n) : z = 0 := by
          obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1
            (cohomology_exact₂ hX n) z (h₃.elim _ _)
          rw [h₁.elim a 0, map_zero] at ha
          exact ha.symm
        exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact main (Module.finrank k A) A rfl

theorem isZero_cohomology_res_of_isPGroup
    (hP : IsPGroup p P) (n : ℕ) (htriv : IsZero (cohomology (Rep.trivial k G k) n))
    (A : Rep.{0} k P) [Finite A] :
    letI := isDiscreteRep_res_discrete φ hφ A
    IsZero (cohomology (Rep.res φ A) n) := by
  letI := ModuleCat.isZero_iff_subsingleton.1 htriv
  exact (finite_and_isZero_cohomology_res_of_isPGroup φ hφ hP n
    (inferInstance : Finite (cohomology (Rep.trivial k G k) n)) A).2 htriv

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_cohomology_res_of_isPGroup

#print axioms GroundTheory.ProfCoh.finite_and_isZero_cohomology_res_of_isPGroup
