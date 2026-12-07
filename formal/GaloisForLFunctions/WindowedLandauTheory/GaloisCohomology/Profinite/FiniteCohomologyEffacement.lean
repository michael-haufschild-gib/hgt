import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCorestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousInflationRestrictionOne
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyRepresentatives
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteInflationComparison

/-! An inflated positive-degree class dies after restriction to its open
kernel. Shapiro then effaces it by an embedding into finite coefficients. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
private theorem finite_coind_openNormal (U : OpenNormalSubgroup G)
    (B : Rep.{u} k (U : Subgroup G)) [Finite B] :
    Finite (Rep.coind (U : Subgroup G).subtype B) := by
  let H : Subgroup G := U
  haveI : Finite (G ⧸ H) := inferInstance
  let eval (b : Rep.coind H.subtype B) (q : G ⧸ H) : B := b.1 q.out
  refine Finite.of_injective eval fun b c h => Subtype.ext (funext fun g => ?_)
  let q : G ⧸ H := QuotientGroup.mk g
  let h₀ : H := ⟨g / q.out, QuotientGroup.eq_iff_div_mem.1 q.out_eq'.symm⟩
  have hg : H.subtype h₀ * q.out = g := by
    change (g / q.out) * q.out = g
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hq : b.1 q.out = c.1 q.out := congrFun h q
  calc
    b.1 g = B.ρ h₀ (b.1 q.out) := (congrArg b.1 hg).symm.trans (b.2 h₀ q.out)
    _ = B.ρ h₀ (c.1 q.out) := congrArg (B.ρ h₀) hq
    _ = c.1 g := (c.2 h₀ q.out).symm.trans (congrArg c.1 hg)

private theorem exists_restrict_eq_zero (A : Rep.{u} k G) [IsDiscreteRep A]
    (n : ℕ) (x : cohomology A (n + 1)) :
    ∃ U : OpenNormalSubgroup G, (cohomologyRes A (U : Subgroup G) (n + 1)).hom x = 0 := by
  obtain ⟨U, y, hy⟩ := exists_inflation_eq A (n + 1) x
  let I := cohomologyIsoGroupCohomology (A.quotientToInvariants (U : Subgroup G)) (n + 1)
  let z := I.inv.hom y
  have hz : (cohomologyInfl A (U : Subgroup G) (n + 1)).hom z = x := by
    rw [cohomologyInfl_eq_comparison_comp_inflation A U, ModuleCat.comp_apply]
    change (inflation A U (n + 1)).hom (I.hom.hom (I.inv.hom y)) = x
    simpa only [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] using hy
  refine ⟨U, ?_⟩
  rw [← hz, ← ModuleCat.comp_apply, cohomologyInfl_comp_cohomologyRes]
  rfl

/-- Every positive-degree class for discrete coefficients on a profinite group is torsion. -/
theorem exists_nsmul_eq_zero_cohomology_succ (A : Rep.{u} k G) [IsDiscreteRep A]
    (n : ℕ) (x : cohomology A (n + 1)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  obtain ⟨U, hU⟩ := exists_restrict_eq_zero A n x
  let V := U.toOpenSubgroup
  refine ⟨(V : Subgroup G).index, Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  have h := congrArg (fun f => f.hom x) (cohomologyRes_comp_cohomologyCores V A (n + 1))
  change (cohomologyCores V A (n + 1)).hom ((cohomologyRes A (U : Subgroup G) (n + 1)).hom x) =
    (V : Subgroup G).index • x at h
  rw [hU, map_zero] at h
  exact h.symm

private theorem exists_finite_effacement (A : Rep.{u} k G) [IsDiscreteRep A] [Finite A]
    (n : ℕ) (x : cohomology A (n + 1)) :
    ∃ (B : Rep.{u} k G) (hB : IsDiscreteRep B) (_ : Finite B) (f : A ⟶ B),
      letI := hB
      Function.Injective f.hom ∧ (cohomologyMap f (n + 1)).hom x = 0 := by
  obtain ⟨U, hU⟩ := exists_restrict_eq_zero A n x
  let H : Subgroup G := U
  let V : OpenSubgroup G := U.toOpenSubgroup
  let T := Rep.res H.subtype A
  let B := Rep.coind H.subtype T
  letI : IsDiscreteRep B := isDiscreteRep_coind V T
  letI : Finite T := inferInstanceAs (Finite A)
  let f := coindUnit H A
  have evalOne (a : A) : (f.hom a).1 (1 : G) = a :=
    (coindUnit_hom_apply H A a 1).trans
      ((LinearMap.congr_fun (map_one A.ρ) a).trans (Module.End.one_apply a))
  have hf : Function.Injective f.hom := by
    intro a a' h
    exact (evalOne a).symm.trans ((congrArg (fun b : B => b.1 (1 : G)) h).trans (evalOne a'))
  let s := shapiroMap V T (n + 1)
  refine ⟨B, inferInstance, finite_coind_openNormal U T, f, hf, ?_⟩
  apply (asIso s).toLinearEquiv.injective
  have h := cohomologyRes_eq_coindUnit_shapiroMap V A (n + 1)
  change s.hom ((cohomologyMap f (n + 1)).hom x) = s.hom 0
  rw [map_zero, ← ModuleCat.comp_apply, ← h]
  exact hU

/-- Vanishing for all finite discrete coefficients in one degree propagates to the next degree. -/
theorem isZero_cohomology_finite_succ (n : ℕ)
    (hₙ : ∀ (A : Rep.{u} k G) [IsDiscreteRep A] [Finite A], IsZero (cohomology A n))
    (A : Rep.{u} k G) [IsDiscreteRep A] [Finite A] : IsZero (cohomology A (n + 1)) := by
  apply ModuleCat.isZero_iff_subsingleton.2
  have hzero (x : cohomology A (n + 1)) : x = 0 := by
    obtain ⟨B, hB, hfin, f, hf, hx⟩ := exists_finite_effacement A n x
    letI := hB
    letI := hfin
    let W := LinearMap.range f.hom.toLinearMap
    have hW (g : G) : W ≤ W.comap (B.ρ g) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, Rep.hom_comm_apply f g a⟩
    let C := B.quotient W hW
    let q := Rep.mkQ B W hW
    have hq : Function.Surjective q.hom := W.mkQ_surjective
    letI : Finite C := Finite.of_surjective _ hq
    letI : IsDiscreteRep C := ⟨fun c => by
      obtain ⟨b, rfl⟩ := hq c
      refine Subgroup.isOpen_mono ?_ (isOpen_stabilizer B b)
      intro g hg
      rw [mem_stabilizer] at hg ⊢
      change C.ρ g (q.hom b) = q.hom b
      rw [← Rep.hom_comm_apply, hg]⟩
    let S := ShortComplex.mk f q (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero W).2 ⟨a, rfl⟩)))
    have hS : S.ShortExact := shortExact_of_injective_of_surjective S hf
      (fun b hb => (Submodule.Quotient.mk_eq_zero W).1 hb) hq
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (cohomology_exact₁ hS n (n + 1) rfl) x hx
    letI := ModuleCat.isZero_iff_subsingleton.1 (hₙ C)
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hy.symm
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_nsmul_eq_zero_cohomology_succ
#print axioms GroundTheory.ProfCoh.isZero_cohomology_finite_succ
