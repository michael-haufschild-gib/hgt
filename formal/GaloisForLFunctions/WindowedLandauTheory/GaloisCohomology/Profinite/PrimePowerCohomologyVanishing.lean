import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyExactSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientCardinality
import Mathlib.Algebra.Module.ZMod

/-! Finiteness and vanishing for all finite characteristic-p modules extend
to finite modules killed by a power of p. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : ℕ} [Fact p.Prime]

private theorem finite_and_vanishing_cohomology_of_finite_primePower (n : ℕ)
    (hprime : ∀ (B : Rep.{0} (ZMod p) G) [IsDiscreteRep B] [Finite B], Finite (cohomology B n))
    (r : ℕ) (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A]
    (hann : ∀ a : A, p ^ r • a = 0) : Finite (cohomology A n) ∧
      ((∀ (B : Rep.{0} (ZMod p) G) [IsDiscreteRep B] [Finite B], IsZero (cohomology B n)) →
        IsZero (cohomology A n)) := by
  have primeCase (B : Rep.{0} k G) [IsDiscreteRep B] [Finite B]
      (h : ∀ b : B, p • b = 0) : Finite (cohomology B n) ∧
        ((∀ (D : Rep.{0} (ZMod p) G) [IsDiscreteRep D] [Finite D], IsZero (cohomology D n)) →
          IsZero (cohomology B n)) := by
    letI : Module (ZMod p) B.V := AddCommGroup.zmodModule h
    let σ : Representation (ZMod p) G B.V := by
      refine
        { toFun := fun g => (B.ρ g).toAddMonoidHom.toZModLinearMap p
          map_one' := ?_
          map_mul' := ?_ }
      · apply LinearMap.ext
        intro b
        change B.ρ 1 b = b
        exact LinearMap.congr_fun (map_one B.ρ) b
      · intro g g'
        apply LinearMap.ext
        intro b
        change B.ρ (g * g') b = B.ρ g (B.ρ g' b)
        exact LinearMap.congr_fun (map_mul B.ρ g g') b
    let D := Rep.of σ
    letI : IsDiscreteRep D := ⟨fun b => isOpen_stabilizer B b⟩
    letI : Finite D := inferInstanceAs (Finite B)
    obtain ⟨e⟩ := CompanionTheory.LocalTateOrthogonality.Gcoh.cohomology_addEquiv_of_equivariant
      B D (AddEquiv.refl _) (fun _ _ => rfl) n
    letI := hprime D
    refine ⟨Finite.of_equiv _ e.symm.toEquiv, fun hz => ?_⟩
    letI := ModuleCat.isZero_iff_subsingleton.1 (hz D)
    exact ModuleCat.isZero_iff_subsingleton.2 e.toEquiv.subsingleton
  induction r generalizing A with
  | zero =>
    apply primeCase A
    intro a
    have ha : a = 0 := by simpa only [pow_zero, one_nsmul] using hann a
    rw [ha, nsmul_zero]
  | succ r ih =>
    let m : A →ₗ[k] A := (p : k) • LinearMap.id
    have hm (a : A) : m a = p • a := by simp [m, Nat.cast_smul_eq_nsmul]
    let W := LinearMap.range m
    have hW (g : G) : W ≤ W.comap (A.ρ g) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, by simp only [hm, map_nsmul]⟩
    let B := A.subrepresentation W hW
    let C := A.quotient W hW
    let f := Rep.subtype A W hW
    let q := Rep.mkQ A W hW
    letI : Finite B := inferInstanceAs (Finite W)
    letI : Finite C := Finite.of_surjective W.mkQ W.mkQ_surjective
    letI : IsDiscreteRep B := ⟨fun b => by
      have h : stabilizer B.ρ b = stabilizer A.ρ b.val := by
        ext g
        rw [mem_stabilizer, mem_stabilizer]
        exact Subtype.ext_iff
      rw [h]
      exact isOpen_stabilizer A b.val⟩
    letI : IsDiscreteRep C := ⟨fun c => by
      obtain ⟨a, rfl⟩ := W.mkQ_surjective c
      refine Subgroup.isOpen_mono ?_ (isOpen_stabilizer A a)
      intro g hg
      rw [mem_stabilizer] at hg ⊢
      change C.ρ g (q.hom a) = q.hom a
      rw [← Rep.hom_comm_apply, hg]⟩
    let X := ShortComplex.mk f q (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro a
      exact (Submodule.Quotient.mk_eq_zero W).2 a.prop)
    have hX : X.ShortExact := shortExact_of_injective_of_surjective X Subtype.val_injective
      (fun a ha => ⟨⟨a, (Submodule.Quotient.mk_eq_zero W).1 ha⟩, rfl⟩) W.mkQ_surjective
    have hB := ih B (fun b => by
      obtain ⟨a, ha⟩ := b.prop
      apply Subtype.ext
      change p ^ r • b.val = 0
      rw [← ha, hm, ← mul_nsmul', ← pow_succ]
      exact hann a)
    have hC := primeCase C (fun c => by
      obtain ⟨a, rfl⟩ := W.mkQ_surjective c
      change p • W.mkQ a = 0
      rw [← map_nsmul]
      exact (Submodule.Quotient.mk_eq_zero W).2 ⟨a, hm a⟩)
    letI := hB.1
    letI := hC.1
    have hker : ((cohomologyMap q n).hom.toAddMonoidHom).ker =
        ((cohomologyMap f n).hom.toAddMonoidHom).range :=
      congrArg Submodule.toAddSubgroup (cohomology_exact₂ hX n).moduleCat_range_eq_ker.symm
    refine ⟨GroundTheory.GroupCoh.finite_of_exact _ _ hker, fun hzero => ?_⟩
    apply ModuleCat.isZero_iff_subsingleton.2
    have hz (x : cohomology A n) : x = 0 := by
      obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hX n)
        x ((ModuleCat.isZero_iff_subsingleton.1 (hC.2 hzero)).elim _ _)
      rw [(ModuleCat.isZero_iff_subsingleton.1 (hB.2 hzero)).elim b 0, map_zero] at hb
      exact hb.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem finite_cohomology_of_finite_primePower (n : ℕ)
    (hprime : ∀ (B : Rep.{0} (ZMod p) G) [IsDiscreteRep B] [Finite B], Finite (cohomology B n))
    (r : ℕ) (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A]
    (hann : ∀ a : A, p ^ r • a = 0) : Finite (cohomology A n) :=
  (finite_and_vanishing_cohomology_of_finite_primePower n hprime r A hann).1

theorem isZero_cohomology_of_finite_primePower (n : ℕ)
    (hprime : ∀ (B : Rep.{0} (ZMod p) G) [IsDiscreteRep B] [Finite B], IsZero (cohomology B n))
    (r : ℕ) (A : Rep.{0} k G) [IsDiscreteRep A] [Finite A]
    (hann : ∀ a : A, p ^ r • a = 0) : IsZero (cohomology A n) :=
  (finite_and_vanishing_cohomology_of_finite_primePower n (by
    intro B hB hfinB
    letI := ModuleCat.isZero_iff_subsingleton.1 (hprime B)
    infer_instance) r A hann).2 hprime

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isZero_cohomology_of_finite_primePower

#print axioms GroundTheory.ProfCoh.finite_cohomology_of_finite_primePower
