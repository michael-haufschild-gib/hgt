import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalGaloisClassFormation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedKummerSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleTorsionCoordinates

/-! The local invariant identifies degree-two Kummer cohomology with torsion.
Divisibility of the invariant group reduces degree-three vanishing to units. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] {n : ℕ} (hn : (n : K) ≠ 0)
  (V : OpenSubgroup Gal(Ω/K))

noncomputable def openKummerH2Invariant :
    cohomology (kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))).X₁ 2 →+ QZ.torsionAt n := by
  let S := kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))
  let inv : cohomology S.X₂ 2 →+ QZ := (localClassFormationOfIsSepClosure K Ω).inv V
  refine (inv.comp (cohomologyMap S.f 2).hom.toAddMonoidHom).codRestrict _ fun x => ?_
  let y : cohomology S.X₂ 2 := (cohomologyMap S.f 2).hom x
  change n • inv y = 0
  have hmul : (cohomologyMap S.g 2).hom y = n • y :=
    cohomologyMap_kummerSequenceRes_g_apply n (V : Subgroup Gal(Ω/K)) 2 y
  calc
    n • inv y = inv (n • y) := (map_nsmul inv n y).symm
    _ = inv ((cohomologyMap S.g 2).hom y) := congrArg inv hmul.symm
    _ = 0 := (congrArg inv (cohomologyMap_g_cohomologyMap_f_apply (S := S) 2 x)).trans
      (map_zero inv)

include hn in
theorem openKummerH2Invariant_bijective :
    Function.Bijective (openKummerH2Invariant K Ω (n := n) V) := by
  let S := kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))
  let C := localClassFormationOfIsSepClosure K Ω
  have hS : S.ShortExact := kummerSequenceRes_shortExact n _ hn
  have h1 : Subsingleton (cohomology S.X₃ 1) :=
    ModuleCat.isZero_iff_subsingleton.1 (C.isZero_H1_open_subgroups V)
  let inv : cohomology S.X₂ 2 →+ QZ := C.inv V
  have hinv : Function.Bijective inv := C.inv_bijective V
  have hval (x : cohomology S.X₁ 2) :
      (openKummerH2Invariant K Ω (n := n) V x : QZ) =
        inv ((cohomologyMap S.f 2).hom x) := rfl
  constructor
  · intro x y h
    have hxy := (hval x).symm.trans ((congrArg Subtype.val h).trans (hval y))
    exact cohomologyMap_f_injective_of_subsingleton hS 1 h1 (hinv.1 hxy)
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := hinv.2 z
    have hg : (cohomologyMap S.g 2).hom w = 0 := by
      apply hinv.1
      have hmul : (cohomologyMap S.g 2).hom w = n • w :=
        cohomologyMap_kummerSequenceRes_g_apply n (V : Subgroup Gal(Ω/K)) 2 w
      calc
        inv ((cohomologyMap S.g 2).hom w) = inv (n • w) := congrArg inv hmul
        _ = n • z := (map_nsmul inv n w).trans (congrArg (n • ·) hw)
        _ = inv 0 := hz.trans (map_zero inv).symm
    obtain ⟨x, hx⟩ := exists_cohomologyMap_f_eq hS 2 w hg
    exact ⟨x, Subtype.ext ((hval x).trans ((congrArg inv hx).trans hw))⟩

include hn in
theorem finite_cohomology_two_rootsOfUnity_open :
    Finite (cohomology (kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))).X₁ 2) := by
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  letI : NeZero n := ⟨hn0⟩
  haveI : Finite (QZ.torsionAt n) :=
    Finite.of_equiv _ (QZ.zmodTorsionEquiv (Nat.pos_of_ne_zero hn0)).toEquiv
  exact Finite.of_injective _ (openKummerH2Invariant_bijective K Ω hn V).1

include hn in
theorem subsingleton_cohomology_three_rootsOfUnity_open
    (h3 : Subsingleton (cohomology (Rep.res (V : Subgroup Gal(Ω/K)).subtype (galUnits.{0} K Ω)) 3)) :
    Subsingleton (cohomology (kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))).X₁ 3) := by
  let S := kummerSequenceRes (K := K) n (V : Subgroup Gal(Ω/K))
  let C := localClassFormationOfIsSepClosure K Ω
  have hS : S.ShortExact := kummerSequenceRes_shortExact n _ hn
  let inv : cohomology S.X₂ 2 →+ QZ := C.inv V
  have hinv : Function.Bijective inv := C.inv_bijective V
  have hdiv : Function.Surjective ((cohomologyMap S.g 2).hom) := by
    intro x
    obtain ⟨q, hq⟩ := QZ.mk_surjective (inv x)
    obtain ⟨y, hy⟩ := hinv.2 (QZ.mk (q / n))
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (fun h => hn (by simp [h]))
    have hcancel : (n : ℚ) * (q / n) = q := by field_simp
    refine ⟨y, hinv.1 ?_⟩
    have hmul : (cohomologyMap S.g 2).hom y = n • y :=
      cohomologyMap_kummerSequenceRes_g_apply n (V : Subgroup Gal(Ω/K)) 2 y
    calc
      inv ((cohomologyMap S.g 2).hom y) = inv (n • y) := congrArg inv hmul
      _ = n • inv y := map_nsmul inv n y
      _ = inv x := by rw [hy, ← QZ.mk_nsmul, nsmul_eq_mul, hcancel, hq]
  have hz (x : cohomology S.X₁ 3) : x = 0 := by
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (cohomology_exact₁ hS 2 3 rfl) x (h3.elim _ _)
    obtain ⟨z, rfl⟩ := hdiv y
    exact congrArg (fun f => f.hom z) (comp_δ hS 2 3 rfl)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.openKummerH2Invariant_bijective
#print axioms GroundTheory.ProfCoh.finite_cohomology_two_rootsOfUnity_open
#print axioms GroundTheory.ProfCoh.subsingleton_cohomology_three_rootsOfUnity_open
