import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateSections
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField

/-! Geometric points detect equality of sections of a torsion Tate
twist. A local multiple of a primitive generator vanishes if its
restriction to a geometric point vanishes. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

theorem Sec.eq_of_loc {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}}
    {x y : Sec F U} (h : Loc U fun V g => Sec.res g x = Sec.res g y) : x = y := by
  obtain ⟨S, hS, hloc⟩ := h
  have hF : Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose Scheme.etaleTopology (forget (ModuleCat.{1} (ULift.{1} R)))).obj F).cond
  exact (hF S hS).isSeparatedFor.ext hloc

theorem Sec.eq_of_isEmpty {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}}
    [IsEmpty U] (x y : Sec F U) : x = y := by
  apply Sec.eq_of_loc
  rw [loc_iff_etale_affine_points U _ (fun V W g k h => by rw [Sec.res_comp, Sec.res_comp, h])]
  exact fun u => (IsEmpty.false u).elim

theorem nsmul_twSection {q : ℕ} (i : ℤ) {U : Scheme.{0}} (y : Sec (tw q i) U) :
    q • y = 0 := by
  have h : (q : ULift.{1} (ZMod q)) = 0 := by
    apply ULift.ext
    simp
  rw [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q)) q y, h, zero_smul]

theorem twSection_eq_zero_of_geometricPoints {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (y : Sec (tw q i) U)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Spec (CommRingCat.of K) ⟶ U),
      Sec.res x y = 0) : y = 0 := by
  apply Sec.eq_of_loc
  apply (twSection_locally_generated i y).imp
  intro V g hg
  rw [Sec.res_zero]
  rcases hg with hz | ⟨ζ, c, hc⟩
  · exact hz
  · rcases isEmpty_or_nonempty V with hV | hV
    · letI := hV
      exact Sec.eq_of_isEmpty _ _
    obtain ⟨v⟩ := hV
    let K := AlgebraicClosure (V.residueField v)
    let x : Spec (CommRingCat.of K) ⟶ V :=
      Spec.map (CommRingCat.ofHom (algebraMap (V.residueField v) K)) ≫ V.fromSpecResidueField v
    have hp := h K (x ≫ g)
    rw [Sec.res_comp, hc, Sec.res_nsmul, res_twGen] at hp
    letI : Nonempty (Spec (CommRingCat.of K)) := ⟨IsLocalRing.closedPoint K⟩
    obtain ⟨d, hd⟩ := dvd_of_twGen_nsmul_eq_zero i (ζ.map x.appTop.hom) c hp
    rw [hc, hd, mul_nsmul', nsmul_twSection]

theorem twSection_ext_geometricPoints {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    {x y : Sec (tw q i) U}
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : Spec (CommRingCat.of K) ⟶ U),
      Sec.res g x = Sec.res g y) : x = y := by
  apply sub_eq_zero.mp
  refine twSection_eq_zero_of_geometricPoints i (x - y) fun K _ _ g => ?_
  rw [Sec.res_sub, h K g, sub_self]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.twSection_ext_geometricPoints
