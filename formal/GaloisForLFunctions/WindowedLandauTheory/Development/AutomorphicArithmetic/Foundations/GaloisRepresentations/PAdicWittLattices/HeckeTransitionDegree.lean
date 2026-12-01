import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.FiniteEtaleGaloisClosure

/-! An arbitrary inclusion of tower levels has degree equal to its
relative index. A common normal refinement proves this by counting a
composite fibre in two ways. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3

theorem finrank_comp_of_constant_first {X Y W : Scheme.{0}} {t : W ⟶ Y} {s : Y ⟶ X}
    [IsFinite t] [Etale t] [IsFinite s] [Etale s] {d : ℕ}
    (hd : ∀ y : Y, t.finrank y = d) (x : X) :
    (t ≫ s).finrank x = s.finrank x * d := by
  let Ω := AlgebraicClosure (X.residueField x)
  let a : sp Ω ⟶ X := GlobalTheory.geomPt X x
  let pt : sp Ω := IsLocalRing.closedPoint Ω
  let F := {y : sp Ω ⟶ Y // y ≫ s = a}
  let E (y : F) := {z : sp Ω ⟶ W // z ≫ t = y.val}
  let D := {z : sp Ω ⟶ W // z ≫ t ≫ s = a}
  have e : D ≃ Σ y : F, E y :=
    { toFun := fun z => ⟨⟨z.val ≫ t, by rw [Category.assoc]; exact z.prop⟩, ⟨z.val, rfl⟩⟩
      invFun := fun z => ⟨z.2.val, by rw [← Category.assoc, z.2.prop]; exact z.1.prop⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
        change z ≫ t = y at hz
        subst y
        rfl }
  obtain ⟨hF, hcF⟩ := GlobalTheory.FinEt.card_points_eq_finrank s a pt
  letI : Finite F := hF
  letI : Fintype F := Fintype.ofFinite _
  letI hE (y : F) : Finite (E y) := (GlobalTheory.FinEt.card_points_eq_finrank t y.val pt).1
  letI (y : F) : Fintype (E y) := Fintype.ofFinite _
  have hcard (y : F) : Fintype.card (E y) = d :=
    Nat.card_eq_fintype_card.symm.trans
      ((GlobalTheory.FinEt.card_points_eq_finrank t y.val pt).2.trans (hd _))
  have hD := (GlobalTheory.FinEt.card_points_eq_finrank (t ≫ s) a pt).2
  have ha : a pt = x := GlobalTheory.geomPt_apply X x pt
  rw [ha] at hD hcF
  calc
    _ = Nat.card D := hD.symm
    _ = Nat.card (Σ y : F, E y) := Nat.card_congr e
    _ = Fintype.card F * d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> rfl
    _ = Nat.card F * d := congrArg (fun n : ℕ => n * d) Nat.card_eq_fintype_card.symm
    _ = _ := congrArg (· * d) hcF

namespace Tower

variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {i j : X.ι}

theorem finrank_transition (hle : X.K i ≤ X.K j) (x : X.Z j) :
    (X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2).finrank x =
      (X.K i).relIndex (X.K j) := by
  classical
  obtain ⟨m, hmj, hnorm, hm⟩ := X.deep j {(i, (1 : G))}
  have hmi : X.K m ≤ X.K i := by
    intro u hu
    simpa only [one_mul, inv_one, mul_one] using hm (i, 1) (Finset.mem_singleton_self _) u hu
  have hnorm' : ∀ k ∈ X.K i, ∀ u ∈ X.K m, k * u * k⁻¹ ∈ X.K m :=
    fun k hk => hnorm k (hle hk)
  let t := X.tr m i 1 (X.admitted_one hmi).1 (X.admitted_one hmi).2
  let s := X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2
  let c := X.tr m j 1 (X.admitted_one hmj).1 (X.admitted_one hmj).2
  letI : IsFinite t := X.fin m i _ _
  letI : Etale t := X.etale m i _ _
  letI : IsFinite s := X.fin i j _ _
  letI : Etale s := X.etale i j _ _
  letI := X.normal_subgroupOf hnorm
  letI := X.normal_subgroupOf hnorm'
  letI : Finite (X.LevelGroup (i := m) (j := i)) := X.finite_levelGroup
  letI : Finite (X.LevelGroup (i := m) (j := j)) := X.finite_levelGroup
  have ht : ∀ y, t.finrank y = (X.K m).relIndex (X.K i) :=
    (X.isGalois_of_normal hmi hnorm').finrank_eq
  have hc : c.finrank x = (X.K m).relIndex (X.K j) :=
    (X.isGalois_of_normal hmj hnorm).finrank_eq x
  have hcomp : t ≫ s = c := by
    simpa only [t, s, c, one_mul] using X.tr_mul m i j 1 1
      (X.admitted_one hmi).1 (X.admitted_one hmi).2 (X.admitted_one hle).1 (X.admitted_one hle).2
      (by simpa using (X.admitted_one hmj).1) (by simpa using (X.admitted_one hmj).2)
  have he := finrank_comp_of_constant_first (t := t) (s := s) ht x
  rw [hcomp, hc, ← Subgroup.relIndex_mul_relIndex _ _ _ hmi hle] at he
  have eq := (Nat.mul_comm _ _).trans he
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (X.idx m i)) eq).symm

theorem galSplit_transition (hle : X.K i ≤ X.K j) :
    GalSplit (X.tr i j 1 (X.admitted_one hle).1 (X.admitted_one hle).2) := by
  letI := X.fin i j (X.admitted_one hle).1 (X.admitted_one hle).2
  letI := X.etale i j (X.admitted_one hle).1 (X.admitted_one hle).2
  exact galSplit_of_constant_finrank _ _ (X.finrank_transition hle)

end Tower
end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Tower.finrank_transition
#print axioms UpperTheory.Gal.G3.Tower.galSplit_transition
