import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactClassification

/-!
# Changes of branch coordinates over a fixed polynomial contact

Work on the last jets needed by a law, modulo pg with g dividing p.
Every algebra automorphism over the common reduction modulo p acts
by f ↦ f + p c f'. A prescribed c gives an automorphism precisely when
1 + c p' is invertible modulo g. No division by factorials is used.
-/

namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial
noncomputable section

variable {k : Type*} [Field k] {p g : k[X]}

/-- Reduction to the common contact. -/
def reduce (p g : k[X]) : AdjoinRoot (p*g) →ₐ[k] AdjoinRoot p :=
  Ideal.Quotient.liftₐ (Ideal.span {p*g}) (AdjoinRoot.mkₐ p) (by
    intro a ha
    exact AdjoinRoot.mk_eq_zero.mpr ((dvd_mul_right p g).trans
      (Ideal.mem_span_singleton.mp ha)))

theorem reduce_mk (p g f : k[X]) :
    reduce p g (AdjoinRoot.mk (p*g) f) = AdjoinRoot.mk p f := by
  rfl

abbrev JetMap (p g : k[X]) := AdjoinRoot (p*g) →ₐ[k] AdjoinRoot (p*g)
abbrev JetEquiv (p g : k[X]) := AdjoinRoot (p*g) ≃ₐ[k] AdjoinRoot (p*g)

/-- A change of coordinates must leave the common reduction fixed. -/
def Over (p g : k[X]) (e : JetEquiv p g) := ∀ x, reduce p g (e x) = reduce p g x

/-- The polynomial expression for the first-order substitution. -/
def adjust (p c a : k[X]) := a + p * (c * derivative a)

def factor (p g c : k[X]) :=
  1 + AdjoinRoot.mk g (derivative p) * AdjoinRoot.mk g c

def substitution (h : g ∣ p) (c : k[X]) : k[X] →ₐ[k] AdjoinRoot (p*g) where
  toFun a := AdjoinRoot.mk (p*g) (adjust p c a)
  map_zero' := by simp [adjust]
  map_one' := by simp [adjust]
  map_add' := by
    intro a b
    rw [← map_add]
    congr 1
    simp only [adjust,map_add]
    ring
  map_mul' := by
    intro a b
    rw [← map_mul,AdjoinRoot.mk_eq_mk]
    obtain ⟨d,hd⟩ := h
    refine ⟨-d * (c * derivative a) * (c * derivative b),?_⟩
    simp only [adjust,derivative_mul,hd]
    ring
  commutes' := by
    intro a
    change AdjoinRoot.mk (p*g) (adjust p c (C a)) = _
    rw [adjust,derivative_C,mul_zero,mul_zero,add_zero]
    exact (AdjoinRoot.mkₐ (p*g)).commutes a

theorem substitution_zero (h : g ∣ p) (c : k[X]) :
    ∀ a ∈ Ideal.span {p*g}, substitution h c a = 0 := by
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul]
  suffices substitution h c (p*g) = 0 from by rw [this,zero_mul]
  change AdjoinRoot.mk (p*g) (adjust p c (p*g)) = 0
  rw [AdjoinRoot.mk_eq_zero,adjust,derivative_mul]
  obtain ⟨d,hd⟩ := h
  refine ⟨1+c*(derivative p + d*derivative g),?_⟩
  rw [hd]
  ring

def changeMap (h : g ∣ p) (c : k[X]) : JetMap p g :=
  Ideal.Quotient.liftₐ _ (substitution h c) (substitution_zero h c)

theorem change_apply (h : g ∣ p) (c a : k[X]) :
    changeMap h c (AdjoinRoot.mk (p*g) a) = AdjoinRoot.mk (p*g) (adjust p c a) := by
  rfl

/-- An endomorphism of the jet algebra is determined by the coordinate. -/
theorem jet_ext (e f : JetMap p g)
    (h : e (AdjoinRoot.mk (p*g) X) = f (AdjoinRoot.mk (p*g) X)) : e = f := by
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
  induction a using Polynomial.induction_on with
  | C a =>
    change e (AdjoinRoot.mkₐ (p*g) (algebraMap k k[X] a)) =
      f (AdjoinRoot.mkₐ (p*g) (algebraMap k k[X] a))
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | monomial n a ih => rw [pow_succ,← mul_assoc,map_mul,map_mul e,map_mul f,h,ih]

theorem displacement (h : g ∣ p) {e : JetEquiv p g} (he : Over p g e) :
    ∃ c : k[X], ∀ a, e (AdjoinRoot.mk (p*g) a) = AdjoinRoot.mk (p*g) (adjust p c a) := by
  obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (e (AdjoinRoot.mk (p*g) X))
  have hr := he (AdjoinRoot.mk (p*g) X)
  rw [← hb,reduce_mk,reduce_mk,AdjoinRoot.mk_eq_mk] at hr
  obtain ⟨c,hc⟩ := hr
  have eq : e.toAlgHom = changeMap h c := by
    apply jet_ext
    rw [change_apply,adjust,derivative_X,mul_one,← hc,add_sub_cancel]
    exact hb.symm
  refine ⟨c,fun a => ?_⟩
  exact (AlgHom.congr_fun eq _).trans (change_apply h c a)

/-- The coefficient of a multiple of p transforms by the factor
1 + p' c, and its residue lives modulo g. -/
theorem change_vertical (h : g ∣ p) (c a : k[X]) :
    changeMap h c (AdjoinRoot.mk (p*g) (p*a)) =
      AdjoinRoot.mk (p*g) (p*((1 + derivative p*c)*a)) := by
  rw [change_apply,AdjoinRoot.mk_eq_mk,adjust,derivative_mul]
  obtain ⟨d,hd⟩ := h
  refine ⟨d*c*derivative a,?_⟩
  rw [hd]
  ring

theorem vertical_eq (hp : p ≠ 0) (a b : k[X]) :
    AdjoinRoot.mk (p*g) (p*a) = AdjoinRoot.mk (p*g) (p*b) ↔
      AdjoinRoot.mk g a = AdjoinRoot.mk g b := by
  rw [AdjoinRoot.mk_eq_mk,← mul_sub,mul_dvd_mul_iff_left hp,AdjoinRoot.mk_eq_mk]

theorem composite (h : g ∣ p) (hp : p ≠ 0) (c d : k[X])
    (he : AdjoinRoot.mk g c + factor p g c * AdjoinRoot.mk g d = 0) :
    (changeMap h c).comp (changeMap h d) = AlgHom.id k (AdjoinRoot (p*g)) := by
  apply jet_ext
  rw [AlgHom.comp_apply,change_apply h d,adjust,derivative_X,mul_one,map_add,map_add,
    change_vertical,change_apply,adjust,derivative_X,mul_one,map_add,add_assoc,
    ← map_add,← mul_add]
  have hz : AdjoinRoot.mk (p*g) (p*(c+(1+derivative p*c)*d)) = 0 := by
    rw [AdjoinRoot.mk_eq_zero,mul_dvd_mul_iff_left hp,← AdjoinRoot.mk_eq_zero,
      map_add,map_mul,map_add,map_one,map_mul]
    exact he
  rw [hz,add_zero]
  rfl

theorem coordinate (h : g ∣ p) (hp : p ≠ 0) (c : k[X])
    (hu : IsUnit (factor p g c)) :
    ∃ e : JetEquiv p g, Over p g e ∧
      ∀ a, e (AdjoinRoot.mk (p*g) a) = AdjoinRoot.mk (p*g) (adjust p c a) := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  obtain ⟨d,hd⟩ := AdjoinRoot.mk_surjective (-(b*AdjoinRoot.mk g c))
  have he : AdjoinRoot.mk g c + factor p g c * AdjoinRoot.mk g d = 0 := by
    rw [hd,mul_neg,← mul_assoc,hb,one_mul,add_neg_cancel]
  have hs : AdjoinRoot.mk g d + factor p g d * AdjoinRoot.mk g c = 0 := by
    rw [← he]
    unfold factor
    ring
  let e := AlgEquiv.ofAlgHom _ _ (composite h hp c d he) (composite h hp d c hs)
  refine ⟨e,?_,change_apply h c⟩
  intro z
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
  change reduce p g (changeMap h c (AdjoinRoot.mk (p*g) a)) = _
  rw [change_apply,reduce_mk,reduce_mk,adjust,map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero]

theorem coordinate_iff (h : g ∣ p) (hp : p ≠ 0) (c : k[X]) :
    (∃ e : JetEquiv p g, Over p g e ∧
      ∀ a, e (AdjoinRoot.mk (p*g) a) = AdjoinRoot.mk (p*g) (adjust p c a)) ↔
      IsUnit (factor p g c) := by
  refine ⟨?_,coordinate h hp c⟩
  rintro ⟨e,he,ha⟩
  have hs : Over p g e.symm := by
    intro x
    simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  obtain ⟨b,hb⟩ := displacement h hs
  have hc (a : k[X]) : e (AdjoinRoot.mk (p*g) (p*a)) =
      AdjoinRoot.mk (p*g) (p*((1+derivative p*c)*a)) :=
    (ha _).trans ((change_apply h c (p*a)).symm.trans (change_vertical h c a))
  have hd (a : k[X]) : e.symm (AdjoinRoot.mk (p*g) (p*a)) =
      AdjoinRoot.mk (p*g) (p*((1+derivative p*b)*a)) :=
    (hb _).trans ((change_apply h b (p*a)).symm.trans (change_vertical h b a))
  have H := e.apply_symm_apply (AdjoinRoot.mk (p*g) (p*1))
  rw [hd,hc,vertical_eq hp,mul_one] at H
  simp only [map_mul,map_add,map_one] at H
  exact IsUnit.of_mul_eq_one (factor p g b) H

end
end HTGeometry.ConstraintRelativity.Contact
