import Mathlib.Algebra.Field.ZMod
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactShared

/-!
# Symmetric extension through the last coefficient

On n polynomial branches with p = X^d and n zero in k, all equal
weights below the final layer give symmetric laws in one orbit.
At the last layer a symmetric extension exists exactly when the
constant term of the velocity times d vanishes. In particular over
the field with three elements there are two equivalent symmetric
laws with nine lifts each, having three and zero symmetric lifts.
-/
namespace HTGeometry.ConstraintRelativity.Contact
open Polynomial Module
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

namespace LastLayer
open Coordinates
variable {d : ℕ} {o : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem lower_derivative (k : Type*) [Field k] (d : ℕ) :
    (X : k[X])^(d-1) ∣ derivative (X^d) := by
  rw [derivative_X_pow]
  exact dvd_mul_left _ _

omit [Fintype ι] [DecidableEq ι] in
theorem last_kernel (k : Type*) [Field k] {d : ℕ} (hd : 2 ≤ d) :
    (X : k[X])^d ∣ X^(d-1)*derivative (X^d) := by
  have e : (X : k[X])^d ∣ X^(d-1)*X^(d-1) := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  exact e.trans (mul_dvd_mul_left _ (lower_derivative k d))

omit [Fintype ι] [DecidableEq ι] in
theorem last_condition {d : ℕ} (hd : 1 ≤ d) (c : k[X]) :
    AdjoinRoot.mk (X^d) c * AdjoinRoot.mk (X^d) (derivative (X^d)) = 0 ↔
      c.coeff 0 * (d : k) = 0 := by
  rw [← map_mul,AdjoinRoot.mk_eq_zero,derivative_X_pow,← mul_assoc]
  have eq : (X : k[X])^d = X * X^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
  rw [eq,mul_dvd_mul_iff_right (monic_X_pow _).ne_zero,X_dvd_iff,coeff_mul_C]

omit [DecidableEq ι] in
theorem branch_count (hz : (Fintype.card ι : k) = 0) (q : k[X]) :
    (Fintype.card ι : AdjoinRoot q) = 0 := by
  simpa only [map_natCast,map_zero] using congrArg (algebraMap k (AdjoinRoot q)) hz

omit [DecidableEq ι] in
theorem lower (hz : (Fintype.card ι : k) = 0) (o : ι) (d : ℕ) (c : k[X]) :
    Parameters (X^d) (X^(d-1)) o (fun _ => 1) (AdjoinRoot.mk (X^(d-1)) c) := by
  refine ⟨monic_X_pow _,pow_dvd_pow _ (Nat.sub_le _ _),rfl,fun _ => isUnit_one,?_⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,branch_count hz,
    AdjoinRoot.mk_eq_zero.mpr (lower_derivative k d),mul_zero]

theorem related (hz : (Fintype.card ι : k) = 0) (o : ι) (d : ℕ) (c e : k[X]) :
    Related (X^d) (X^(d-1)) (realization (lower hz o d c)) (realization (lower hz o d e)) :=
  (zero_derivative _ _ (monic_X_pow d).ne_zero (lower_derivative k d)).mpr rfl

theorem symmetric (hn : 2 < Fintype.card ι) (hz : (Fintype.card ι : k) = 0)
    (hd : 2 ≤ d) (o : ι) (c : k[X]) :
    Nonempty (Symmetric (X^d) (lower hz o d c)) ↔ c.coeff 0 * (d : k) = 0 := by
  have hd' := pow_dvd_pow (X : k[X]) (Nat.sub_le d 1)
  rw [obstruction (monic_X_pow d).ne_zero hn _ (monic_X_pow d) dvd_rfl hd'
    (last_kernel k hd) (project_mk hd' c),branch_count hz,
    last_condition (by omega),invariant_iff _ (monic_X_pow _).ne_zero hn,
    and_iff_right (by intro i; rfl)]

/-- With d invertible, the last layer introduces no new orbit invariant.
Two upper laws are related exactly when their reductions are related. -/
theorem orbit_iff (hc : (d : k) ≠ 0)
    {u w : ι → AdjoinRoot ((X : k[X])^d)} {v s : AdjoinRoot ((X : k[X])^d)}
    (H : Parameters (X^d) (X^d) o u v) (J : Parameters (X^d) (X^d) o w s) :
    let hd := pow_dvd_pow (X : k[X]) (Nat.sub_le d 1)
    Related (X^d) (X^d) (realization H) (realization J) ↔
      Related (X^d) (X^(d-1)) (realization (H.lower (monic_X_pow _) hd))
        (realization (J.lower (monic_X_pow _) hd)) := by
  intro hd
  have hu := ((isUnit_iff_ne_zero.mpr hc).map C).map (AdjoinRoot.mk ((X : k[X])^d))
  rw [orbits H J (monic_X_pow d).ne_zero,
    zero_derivative _ _ (monic_X_pow d).ne_zero (lower_derivative k d),funext_iff]
  apply forall_congr'
  intro i
  rw [Function.comp_apply,Function.comp_apply,eq_comm,← sub_eq_zero,← map_sub,
    kernel_iff hd,derivative_X_pow,map_mul]
  constructor
  · exact fun h => (dvd_mul_left _ _).trans h
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    exact ⟨a*z,by rw [hz,← mul_assoc,mul_right_comm _ _ a,ha,one_mul]⟩

theorem across (hn : 2 < Fintype.card ι) (hc : (d : k) ≠ 0)
    {a : ι → AdjoinRoot ((X : k[X])^(d-1))} {b c : AdjoinRoot ((X : k[X])^(d-1))}
    {h : Parameters (X^d) (X^(d-1)) o a b} {j : Parameters (X^d) (X^(d-1)) o a c}
    (A : Fibre (X^d) h) (B : Fibre (X^d) j) :
    Related (X^d) (X^d) A.val B.val := by
  obtain ⟨_,⟨u,v,H,rfl⟩,ha⟩ := A
  obtain ⟨_,⟨w,s,J,rfl⟩,hb⟩ := B
  have hd := pow_dvd_pow (X : k[X]) (Nat.sub_le d 1)
  have hp := (monic_X_pow (R := k) d).ne_zero
  apply (orbit_iff hc H J).mpr
  apply (zero_derivative _ _ hp (lower_derivative k d)).mpr
  exact ((reduces_iff hp hn h H hd).mp ha).1.trans ((reduces_iff hp hn j J hd).mp hb).1.symm

theorem raw [Finite k] (hn : 2 < Fintype.card ι) (hd : 2 ≤ d)
    {a : ι → AdjoinRoot ((X : k[X])^(d-1))} {b : AdjoinRoot ((X : k[X])^(d-1))}
    (h : Parameters (X^d) (X^(d-1)) o a b) :
    Nat.card (Fibre (X^d) h) = (Nat.card k)^(Fintype.card ι-1) := by
  have hr : (X : k[X])^d ∣ (X^(d-1))^d := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  rw [Coordinates.count h (monic_X_pow d).ne_zero hn (monic_X_pow _) dvd_rfl
    (pow_dvd_pow _ (Nat.sub_le _ _)) hr,natDegree_X_pow,natDegree_X_pow,
    show d-(d-1) = 1 by omega,mul_one]

namespace Three

private theorem size : 2 < Fintype.card (Fin 3) := by decide
private theorem characteristic : (Fintype.card (Fin 3) : ZMod 3) = 0 := by
  rw [Fintype.card_fin]
  decide

abbrev law (c : (ZMod 3)[X]) := lower characteristic 0 2 c
abbrev lifts (c : (ZMod 3)[X]) := Fibre (X^2) (law c)
abbrev fixedLifts (c : (ZMod 3)[X]) := Symmetric (X^2) (law c)

theorem nine (c : (ZMod 3)[X]) : Nat.card (lifts c) = 9 := by
  rw [lifts,raw size (by decide),Nat.card_zmod,Fintype.card_fin]
  decide

theorem three : Nat.card (fixedLifts 0) = 3 := by
  have hs : Nonempty (fixedLifts 0) :=
    (symmetric size characteristic (d := 2) (by decide) 0 0).mpr (by rw [coeff_zero,zero_mul])
  rw [fixedLifts,symmetric_count (monic_X_pow 2).ne_zero size (law 0)
    (monic_X_pow 2) dvd_rfl (pow_dvd_pow _ (Nat.sub_le _ _))
      (last_kernel _ (by decide)) hs,Nat.card_zmod,natDegree_X_pow,natDegree_X_pow]
  decide

theorem none : ¬Nonempty (fixedLifts 1) := by
  unfold fixedLifts law
  rw [symmetric size characteristic (d := 2) (by decide),coeff_one_zero,one_mul]
  decide

theorem one_class (c e : (ZMod 3)[X]) :
    Related (X^2) (X^(2-1)) (realization (law c)) (realization (law e)) ∧
    ∀ A : lifts c, ∀ B : lifts e, Related (X^2) (X^2) A.val B.val :=
  ⟨related characteristic 0 2 c e,fun A B => across size (by decide) A B⟩

theorem memory (c : (ZMod 3)[X]) (A : lifts c) (l n : ℕ) :
    (Both (realization (law c)) (X^2) (spike (X^2) 0 (X^0)) l n ↔ 1 ≤ l ∧ 4 ≤ n) ∧
    (Both A.val (X^2) (spike (X^2) 0 (X^1)) l n ↔ 2 ≤ l ∧ 6 ≤ n) := by
  obtain ⟨_,⟨_,_,h,rfl⟩,_⟩ := A
  exact ⟨joint (m := 0) size (law c) (by decide) l n,joint (m := 1) size h (by decide) l n⟩

end Three

end LastLayer

end
end HTGeometry.ConstraintRelativity.Contact
