import Mathlib

/-! Similitude groups for a ring with involution, and their
base-change maps over commutative rational algebras. -/

noncomputable section

open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct

namespace GlobalTheory.LKTrip

section UGroup

variable {S A : Type*} [Ring S] [CommRing A] [Algebra A S]

def uGroup (σ : S →+* Sᵐᵒᵖ) : Subgroup (Sˣ × Aˣ) where
  carrier := {x | ((x.1 : Sˣ) : S) * (σ ((x.1 : Sˣ) : S)).unop = algebraMap A S ((x.2 : Aˣ) : A)}
  mul_mem' := by
    rintro ⟨g, c⟩ ⟨h, d⟩ hg hh
    change (g : S) * (σ g).unop = algebraMap A S c at hg
    change (h : S) * (σ h).unop = algebraMap A S d at hh
    change ((g * h : Sˣ) : S) * (σ ((g * h : Sˣ) : S)).unop = algebraMap A S ((c * d : Aˣ) : A)
    rw [Units.val_mul, Units.val_mul, map_mul, MulOpposite.unop_mul, map_mul]
    calc (g : S) * h * ((σ h).unop * (σ g).unop) = g * (h * (σ h).unop) * (σ g).unop := by
          simp only [mul_assoc]
      _ = algebraMap A S d * ((g : S) * (σ g).unop) := by
          rw [hh, ← Algebra.commutes, mul_assoc]
      _ = algebraMap A S c * algebraMap A S d := by rw [hg]; exact Algebra.commutes _ _
  one_mem' := by
    change ((1 : Sˣ) : S) * (σ ((1 : Sˣ) : S)).unop = algebraMap A S ((1 : Aˣ) : A)
    simp
  inv_mem' := by
    rintro ⟨g, c⟩ hg
    change (g : S) * (σ g).unop = algebraMap A S c at hg
    change ((g⁻¹ : Sˣ) : S) * (σ ((g⁻¹ : Sˣ) : S)).unop = algebraMap A S ((c⁻¹ : Aˣ) : A)
    have hst : (σ g).unop * (σ ((g⁻¹ : Sˣ) : S)).unop = 1 := by
      rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one]
    have hcc : algebraMap A S ((c⁻¹ : Aˣ) : A) * algebraMap A S (c : A) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have key : algebraMap A S (c : A) * (((g⁻¹ : Sˣ) : S) * (σ ((g⁻¹ : Sˣ) : S)).unop) = 1 := by
      rw [← mul_assoc, Algebra.commutes, ← hg, ← mul_assoc, Units.inv_mul, one_mul, hst]
    calc _ = algebraMap A S ((c⁻¹ : Aˣ) : A) *
          (algebraMap A S (c : A) * (((g⁻¹ : Sˣ) : S) * (σ ((g⁻¹ : Sˣ) : S)).unop)) := by
          rw [← mul_assoc, hcc, one_mul]
      _ = _ := by rw [key, mul_one]

theorem mem_uGroup {σ : S →+* Sᵐᵒᵖ} {x : Sˣ × Aˣ} :
    x ∈ uGroup σ ↔ ((x.1 : Sˣ) : S) * (σ ((x.1 : Sˣ) : S)).unop = algebraMap A S ((x.2 : Aˣ) : A) := Iff.rfl

variable {S' A' : Type*} [Ring S'] [CommRing A'] [Algebra A' S']

def uMap {σ : S →+* Sᵐᵒᵖ} {σ' : S' →+* S'ᵐᵒᵖ} (φ : S →+* S') (ψ : A →+* A')
    (hσ : ∀ x, (σ' (φ x)).unop = φ (σ x).unop) (hj : ∀ a, φ (algebraMap A S a) = algebraMap A' S' (ψ a)) :
    uGroup (A := A) σ →* uGroup (A := A') σ' :=
  ((MonoidHom.prodMap (Units.map (φ : S →* S')) (Units.map (ψ : A →* A'))).comp
    (uGroup (A := A) σ).subtype).codRestrict _ fun x => by
    obtain ⟨⟨g, c⟩, hx⟩ := x
    have hx' : (g : S) * (σ g).unop = algebraMap A S c := hx
    show φ g * (σ' (φ g)).unop = algebraMap A' S' (ψ c)
    rw [hσ, ← map_mul, hx', hj]

@[simp] theorem uMap_fst {σ : S →+* Sᵐᵒᵖ} {σ' : S' →+* S'ᵐᵒᵖ} (φ : S →+* S') (ψ : A →+* A')
    (hσ : ∀ x, (σ' (φ x)).unop = φ (σ x).unop) (hj : ∀ a, φ (algebraMap A S a) = algebraMap A' S' (ψ a))
    (x : uGroup (A := A) σ) :
    (((uMap φ ψ hσ hj x : uGroup (A := A') σ') : S'ˣ × A'ˣ).1 : S') = φ ((x : Sˣ × Aˣ).1 : S) := rfl

@[simp] theorem uMap_snd {σ : S →+* Sᵐᵒᵖ} {σ' : S' →+* S'ᵐᵒᵖ} (φ : S →+* S') (ψ : A →+* A')
    (hσ : ∀ x, (σ' (φ x)).unop = φ (σ x).unop) (hj : ∀ a, φ (algebraMap A S a) = algebraMap A' S' (ψ a))
    (x : uGroup (A := A) σ) :
    (((uMap φ ψ hσ hj x : uGroup (A := A') σ') : S'ˣ × A'ˣ).2 : A') = ψ ((x : Sˣ × Aˣ).2 : A) := rfl

end UGroup

section UPoints

variable {C : Type} [Ring C] [Algebra ℚ C] (star : C →+* Cᵐᵒᵖ)

def starT (R : Type) [CommRing R] [Algebra ℚ R] : R ⊗[ℚ] C →+* (R ⊗[ℚ] C)ᵐᵒᵖ :=
  (Algebra.TensorProduct.lift (Algebra.ofId R (R ⊗[ℚ] C)ᵐᵒᵖ)
    ((RingHom.op ((Algebra.TensorProduct.includeRight : C →ₐ[ℚ] R ⊗[ℚ] C) : C →+* R ⊗[ℚ] C)).comp
      star).toRatAlgHom
    (fun x _ => Algebra.commute_algebraMap_left x _)).toRingHom

theorem starT_tmul (R : Type) [CommRing R] [Algebra ℚ R] (r : R) (x : C) :
    (starT star R (r ⊗ₜ x)).unop = r ⊗ₜ (star x).unop := by
  change MulOpposite.unop (MulOpposite.op (r ⊗ₜ[ℚ] (1 : C)) * MulOpposite.op ((1 : R) ⊗ₜ[ℚ] (star x).unop)) = _
  rw [← MulOpposite.op_mul, MulOpposite.unop_op, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

def UPts (R : Type) [CommRing R] [Algebra ℚ R] : Subgroup ((R ⊗[ℚ] C)ˣ × Rˣ) :=
  uGroup (A := R) (starT star R)

def UQpts : Subgroup (Cˣ × ℚˣ) := uGroup (A := ℚ) star

variable {star}

def ubc (R : Type) [CommRing R] [Algebra ℚ R] : UQpts star →* UPts star R :=
  uMap ((Algebra.TensorProduct.includeRight : C →ₐ[ℚ] R ⊗[ℚ] C) : C →+* R ⊗[ℚ] C) (algebraMap ℚ R)
    (fun x => starT_tmul star R 1 x)
    (fun a => by
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact IsScalarTower.algebraMap_apply ℚ R (R ⊗[ℚ] C) a)

def ubcMap {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R') :
    UPts star R →* UPts star R' :=
  uMap ((Algebra.TensorProduct.map f (AlgHom.id ℚ C)).toRingHom) (f : R →+* R')
    (fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r y =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          starT_tmul]
      | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy])
    (fun a => by simp [Algebra.TensorProduct.algebraMap_apply])

def uSimQ : UQpts star →* ℚˣ := (MonoidHom.snd _ _).comp (UQpts star).subtype

def uSimR (R : Type) [CommRing R] [Algebra ℚ R] : UPts star R →* Rˣ :=
  (MonoidHom.snd _ _).comp (UPts star R).subtype

theorem uSimR_ubc (R : Type) [CommRing R] [Algebra ℚ R] (g : UQpts star) :
    ((uSimR R (ubc R g) : Rˣ) : R) = algebraMap ℚ R (uSimQ g : ℚ) := rfl

theorem ubcMap_ubc {R R' : Type} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    (g : UQpts star) : ubcMap f (ubc R g) = ubc R' g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (Algebra.TensorProduct.map f (AlgHom.id ℚ C)) ((1 : R) ⊗ₜ (((g : Cˣ × ℚˣ).1 : Cˣ) : C)) =
      (1 : R') ⊗ₜ (((g : Cˣ × ℚˣ).1 : Cˣ) : C)
    simp [Algebra.TensorProduct.map_tmul]
  · apply Units.ext
    exact f.commutes _

variable [Module.Finite ℚ C]

instance UPts.instTop (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] :
    TopologicalSpace (UPts star R) :=
  letI : TopologicalSpace (R ⊗[ℚ] C) := moduleTopology R (R ⊗[ℚ] C)
  inferInstance

instance UPts.instTopGrp (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup (UPts star R) :=
  letI : TopologicalSpace (R ⊗[ℚ] C) := moduleTopology R (R ⊗[ℚ] C)
  haveI : IsModuleTopology R (R ⊗[ℚ] C) := ⟨rfl⟩
  haveI : IsTopologicalRing (R ⊗[ℚ] C) := IsModuleTopology.isTopologicalRing R (R ⊗[ℚ] C)
  inferInstance

end UPoints

end GlobalTheory.LKTrip

#print axioms GlobalTheory.LKTrip.ubcMap_ubc
