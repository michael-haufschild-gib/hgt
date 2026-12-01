import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.RationalAdelesAwayFromPrime
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.HermitianSignatureCounts
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.UnitaryInvolutionPoints

/-! Central simple algebra data for an adelic unitary similitude
group, with real signatures and p-adic localization. -/

noncomputable section

open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct

namespace GlobalTheory.LKTrip

def LiesOver {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (Kq : Subfield F) (u : Kq →+* ℚ_[p])
    (τ : F →+* PadicAlgCl p) : Prop :=
  ∀ x : Kq, τ x = algebraMap ℚ_[p] (PadicAlgCl p) (u x)

section Local

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]

def FwOf (τ : F →+* PadicAlgCl p) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (Set.range τ)

def embOf (τ : F →+* PadicAlgCl p) : F →+* FwOf τ :=
  τ.codRestrict (FwOf τ) (fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)

@[simp] theorem embOf_apply (τ : F →+* PadicAlgCl p) (x : F) : ((embOf τ x : FwOf τ) : PadicAlgCl p) = τ x := rfl

end Local

structure HTGroup (p : ℕ) [Fact p.Prime] where

  F : Type
  [fieldF : Field F]
  [numF : NumberField F]
  [cmF : IsCMField F]

  Kq : Subfield F
  hKq : Module.finrank ℚ Kq = 2 ∧ ∀ τ : F →+* ℂ, ∃ x ∈ Kq, (τ x).im ≠ 0

  u : Kq →+* ℚ_[p]

  n : ℕ
  n_pos : 0 < n

  C : Type
  [ringC : Ring C]
  [algC : Algebra F C]
  [algQC : Algebra ℚ C]
  [towerC : IsScalarTower ℚ F C]
  [finC : FiniteDimensional F C]
  [centralC : Algebra.IsCentral F C]
  [simpleC : IsSimpleRing C]
  rankC : Module.finrank F C = n ^ 2

  star : C →+* Cᵐᵒᵖ
  star_star : ∀ x, (star (star x).unop).unop = x

  star_F : ∀ x : F, (star (algebraMap F C x)).unop = algebraMap F C (IsCMField.complexConj F x)

  psi : InfinitePlace F → (C →+* Matrix (Fin n) (Fin n) ℂ)
  psi_F : ∀ v (x : F), psi v (algebraMap F C x) = Matrix.scalar (Fin n) (v.embedding x)

  gram : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ
  gram_herm : ∀ v, (gram v).IsHermitian
  gram_det : ∀ v, (gram v).det ≠ 0
  psi_star : ∀ v x, psi v (star x).unop = (gram v)⁻¹ * (psi v x)ᴴ * gram v

  sig : ∀ v, (sigPosH (gram_herm v) = 1 ∧ sigNegH (gram_herm v) = n - 1) ∨
    (sigPosH (gram_herm v) = 0 ∧ sigNegH (gram_herm v) = n)

  m : ℕ

  emb : Fin m → (F →+* PadicAlgCl p)
  emb_over : ∀ i, LiesOver Kq u (emb i)
  emb_inj : ∀ i j (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
    ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p).comp (emb i) = emb j → i = j
  emb_all : ∀ τ : F →+* PadicAlgCl p, LiesOver Kq u τ →
    ∃ i, ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      τ = ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p).comp (emb i)

  rho : ∀ i : Fin m, C →+* Matrix (Fin n) (Fin n) (FwOf (emb i))
  rho_F : ∀ i (x : F), rho i (algebraMap F C x) = Matrix.scalar (Fin n) (embOf (emb i) x)

  iotaP : AlgebraicClosure ℚ →+* PadicAlgCl p

  iotaC : AlgebraicClosure ℚ →+* ℂ

attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
namespace HTGroup

variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

instance finQ : Module.Finite ℚ G.C := Module.Finite.trans G.F G.C

abbrev GQ : Type := UQpts G.star

abbrev W : Type := Fin G.m

abbrev GR : Type := UPts G.star ℝ

abbrev GAf : Type := UPts G.star (AfP p)

abbrev GQp : Type := UPts G.star ℚ_[p]

abbrev GQbar : Type := UPts G.star (AlgebraicClosure ℚ)

def toAf : G.GQ →* G.GAf := ubc (AfP p)

def toR : G.GQ →* G.GR := ubc ℝ

def sim : G.GQ →* ℚˣ := uSimQ

def a : ℕ := Fintype.card {v : InfinitePlace G.F // sigPosH (G.gram_herm v) = 1}

abbrev Fw (i : Fin G.m) : IntermediateField ℚ_[p] (PadicAlgCl p) := FwOf (G.emb i)

def embW (i : Fin G.m) : G.F →+* G.Fw i := embOf (G.emb i)

def liftW (i : Fin G.m) : ℚ_[p] ⊗[ℚ] G.F →ₐ[ℚ] G.Fw i :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℚ ℚ_[p] (G.Fw i)) (G.embW i).toRatAlgHom
    (fun _ _ => Commute.all _ _)

def locW (i : Fin G.m) : ℚ_[p] ⊗[ℚ] G.C →ₐ[ℚ_[p]] Matrix (Fin G.n) (Fin G.n) (G.Fw i) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] _) (G.rho i).toRatAlgHom (fun x _ => Algebra.commute_algebraMap_left x _)

def localization₂ : G.GQp →* ℚ_[p]ˣ × ((i : Fin G.m) → GL (Fin G.n) (G.Fw i)) :=
  MonoidHom.prod (uSimR ℚ_[p]) (Pi.monoidHom fun i =>
    (Units.map ((G.locW i : ℚ_[p] ⊗[ℚ] G.C →+* Matrix (Fin G.n) (Fin G.n) (G.Fw i)) :
        ℚ_[p] ⊗[ℚ] G.C →* Matrix (Fin G.n) (Fin G.n) (G.Fw i))).comp
      ((MonoidHom.fst _ _).comp (UPts G.star ℚ_[p]).subtype))

def toP : G.GQ →* ℚ_[p]ˣ × ((i : Fin G.m) → GL (Fin G.n) (G.Fw i)) := G.localization₂.comp (ubc ℚ_[p])

theorem toPadic_fst (g : G.GQ) : (((G.toP g).1 : ℚ_[p]ˣ) : ℚ_[p]) = ((G.sim g : ℚ) : ℚ_[p]) := by
  show ((((ubc ℚ_[p] g : UPts G.star ℚ_[p]) : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ).2 : ℚ_[p]ˣ) : ℚ_[p]) = _
  simp only [ubc, uMap_snd]
  rfl

theorem toPadic_snd (g : G.GQ) (w : G.W) :
    ((G.toP g).2 w : Matrix (Fin G.n) (Fin G.n) (G.Fw w)) = G.rho w (((g : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) := by
  change G.locW w ((1 : ℚ_[p]) ⊗ₜ (((g : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)) = _
  change (Algebra.ofId ℚ_[p] (Matrix (Fin G.n) (Fin G.n) (G.Fw w)) (1 : ℚ_[p])) *
    (G.rho w).toRatAlgHom (((g : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) = _
  rw [map_one, one_mul]
  rfl

def IsSS (γ : G.GQ) : Prop :=
  Module.End.IsSemisimple (LinearMap.mulLeft G.F (((γ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C))

def psiR (v : InfinitePlace G.F) : ℝ ⊗[ℚ] G.C →ₐ[ℝ] Matrix (Fin G.n) (Fin G.n) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ _) (G.psi v).toRatAlgHom (fun x _ => Algebra.commute_algebraMap_left x _)

def IsEllR (γ : G.GR) : Prop :=
  ∀ v : InfinitePlace G.F,
    Module.End.IsSemisimple (Matrix.toLin' (G.psiR v (((γ : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : (ℝ ⊗[ℚ] G.C)ˣ) : ℝ ⊗[ℚ] G.C))) ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' (G.psiR v (((γ : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).1 : (ℝ ⊗[ℚ] G.C)ˣ) : ℝ ⊗[ℚ] G.C))) μ →
      ‖μ‖ ^ 2 = (((γ : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ)

def StQ (γ γ' : G.GQ) : Prop := ∃ h : G.GQbar, h * ubc _ γ * h⁻¹ = ubc _ γ'

def StAf (γ₀ : G.GQ) (γ : G.GAf) : Prop :=
  ∀ v : AwayP p, ∃ h : UPts G.star (AlgebraicClosure (v.1.adicCompletion ℚ)),
    h * ubcMap (IsScalarTower.toAlgHom ℚ (v.1.adicCompletion ℚ) (AlgebraicClosure (v.1.adicCompletion ℚ)))
      (ubcMap (AfP.eval v) γ) * h⁻¹ = ubc _ γ₀

def MuIdx : Type := {s : G.F →+* AlgebraicClosure ℚ // LiesOver G.Kq G.u (G.iotaP.comp s)}

def placeOf (s : G.MuIdx) : Fin G.m := (G.emb_all _ s.2).choose

def mu0 : ℤ := 1

def mu (s : G.MuIdx) : Fin G.n → ℤ :=
  if sigPosH (G.gram_herm (InfinitePlace.mk (G.iotaC.comp s.1))) = 1 then Pi.single ⟨0, G.n_pos⟩ 1 else 0

structure Level (G : HTGroup p) where

  K : OpenSubgroup G.GAf
  compact : IsCompact (K : Set G.GAf)

end HTGroup

end GlobalTheory.LKTrip

#print axioms GlobalTheory.LKTrip.HTGroup.localization₂
#print axioms GlobalTheory.LKTrip.HTGroup.mu
