import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnSegre
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Lines on the cone of simple tensors

For two nonzero rank-one tensors, one sum on the cone is equivalent
to every linear combination lying on it. This happens precisely when
one of the two projective factors agrees. This test uses no coordinates
of a preferred basis of the cone.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective

open GaloisForLFunctions.HTGeometry

abbrev Ray (I : Type*) := Projectivization ℂ (I → ℂ)

variable {I J : Type*} {u a : I → ℂ} {v b : J → ℂ}

def Simple (M : Matrix I J ℂ) : Prop :=
  ∃ a b, M = criticalHorizonSegreTensor a b

theorem same_line (hu : u ≠ 0) (ha : a ≠ 0)
    (h : ∀ i k, u i * a k - a i * u k = 0) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ a ha := by
  obtain ⟨k,g⟩ := Function.ne_iff.mp ha
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨u k / a k,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff g,mul_comm (u k)]
  exact (sub_eq_zero.mp (h i k)).symm

theorem sum_minor (u a : I → ℂ) (v b : J → ℂ) (i k : I) (j l : J) :
    let M := criticalHorizonSegreTensor u v + criticalHorizonSegreTensor a b
    M i j * M k l - M i l * M k j =
    (u i * a k - a i * u k) * (v j * b l - b j * v l) := by
  simp only [Matrix.add_apply,criticalHorizonSegreTensor]
  ring

theorem factor_agreement (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : Simple (criticalHorizonSegreTensor u v + criticalHorizonSegreTensor a b)) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ a ha ∨
      Projectivization.mk ℂ v hv = Projectivization.mk ℂ b hb := by
  obtain ⟨x,y,e⟩ := p
  by_cases all : ∀ i k, u i * a k - a i * u k = 0
  · exact .inl (same_line hu ha all)
  push Not at all
  obtain ⟨i,k,n⟩ := all
  right
  apply same_line
  intro j l
  have w := sum_minor u a v b i k j l
  dsimp only at w
  rw [e,criticalHorizonSegreTensor_twoByTwoMinor_eq_zero] at w
  exact (mul_eq_zero.mp w.symm).resolve_left n

theorem combination (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : Projectivization.mk ℂ u hu = Projectivization.mk ℂ a ha ∨
      Projectivization.mk ℂ v hv = Projectivization.mk ℂ b hb) (α β : ℂ) :
    Simple (α • criticalHorizonSegreTensor u v + β • criticalHorizonSegreTensor a b) := by
  rcases p with p|p
  · obtain ⟨r,e⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp p
    refine ⟨a,(α*r) • v + β • b,?_⟩
    ext i j
    simp only [← e,Matrix.add_apply,Matrix.smul_apply,criticalHorizonSegreTensor,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  · obtain ⟨r,e⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp p
    refine ⟨(α*r) • u + β • a,b,?_⟩
    ext i j
    simp only [← e,Matrix.add_apply,Matrix.smul_apply,criticalHorizonSegreTensor,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring

theorem line_iff (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Simple (criticalHorizonSegreTensor u v + criticalHorizonSegreTensor a b) ↔
    ∀ α β : ℂ,
      Simple (α • criticalHorizonSegreTensor u v + β • criticalHorizonSegreTensor a b) := by
  refine ⟨fun p => combination hu hv ha hb (factor_agreement hu hv ha hb p),?_⟩
  intro h
  simpa only [one_smul] using h 1 1

theorem same_factors (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ℂ} (e : criticalHorizonSegreTensor u v = r • criticalHorizonSegreTensor a b) :
    Projectivization.mk ℂ u hu = Projectivization.mk ℂ a ha ∧
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ b hb := by
  obtain ⟨α,β,_,_,_,l,k⟩ := criticalHorizonSegreTensor_rigidity hu hv e
  rw [Projectivization.mk_eq_mk_iff',Projectivization.mk_eq_mk_iff']
  exact ⟨⟨α,(funext l).symm⟩,⟨β,(funext k).symm⟩⟩

#print axioms factor_agreement
#print axioms combination
#print axioms line_iff
#print axioms same_factors

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective
