import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A surviving Boolean square detects every affine longitudinal response -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]

private theorem avoid_translates {J : Type*} [Fintype J] [Fintype V] (e : J→Equiv.Perm V)
    (T : Finset V) (h : Fintype.card J*T.card<Fintype.card V) : ∃ x, ∀ j, e j x∉T := by
  classical
  let B := univ.biUnion (fun j => T.map (e j).symm.toEmbedding)
  have hb : B.card≤Fintype.card J*T.card :=
    card_biUnion_le.trans (by simp only [card_map,sum_const,card_univ,nsmul_eq_mul,le_rfl])
  have hex : ∃ x, x∉B := by
    by_contra! hcov
    have he : B=univ := eq_univ_of_forall hcov
    rw [he,card_univ] at hb
    exact h.not_ge hb
  obtain ⟨x,hx⟩ := hex
  refine ⟨x,fun j hj => hx (mem_biUnion.mpr ⟨j,mem_univ _,?_⟩)⟩
  exact mem_map.mpr ⟨e j x,hj,(e j).symm_apply_apply x⟩

/-- Toggle a single physical bit. -/
def flip (i : I) : Equiv.Perm (I→Bool) where
  toFun x k := if k=i then !(x k) else x k
  invFun x k := if k=i then !(x k) else x k
  left_inv x := by funext k; by_cases h : k=i <;> simp [h]
  right_inv x := by funext k; by_cases h : k=i <;> simp [h]

private def bit {F : Type*} [Zero F] [One F] (b : Bool) : F := if b then 1 else 0

private theorem linear_flip {F : Type*} [Field F] (u : I→F) (i : I) (x : I→Bool) :
    (∑ k, bit (x k)*u k)-(∑ k, bit (flip i x k)*u k)=
      (bit (x i)-bit (!(x i)))*u i := by
  rw [←sum_sub_distrib,sum_eq_single i]
  · simp [flip,sub_mul]
  · intro k _ hk
    simp [flip,hk]
  · intro hi
    exact (hi (mem_univ i)).elim

/-- Delete fewer than one quarter of the configurations. If the energy
has a nonzero mixed difference on every square for one fixed pair,
the onsite readings on the surviving configurations are independent
even modulo an affine function of that energy. -/
theorem quarter_affine_kernel {F : Type*} [Field F] (E : (I→Bool)→F) (i j : I) (hij : i≠j)
    (hmix : ∀ x, E x-E (flip i x)-(E (flip j x)-E (flip i (flip j x)))≠0)
    (T : Finset (I→Bool)) (hT : 4*T.card<Fintype.card (I→Bool))
    (b d : F) (u : I→F)
    (h : ∀ x∉T, b+d*E x+(∑ k, (if x k then (1:F) else 0)*u k)=0) :
    d=0 ∧ (∀ k, u k=0) ∧ b=0 := by
  classical
  let e (a : Bool×Bool) : Equiv.Perm (I→Bool) :=
    (if a.2 then flip j else Equiv.refl _).trans (if a.1 then flip i else Equiv.refl _)
  obtain ⟨x,hx⟩ := avoid_translates e T (by simpa only [Fintype.card_prod,Fintype.card_bool] using hT)
  have h₀ : x∉T := hx (false,false)
  have h₁ : flip i x∉T := hx (true,false)
  have h₂ : flip j x∉T := hx (false,true)
  have h₃ : flip i (flip j x)∉T := hx (true,true)
  let L (x : I→Bool) := ∑ k, bit (x k)*u k
  have he (z : I→Bool) (hz : z∉T) : b+d*E z+L z=0 := h z hz
  have hlin : L x-L (flip i x)=L (flip j x)-L (flip i (flip j x)) := by
    rw [show L x-L (flip i x)=_ from linear_flip u i x,
      show L (flip j x)-L (flip i (flip j x))=_ from linear_flip u i (flip j x)]
    simp [flip,hij]
  have hd : d=0 := (mul_eq_zero.mp (show d*(E x-E (flip i x)-(E (flip j x)-E (flip i (flip j x))))=0 by
    linear_combination he x h₀ - he (flip i x) h₁ - he (flip j x) h₂ + he (flip i (flip j x)) h₃ - hlin)).resolve_right (hmix x)
  have hu (k : I) : u k=0 := by
    let a (v : Bool) : Equiv.Perm (I→Bool) := if v then flip k else Equiv.refl _
    obtain ⟨z,hz⟩ := avoid_translates a T (by rw [Fintype.card_bool]; omega)
    have h₄ := he z (hz false)
    have h₅ := he (flip k z) (hz true)
    have hz' : L z-L (flip k z)=0 := by rw [hd] at h₄ h₅; linear_combination h₄-h₅
    rw [show L z-L (flip k z)=_ from linear_flip u k z] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (by cases hbit : z k <;> simp [bit])
  refine ⟨hd,hu,?_⟩
  simpa only [hd,L,hu,mul_zero,sum_const_zero,zero_mul,add_zero] using he x h₀

#print axioms quarter_affine_kernel
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
