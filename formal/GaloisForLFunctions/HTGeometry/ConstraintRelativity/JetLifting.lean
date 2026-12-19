import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DoubleAlgebra

/-!
# Lifting a partially multiplicative map

A linear equivalence of the coefficient spaces which preserves one,
the final functional and the products through the horizon induces an
algebra isomorphism of the two laws. Multiplication of general ambient
coefficients need not be preserved.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {D' : Type*} [CommRing D'] [Algebra k D']
  {ℓ : Dual k D} {ℓ' : Dual k D'} {V : Submodule k D} {V' : Submodule k D'}
  {F : D ≃ₗ[k] D'}

/-- Exactly the products tested by the truncated law. -/
def Partial (V : Submodule k D) (V' : Submodule k D')
    (ℓ : Dual k D) (ℓ' : Dual k D') (d : ℕ) (F : D ≃ₗ[k] D') : Prop :=
  F 1 = 1 ∧ (∀ u, ℓ' (F u) = ℓ u) ∧ (∀ i < d, ∀ u, u ∈ V^i ↔ F u ∈ V'^i) ∧
    ∀ i j : ℕ, i < d → j < d → i+j ≤ d → ∀ u ∈ V^i, ∀ v ∈ V^j, F (u*v) = F u * F v

theorem Partial.symm (h : Partial V V' ℓ ℓ' d F) : Partial V' V ℓ' ℓ d F.symm := by
  refine ⟨F.symm_apply_eq.mpr h.1.symm,?_,?_,?_⟩
  · intro u
    rw [← h.2.1,LinearEquiv.apply_symm_apply]
  · intro i hi u
    rw [h.2.2.1 i hi,LinearEquiv.apply_symm_apply]
  · intro i j hi hj hij u hu v hv
    apply F.injective
    rw [h.2.2.2 i j hi hj hij,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    · rw [h.2.2.1 i hi,LinearEquiv.apply_symm_apply];exact hu
    · rw [h.2.2.1 j hj,LinearEquiv.apply_symm_apply];exact hv

theorem Partial.sends (h : Partial V V' ℓ ℓ' d F) (i : ℕ) (u : D) :
    u ∈ flag V ℓ d i ↔ F u ∈ flag V' ℓ' d i := by
  unfold flag
  split
  · exact h.2.2.1 _ (by omega) u
  · rw [LinearMap.mem_ker,LinearMap.mem_ker,h.2.1]

theorem unit_multiple (F : D ≃ₗ[k] D') (h1 : F 1 = 1) {u : D}
    (hu : u ∈ (1 : Submodule k D)) (v : D) : F (u*v) = F u * F v := by
  rw [Submodule.one_eq_span,Submodule.mem_span_singleton] at hu
  obtain ⟨a,rfl⟩ := hu
  rw [smul_mul_assoc,one_mul,map_smul,map_smul,h1,smul_mul_assoc,one_mul]

theorem Partial.product (h : Partial V V' ℓ ℓ' d F) (hd : 0 < d) (hij : i+j < 2*d+2)
    {u v : D} (hu : u ∈ flag V ℓ d i) (hv : v ∈ flag V ℓ d j) :
    F (u*v) = F u * F v := by
  by_cases hi : 2*d ≤ i
  · rw [flag_low V ℓ (by omega),show j/2 = 0 by omega,pow_zero] at hv
    rw [mul_comm u v,unit_multiple F h.1 hv,mul_comm]
  by_cases hj : 2*d ≤ j
  · rw [flag_low V ℓ (by omega),show i/2 = 0 by omega,pow_zero] at hu
    exact unit_multiple F h.1 hu v
  rw [flag_low V ℓ (by omega)] at hu hv
  exact h.2.2.2 _ _ (by omega) (by omega) (by omega) u hu v hv

def act (F : D ≃ₗ[k] D') (a : Jet D N) : Jet D' N :=
  assemble N fun i => F (row k N i a)

theorem act_row (F : D ≃ₗ[k] D') (hi : i < N) (a : Jet D N) :
    row k N i (act F a) = F (row k N i a) :=
  row_assemble k hi _

theorem act_inverse (F : D ≃ₗ[k] D') (a : Jet D N) : act F.symm (act F a) = a := by
  apply equal k
  intro i hi
  rw [act_row _ hi,act_row _ hi,LinearEquiv.symm_apply_apply]

def actLinear (F : D ≃ₗ[k] D') (N : ℕ) : Jet D N →ₗ[k] Jet D' N where
  toFun := act F
  map_add' a b := by
    apply equal k
    intro i hi
    rw [act_row _ hi,map_add,map_add,map_add,act_row _ hi,act_row _ hi]
  map_smul' c a := by
    apply equal k
    intro i hi
    rw [act_row _ hi,map_smul,map_smul,RingHom.id_apply,map_smul,act_row _ hi]

theorem act_one (F : D ≃ₗ[k] D') (h1 : F 1 = 1) (N : ℕ) : act F (1 : Jet D N) = 1 := by
  apply equal k
  intro i hi
  rw [act_row _ hi,← mon_unit N,← mon_unit N (D := D'),row_mon k hi,row_mon k hi]
  split
  · exact h1
  · exact map_zero F

variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ)
  (hV' : (1 : D') ∈ V') (hW' : V'^d ≤ LinearMap.ker ℓ')

theorem Partial.carries (h : Partial V V' ℓ ℓ' d F) (a : law hd hV hW) :
    act F a.val ∈ law hd hV' hW' := by
  intro i hi
  rw [act_row _ hi,← h.sends]
  exact member hd hV hW a i hi

theorem Partial.multiply (h : Partial V V' ℓ ℓ' d F)
    (a b : law hd hV hW) : act F (a.val*b.val) = act F a.val * act F b.val := by
  apply equal k
  intro i hi
  rw [act_row _ hi,row_mul k hi,map_sum,row_mul k hi]
  apply Finset.sum_congr rfl
  intro z hz
  have he := Finset.mem_antidiagonal.mp hz
  rw [act_row F (by omega : z.1 < 2*d+2),act_row F (by omega : z.2 < 2*d+2)]
  exact h.product hd (by omega) (member hd hV hW a _ (by omega)) (member hd hV hW b _ (by omega))

def lift (h : Partial V V' ℓ ℓ' d F) :
    law hd hV hW ≃ₐ[k] law hd hV' hW' := by
  let L : law hd hV hW ≃ₗ[k] law hd hV' hW' := {
    toFun := fun a => ⟨_,Partial.carries hd hV hW hV' hW' h a⟩
    invFun := fun b => ⟨_,Partial.carries hd hV' hW' hV hW h.symm b⟩
    left_inv := fun a => Subtype.ext (act_inverse F a.val)
    right_inv := fun b => Subtype.ext (act_inverse F.symm b.val)
    map_add' := fun a b => Subtype.ext (map_add (actLinear F _) a.val b.val)
    map_smul' := fun c a => Subtype.ext (map_smul (actLinear F _) c a.val) }
  exact AlgEquiv.ofLinearEquiv L (Subtype.ext (act_one F h.1 _))
    fun a b => Subtype.ext (Partial.multiply hd hV hW h a b)

end
end HTGeometry.ConstraintRelativity.Detector.Jets
