import Mathlib.Algebra.TrivSqZeroExt.Basic
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetReconstruction

/-!
# The trivial extension supplies a coefficient algebra for every source

Write D for E extended by its linear dual, with the square of the
dual zero. Evaluation at one pairs D nondegenerately and kills E.
Every unital subspace of every finite commutative algebra can therefore
be used in the filtration, without any restriction on its powers.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

/-- E extended by its dual with the usual bimodule structure. -/
def Double (k E : Type*) [Field k] [CommRing E] [Algebra k E] :=
  TrivSqZeroExt E (Dual k E)

namespace Double
variable {E : Type*} [CommRing E] [Algebra k E]
open MulOpposite

section
local instance leftAction : Module E (Dual k E) where
  smul a f := f.comp (LinearMap.mul k E a)
  one_smul f := by ext b;change f (1*b) = f b;rw [one_mul]
  mul_smul a b f := by ext x;change f (a*b*x) = f (b*(a*x));rw [mul_comm a b,mul_assoc]
  smul_zero a := by ext; rfl
  smul_add a f g := by ext; rfl
  add_smul a b f := by ext x;change f ((a+b)*x) = f (a*x) + f (b*x);rw [add_mul,map_add]
  zero_smul f := by ext x;change f (0*x) = 0;rw [zero_mul,map_zero]

local instance rightAction : Module Eᵐᵒᵖ (Dual k E) where
  smul a f := unop a • f
  one_smul f := one_smul E f
  mul_smul a b f := by
    change unop (a*b) • f = unop a • unop b • f
    rw [unop_mul,mul_comm,mul_smul]
  smul_zero a := smul_zero (unop a)
  smul_add a := smul_add (unop a)
  add_smul a b f := add_smul (unop a) (unop b) f
  zero_smul f := zero_smul E f

local instance central : IsCentralScalar E (Dual k E) := ⟨fun _ _ => rfl⟩

local instance commutes : SMulCommClass E Eᵐᵒᵖ (Dual k E) where
  smul_comm a b f := by
    change a • unop b • f = unop b • a • f
    rw [← mul_smul,← mul_smul,mul_comm]

local instance tower : IsScalarTower k E (Dual k E) where
  smul_assoc c a f := by
    ext x
    change f ((c • a)*x) = c • f (a*x)
    rw [smul_mul_assoc,map_smul]

local instance towerOp : IsScalarTower k Eᵐᵒᵖ (Dual k E) :=
  ⟨fun c a f => smul_assoc c (unop a) f⟩

instance ring : CommRing (Double k E) := inferInstanceAs (CommRing (TrivSqZeroExt E (Dual k E)))
instance algebra : Algebra k (Double k E) :=
  inferInstanceAs (Algebra k (TrivSqZeroExt E (Dual k E)))

def includeLeft (k E : Type*) [Field k] [CommRing E] [Algebra k E] : E →ₐ[k] Double k E :=
  TrivSqZeroExt.inlAlgHom k E (Dual k E)

theorem faithful (k E : Type*) [Field k] [CommRing E] [Algebra k E] :
    Function.Injective (includeLeft k E) := TrivSqZeroExt.inl_injective

def forget (k E : Type*) [Field k] [CommRing E] [Algebra k E] :
    Double k E ≃ₗ[k] E × Dual k E where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluate (k E : Type*) [Field k] [CommRing E] [Algebra k E] : Dual k (Double k E) where
  toFun x := (forget k E x).2 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation (a b : Double k E) :
    evaluate k E (a*b) = (forget k E b).2 (forget k E a).1 +
      (forget k E a).2 (forget k E b).1 := by
  change (TrivSqZeroExt.snd (a*b)) 1 = _
  change ((forget k E b).2 ((forget k E a).1 * 1) +
    (forget k E a).2 ((forget k E b).1 * 1)) = _
  rw [mul_one,mul_one]

theorem left (a : E) : forget k E (includeLeft k E a) = (a,0) := rfl

theorem vanishes (k E : Type*) [Field k] [CommRing E] [Algebra k E]
    (a : E) : evaluate k E (includeLeft k E a) = 0 := rfl
end

instance finite [FiniteDimensional k E] : FiniteDimensional k (Double k E) :=
  (forget k E).symm.finiteDimensional

instance nontrivial [Nontrivial E] : Nontrivial (Double k E) :=
  (faithful k E).nontrivial

theorem size (k E : Type*) [Field k] [CommRing E] [Algebra k E] [FiniteDimensional k E] :
    finrank k (Double k E) = 2 * finrank k E := by
  rw [(forget k E).finrank_eq,Module.finrank_prod,Subspace.dual_finrank_eq,two_mul]

theorem pairing (k E : Type*) [Field k] [CommRing E] [Algebra k E] : Pairs (evaluate k E) := by
  intro a ha
  by_contra! h
  apply ha
  apply (forget k E).injective
  rw [map_zero]
  have ht (u : E × Dual k E) : u.2 (forget k E a).1 + (forget k E a).2 u.1 = 0 := by
    have he := h ((forget k E).symm u)
    rwa [evaluation,LinearEquiv.apply_symm_apply] at he
  apply Prod.ext
  · exact (Module.forall_dual_apply_eq_zero_iff k (forget k E a).1).mp fun f => by
      simpa only [map_zero,add_zero] using ht (0,f)
  · ext x
    change (forget k E a).2 x = 0
    simpa only [LinearMap.zero_apply,zero_add] using ht (x,0)

theorem normalized (k E : Type*) [Field k] [CommRing E] [Algebra k E] [Nontrivial E] :
    ∃ p, evaluate k E p = 1 := by
  obtain ⟨b,hb⟩ := pairing k E 1 one_ne_zero
  rw [one_mul] at hb
  exact ⟨(evaluate k E b)⁻¹ • b,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hb]⟩

variable {F : Type*} [CommRing F] [Algebra k F]

/-- Transport vectors and covectors in opposite directions. -/
def move (e : E ≃ₗ[k] F) : Double k E ≃ₗ[k] Double k F :=
  (forget k E).trans ((e.prodCongr e.symm.dualMap).trans (forget k F).symm)

theorem move_left (e : E ≃ₗ[k] F) (a : E) :
    move e (includeLeft k E a) = includeLeft k F (e a) := by
  apply (forget k F).injective
  rw [move,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    left,left,LinearEquiv.prodCongr_apply,map_zero]

theorem move_eval (e : E ≃ₗ[k] F) (he : e 1 = 1) (a : Double k E) :
    evaluate k F (move e a) = evaluate k E a := by
  change (forget k F (move e a)).2 1 = (forget k E a).2 1
  rw [move,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.prodCongr_apply]
  change e.symm.dualMap (forget k E a).2 1 = _
  rw [LinearEquiv.dualMap_apply,show e.symm 1 = 1 from (e.symm_apply_eq.mpr he.symm)]
end Double

end
end HTGeometry.ConstraintRelativity.Detector.Jets
