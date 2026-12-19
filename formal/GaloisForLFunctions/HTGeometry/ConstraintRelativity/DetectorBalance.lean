import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorReduction

/-!
# How much of the increase in detector size consists of deformations?

Let m be the kernel of a character ε. On passing from xA to A, where
x is in m and annihilates no element outside m, the increase has two
parts. The first is the dimension of the point derivations. The second
is the dimension of m²/xm. They can also be measured in a detector by
testing one operator x versus all the operators of the algebra.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
variable {A : Subalgebra k B} {δ : B} {ρ : R →ₐ[k] End k M} {z : Dual k M}

variable {ε : R →ₐ[k] k} {x : R} {v u : M}

abbrev ideal (ε : R →ₐ[k] k) := LinearMap.ker ε.toLinearMap

def square (ε : R →ₐ[k] k) : Submodule k R :=
  Submodule.span k {y | ∃ a b, ε a = 0 ∧ ε b = 0 ∧ y = a*b}

def principal (ε : R →ₐ[k] k) (x : R) : Submodule k R :=
  (ideal ε).map (LinearMap.mul k R x)

/-- The part of the products remaining after using the common parameter. -/
abbrev Residual (ε : R →ₐ[k] k) (x : R) :=
  square ε ⧸ (principal ε x).submoduleOf (square ε)

theorem principal_le (hx : ε x = 0) : principal ε x ≤ square ε := by
  rintro _ ⟨y,hy,rfl⟩
  exact Submodule.subset_span ⟨x,y,hx,hy,rfl⟩

theorem square_le (ε : R →ₐ[k] k) : square ε ≤ ideal ε := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,ha,_,rfl⟩
  change ε (a*b) = 0
  rw [map_mul,ha,zero_mul]

def constants (P : Submodule k R) : Submodule k R := P ⊔ Submodule.span k {1}

theorem vanishes {d : Dual k R} {P : Submodule k R} :
    d ∈ (constants P).dualAnnihilator ↔ d 1 = 0 ∧ P ≤ LinearMap.ker d := by
  have he : d ∈ (constants P).dualAnnihilator ↔ constants P ≤ LinearMap.ker d := by
    rw [Submodule.mem_dualAnnihilator]
    exact Iff.rfl
  rw [he,constants,sup_le_iff,Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,and_comm]

theorem tangent_eq (ε : R →ₐ[k] k) :
    tangent ε = (constants (square ε)).dualAnnihilator := by
  ext d
  rw [vanishes]
  constructor
  · intro hd
    refine ⟨at_one hd,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨a,b,ha,hb,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,hd a b,ha,hb,zero_mul,zero_mul,add_zero]
  · rintro ⟨h1,hp⟩ a b
    have hn (y : R) : ε (y - ε y • (1 : R)) = 0 := by
      rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
    have e := LinearMap.mem_ker.mp (hp (Submodule.subset_span
      ⟨_,_,hn a,hn b,rfl⟩))
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      map_sub,map_smul,h1,mul_zero,sub_zero,smul_eq_mul] at e
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)).trans (add_comm _ _)

variable [FiniteDimensional k R]

theorem constant_size {P : Submodule k R} (h : P ≤ ideal ε) :
    1 + finrank k P = finrank k (constants P) := by
  let U := constants P
  let f := ε.toLinearMap.domRestrict U
  have hs : Function.Surjective f := by
    intro c
    refine ⟨⟨c • (1 : R),Submodule.mem_sup_right
      (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)⟩,?_⟩
    change ε (c • 1) = c
    rw [map_smul,map_one,smul_eq_mul,mul_one]
  have he : LinearMap.ker f = P.submoduleOf U := by
    ext y
    constructor
    · intro hy
      change ε y.val = 0 at hy
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp y.property
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [← e,map_add,map_smul,map_one,show ε a = 0 from h ha,
        zero_add,smul_eq_mul,mul_one] at hy
      rw [hy,zero_smul,add_zero] at e
      change y.val ∈ P
      rwa [← e]
    · exact fun hy => h hy
  have hu : P ≤ U := le_sup_left
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,he,
    (Submodule.submoduleOfEquivOfLe hu).finrank_eq] at hd
  exact hd

theorem ann_size {P : Submodule k R} (h : P ≤ ideal ε) :
    finrank k (constants P).dualAnnihilator + (1 + finrank k P) = finrank k R := by
  rw [← (constants P).dualQuotEquivDualAnnihilator.finrank_eq,Subspace.dual_finrank_eq,
    constant_size h]
  exact (constants P).finrank_quotient_add_finrank

theorem rank_mul (hk : LinearMap.ker (LinearMap.mul k R x) ≤ ideal ε) :
    finrank k (LinearMap.range (LinearMap.mul k R x)) = 1 + finrank k (principal ε x) := by
  let f := LinearMap.mul k R x
  have he := (f.domRestrict (ideal ε)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at he
  change finrank k (principal ε x) + finrank k ((LinearMap.ker f).submoduleOf (ideal ε)) =
    finrank k (ideal ε) at he
  rw [(Submodule.submoduleOfEquivOfLe hk).finrank_eq] at he
  have hs : Function.Surjective ε.toLinearMap := by
    intro c
    exact ⟨c • 1,by rw [AlgHom.toLinearMap_apply,map_smul,map_one,smul_eq_mul,mul_one]⟩
  have hd := ε.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self] at hd
  have hm := f.finrank_range_add_finrank_ker
  change 1 + finrank k (ideal ε) = _ at hd
  change finrank k (LinearMap.range f) = _
  change _ + finrank k (LinearMap.ker f) = _ at he
  omega

theorem residual_size (hx : ε x = 0) :
    finrank k (Residual ε x) + finrank k (principal ε x) = finrank k (square ε) := by
  have h := ((principal ε x).submoduleOf (square ε)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (principal_le hx)).finrank_eq] at h
  exact h

theorem balance (hx : ε x = 0) (hk : LinearMap.ker (LinearMap.mul k R x) ≤ ideal ε) :
    finrank k R = finrank k (LinearMap.range (LinearMap.mul k R x)) +
      finrank k (tangent ε) + finrank k (Residual ε x) := by
  rw [rank_mul hk,tangent_eq]
  have h := ann_size (square_le ε)
  have e := residual_size hx
  omega

/-- Testing the same state equation against only one multiplier x. -/
def single (ρ : R →ₐ[k] End k M) (ε : R →ₐ[k] k) (x : R) (z : Dual k M) :=
  (constants (principal ε x)).dualAnnihilator.comap (record ρ z)

omit [FiniteDimensional k R] in
theorem single_iff (hi : Function.Injective (record ρ z))
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) :
    u ∈ single ρ ε x z ↔ z u = 0 ∧ ∃ c : k, ρ x u = c • v := by
  rw [single,Submodule.mem_comap,vanishes,record_apply,map_one,Module.End.one_apply]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hf
    refine ⟨record ρ z u x,hi ?_⟩
    ext a
    have ha : ε (a - ε a • (1 : R)) = 0 := by
      rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
    have h := LinearMap.mem_ker.mp (hf (show x * (a - ε a • 1) ∈ principal ε x from
      ⟨_,ha,rfl⟩))
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,sub_eq_zero] at h
    rw [translate,mul_comm a,h,map_smul,LinearMap.smul_apply,record_apply ρ z v,hv,
      map_smul,hz,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
  · rintro ⟨c,hc⟩ _ ⟨a,ha,rfl⟩
    change record ρ z u (x*a) = 0
    rw [mul_comm,← translate,hc,map_smul,LinearMap.smul_apply,record_apply,hv,
      show ε a = 0 from ha,zero_smul,map_zero,smul_zero]

omit [FiniteDimensional k R] in
theorem joint_le_single (hx : ε x = 0) (hv : ∀ a, ρ a v = ε a • v)
    (hz : z v = 1) : directions ρ ε v z ≤ single ρ ε x z := by
  intro u hu
  have he := record_tangent hu hv hz
  rw [tangent_eq,vanishes] at he
  rw [single,Submodule.mem_comap,vanishes]
  exact ⟨he.1,(principal_le hx).trans he.2⟩

variable [FiniteDimensional k M]

theorem single_size (hi : Function.Injective (record ρ z)) (hm : finrank k M = finrank k R)
    (hx : ε x = 0) (hk : LinearMap.ker (LinearMap.mul k R x) ≤ ideal ε) :
    finrank k (single ρ ε x z) + finrank k (LinearMap.range (ρ x)) = finrank k M := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hm.trans (Subspace.dual_finrank_eq (K := k) (V := R)).symm)).mp hi
  have h : LinearMap.range ((record ρ z).comp (single ρ ε x z).subtype) =
      (constants (principal ε x)).dualAnnihilator := by
    ext f
    constructor
    · rintro ⟨w,rfl⟩
      exact w.property
    · intro hh
      obtain ⟨u,rfl⟩ := hs f
      exact ⟨⟨u,hh⟩,rfl⟩
  have he := LinearMap.finrank_range_of_inj
    (show Function.Injective ((record ρ z).comp (single ρ ε x z).subtype) from
      hi.comp (Submodule.subtype_injective _))
  rw [← he,h,rank_operator hi hm,rank_mul hk,hm]
  exact ann_size ((principal_le hx).trans (square_le ε))

theorem excess (hi : Function.Injective (record ρ z)) (hm : finrank k M = finrank k R)
    (hx : ε x = 0) (hk : LinearMap.ker (LinearMap.mul k R x) ≤ ideal ε)
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) :
    finrank k (single ρ ε x z) =
      finrank k (directions ρ ε v z) + finrank k (Residual ε x) := by
  have h := single_size hi hm hx hk
  rw [rank_operator hi hm,hm] at h
  rw [(identify hi hv hz (faithful hi hm.symm)).finrank_eq]
  have he := balance hx hk
  omega

end
end HTGeometry.ConstraintRelativity.Detector
