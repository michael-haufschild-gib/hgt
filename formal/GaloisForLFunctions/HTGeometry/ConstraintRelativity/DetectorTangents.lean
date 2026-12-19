import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorAlgebra

/-!
# Tangent directions inside the detector

Let v span an eigenline with character ε. Given a separating scalar
output z normalized on v, the states on which every operator acts by
ε modulo this line are considered modulo v itself. Use z = 0 as a
section. Their full records are precisely the point derivations at ε
vanishing on the kernel of the action. This applies to every minimum
detector for a marked eigenvector.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
variable {A : Subalgebra k B} {δ : B} {ρ : R →ₐ[k] End k M} {z : Dual k M}

variable {ε : R →ₐ[k] k} {v u : M} {d : Dual k R}

/-- The tangent space at the specified character. -/
def tangent (ε : R →ₐ[k] k) : Submodule k (Dual k R) where
  carrier := {d | ∀ a b, d (a*b) = ε a * d b + ε b * d a}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a b
    simp only [LinearMap.add_apply,hf a b,hg a b,mul_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    intro c f hf a b
    simp only [LinearMap.smul_apply,smul_eq_mul,hf a b,mul_add]
    rw [mul_left_comm c,mul_left_comm c (ε b)]

theorem at_one (hd : d ∈ tangent ε) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul,map_one ε,one_mul] at h
  exact add_left_cancel ((add_zero _).trans h).symm

/-- States defined solely by the operators, output and marked line. -/
def directions (ρ : R →ₐ[k] End k M) (ε : R →ₐ[k] k) (v : M) (z : Dual k M) :
    Submodule k M where
  carrier := {u | z u = 0 ∧ ∀ a, ∃ c : k, ρ a u = ε a • u + c • v}
  zero_mem' := ⟨map_zero _,fun a => ⟨0,by rw [map_zero,smul_zero,zero_smul,add_zero]⟩⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    refine ⟨by rw [map_add,hx,hy,add_zero],fun a => ?_⟩
    obtain ⟨c,hc⟩ := fx a
    obtain ⟨d,hd⟩ := fy a
    exact ⟨c+d,by rw [map_add,hc,hd,smul_add,add_smul,add_add_add_comm]⟩
  smul_mem' := by
    rintro c x ⟨hx,fx⟩
    refine ⟨by rw [map_smul,hx,smul_zero],fun a => ?_⟩
    obtain ⟨d,hd⟩ := fx a
    exact ⟨c*d,by rw [map_smul,hd,smul_add,smul_comm c (ε a),mul_smul]⟩

theorem coefficient (hu : u ∈ directions ρ ε v z) (hz : z v = 1) (a : R) :
    ρ a u = ε a • u + record ρ z u a • v := by
  obtain ⟨c,hc⟩ := hu.2 a
  rw [record_apply,hc,map_add,map_smul,map_smul,hu.1,hz,smul_zero,zero_add,smul_eq_mul,mul_one]

theorem record_tangent (hu : u ∈ directions ρ ε v z)
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) : record ρ z u ∈ tangent ε := by
  intro a b
  rw [← translate,coefficient hu hz,map_add,map_smul,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,record_apply ρ z v,
    hv,map_smul,hz]
  simp only [smul_eq_mul,mul_one]
  rw [mul_comm (record ρ z u b),add_comm]

theorem directions_iff (hi : Function.Injective (record ρ z))
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) :
    u ∈ directions ρ ε v z ↔ record ρ z u ∈ tangent ε := by
  refine ⟨fun hu => record_tangent hu hv hz,fun hd => ⟨?_,fun a => ⟨record ρ z u a,?_⟩⟩⟩
  · simpa only [record_apply,map_one,Module.End.one_apply] using at_one hd
  · apply hi
    ext b
    rw [translate,hd,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,record_apply ρ z v,hv,map_smul,hz]
    simp only [smul_eq_mul,mul_one]
    rw [mul_comm (record ρ z u a) (ε b),add_comm]

/-- Which tangent vectors are read off in one experiment, even when
the action forgets part of the input algebra. -/
theorem visible [FiniteDimensional k M] (hi : Function.Injective (record ρ z))
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) :
    Submodule.map (record ρ z) (directions ρ ε v z) =
      tangent ε ⊓ (LinearMap.ker ρ.toLinearMap).dualAnnihilator := by
  rw [← range hi]
  ext d
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨record_tangent hu hv hz,_,rfl⟩
  · rintro ⟨hd,u,rfl⟩
    exact ⟨u,(directions_iff hi hv hz).mpr hd,rfl⟩

/-- In the faithful case each tangent vector comes from a unique state. -/
def identify [FiniteDimensional k M] (hi : Function.Injective (record ρ z))
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) (hf : Function.Injective ρ) :
    directions ρ ε v z ≃ₗ[k] tangent ε := by
  let f := (record ρ z).comp (directions ρ ε v z).subtype
  have h : Function.Injective f := hi.comp (Submodule.subtype_injective _)
  have he : LinearMap.range f = tangent ε := by
    rw [show f = (record ρ z).comp (directions ρ ε v z).subtype from rfl,LinearMap.range_comp,
      Submodule.range_subtype,visible hi hv hz]
    apply inf_eq_left.mpr
    intro d _
    rw [Submodule.mem_dualAnnihilator]
    intro a ha
    have ea : a = 0 := hf ((LinearMap.mem_ker.mp ha).trans (map_zero ρ).symm)
    rw [ea,map_zero]
  exact (LinearEquiv.ofInjective f h).trans (LinearEquiv.ofEq _ _ he)

theorem identify_apply [FiniteDimensional k M] (hi : Function.Injective (record ρ z))
    (hv : ∀ a, ρ a v = ε a • v) (hz : z v = 1) (hf : Function.Injective ρ)
    (x : directions ρ ε v z) (a : R) :
    (identify hi hv hz hf x).val a = z (ρ a x.val) := rfl

/-- A change of output changes only the representative along the marked
line. In particular the tangent vector is independent of this auxiliary
choice. -/
theorem renormalize {z' : Dual k M} (hv : ∀ a, ρ a v = ε a • v)
    (hz : z v = 1) (hz' : z' v = 1) (hu : u ∈ directions ρ ε v z) :
    u - z' u • v ∈ directions ρ ε v z' ∧
      record ρ z' (u - z' u • v) = record ρ z u := by
  have h (a) : ρ a (u - z' u • v) =
      ε a • (u - z' u • v) + record ρ z u a • v := by
    rw [map_sub,map_smul,hv,coefficient hu hz,smul_sub,smul_comm (z' u),add_sub_right_comm]
  have he : z' (u - z' u • v) = 0 := by
    rw [map_sub,map_smul,hz',smul_eq_mul,mul_one,sub_self]
  refine ⟨⟨he,fun a => ⟨_,h a⟩⟩,?_⟩
  ext a
  rw [record_apply,h,map_add,map_smul,map_smul,he,hz',smul_zero,zero_add,smul_eq_mul,mul_one]

end
end HTGeometry.ConstraintRelativity.Detector
