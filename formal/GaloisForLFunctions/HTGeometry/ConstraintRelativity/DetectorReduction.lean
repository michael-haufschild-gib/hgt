import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorReconstruction

/-!
# Passing from a new detector to the previous one

Let Y = A + kδ be the coarser algebra, x a parameter in A taking
the old marked datum b to δ and killing δ. Suppose every vector killed
by x is in Y, and each nonzero ambient ideal contains xa+cδ with a
in A and c nonzero. Then the exact old cost is the dimension of xA.
Every smallest detector q for the new datum, when the new cost is full,
gives a smallest old detector by precomposition with multiplication by x.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
variable {A : Subalgebra k B} {δ : B} {ρ : R →ₐ[k] End k M} {z : Dual k M}

/-- Postcomposing with an injection preserves the dimension of the image. -/
theorem rank_post {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : M →ₗ[k] V) {g : V →ₗ[k] W} (hg : Function.Injective g) :
    finrank k (LinearMap.range (g.comp f)) = finrank k (LinearMap.range f) := by
  have e := LinearMap.finrank_range_of_inj
    (show Function.Injective (g.comp (LinearMap.range f).subtype) from
      hg.comp (Submodule.subtype_injective _))
  rw [LinearMap.range_comp,Submodule.range_subtype] at e
  rw [LinearMap.range_comp,e]

/-- The action of a multiplier on a detector with full separating
records has the same rank as multiplication on its algebra. -/
theorem rank_operator [FiniteDimensional k M] [FiniteDimensional k R]
    (hi : Function.Injective (record ρ z)) (hm : finrank k M = finrank k R) (x : R) :
    finrank k (LinearMap.range (ρ x)) = finrank k (LinearMap.range (LinearMap.mul k R x)) := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hm.trans (Subspace.dual_finrank_eq (K := k) (V := R)).symm)).mp hi
  have he : (record ρ z).comp (ρ x) = (LinearMap.mul k R x).dualMap.comp (record ρ z) := by
    ext v a
    rw [LinearMap.comp_apply,translate,LinearMap.comp_apply,LinearMap.dualMap_apply,
      LinearMap.mul_apply',mul_comm]
  rw [← rank_post (ρ x) hi,he,LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,
    Submodule.map_top,LinearMap.finrank_range_dualMap_eq_finrank_range]

variable {Y : Subalgebra k B} {x : A} {b : B}

/-- The old law may also be constructed from A and its discarded line. -/
def coarse (hn : δ*δ = 0) {ε : A →ₐ[k] k} (he : ∀ a : A, a.val*δ = ε a • δ) :
    Subalgebra k B where
  __ := layer A δ
  mul_mem' := by
    intro u v hu hv
    obtain ⟨a,c,rfl⟩ := in_layer.mp hu
    obtain ⟨b,d,rfl⟩ := in_layer.mp hv
    exact in_layer.mpr ⟨_,_,point_mul hn he a b c d⟩
  algebraMap_mem' c := Submodule.mem_sup_left (A.algebraMap_mem c)

theorem earlier_mul (hY : Y.toSubmodule = layer A δ) (hx : x.val*δ = 0)
    (y : Y) : ∃ a : A, x.val*y.val = (x*a).val := by
  have hy : y.val ∈ layer A δ := hY ▸ (show y.val ∈ Y.toSubmodule from y.property)
  obtain ⟨a,c,ha⟩ := in_layer.mp hy
  exact ⟨a,by rw [← ha,point,mul_add,mul_smul_comm,hx,smul_zero,add_zero];rfl⟩

theorem rank_previous (hY : Y.toSubmodule = layer A δ) (hx : x.val*δ = 0) :
    LinearMap.range ((LinearMap.mul k B x.val).comp Y.val.toLinearMap) =
      LinearMap.range (A.val.toLinearMap.comp (LinearMap.mul k A x)) := by
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨a,ha⟩ := earlier_mul hY hx w
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,rfl⟩
    have ha : a.val ∈ Y.toSubmodule := by rw [hY]; exact Submodule.mem_sup_left a.property
    exact ⟨⟨a,ha⟩,rfl⟩

/-- If a right ideal retains the earlier discrepancy, multiplication by
the parameter must kill the entire ideal. -/
theorem forced_cut (hY : Y.toSubmodule = layer A δ) (hb : x.val*b = δ)
    (hk : ∀ u : B, x.val*u = 0 → u ∈ Y)
    (hl : ∀ J : Submodule k B, RightIdeal J → J ≠ ⊥ →
      ∃ a : A, ∃ c : k, c ≠ 0 ∧ point δ (x*a) c ∈ J)
    {I : Submodule k B} (hi : RightIdeal I) (hn : b ∉ Y.toSubmodule ⊔ I) :
    I ≤ LinearMap.ker (LinearMap.mul k B x.val) := by
  let J := I.map (LinearMap.mul k B x.val)
  have hj : RightIdeal J := by
    rintro _ ⟨y,hy,rfl⟩ z
    exact ⟨y*z,hi y hy z,(mul_assoc x.val y z).symm⟩
  have hz : J = ⊥ := by
    by_contra hne
    obtain ⟨a,c,hc,u,hu,he⟩ := hl J hj hne
    change x.val*u = (x*a).val + c • δ at he
    have hm : u - (a.val + c • b) ∈ Y := by
      apply hk
      rw [mul_sub,mul_add,mul_smul_comm,hb,he,Subalgebra.coe_mul,sub_self]
    have ha : a.val ∈ Y.toSubmodule := by rw [hY]; exact Submodule.mem_sup_left a.property
    let Q := Y.toSubmodule ⊔ I
    have hh : u - (a.val + c • b) ∈ Q := Submodule.mem_sup_left hm
    have hg : a.val + c • b ∈ Q := by
      simpa only [sub_sub_cancel] using Q.sub_mem (Submodule.mem_sup_right hu) hh
    have h : c • b ∈ Q := by
      simpa only [add_sub_cancel_left] using Q.sub_mem hg (Submodule.mem_sup_left ha)
    exact hn (by simpa only [inv_smul_smul₀ hc] using Q.smul_mem c⁻¹ h)
  intro y hy
  exact (Submodule.eq_bot_iff _).mp hz _ ⟨y,hy,rfl⟩

/-- The old minimum, with no detector supplied in advance. -/
theorem earlier [FiniteDimensional k A] (hδ : δ ∉ A)
    (hY : Y.toSubmodule = layer A δ) (hx : x.val*δ = 0) (hb : x.val*b = δ)
    (hk : ∀ u : B, x.val*u = 0 → u ∈ Y)
    (hl : ∀ J : Submodule k B, RightIdeal J → J ≠ ⊥ →
      ∃ a : A, ∃ c : k, c ≠ 0 ∧ point δ (x*a) c ∈ J) (n : ℕ) :
    retains (action Y) Y.toSubmodule b n ↔
      finrank k (LinearMap.range (LinearMap.mul k A x)) ≤ n := by
  let F := (LinearMap.mul k B x.val).comp Y.val.toLinearMap
  let D := LinearMap.ker (LinearMap.mul k B x.val)
  have hd : RightIdeal D := by
    intro u hu y
    change x.val * u = 0 at hu
    change x.val * (u*y) = 0
    rw [← mul_assoc,hu,zero_mul]
  have e : cut Y D = LinearMap.ker F := rfl
  have hh : b ∉ Y.toSubmodule ⊔ D := by
    intro he
    obtain ⟨u,hu,w,hw,h⟩ := Submodule.mem_sup.mp he
    obtain ⟨a,ha⟩ := earlier_mul hY hx ⟨u,hu⟩
    change x.val*w = 0 at hw
    change x.val*u = _ at ha
    rw [← h,mul_add,hw,add_zero,ha] at hb
    exact hδ (hb ▸ (x*a).property)
  haveI : FiniteDimensional k (LinearMap.range F) := by
    unfold F
    rw [rank_previous hY hx]
    infer_instance
  have hf := Module.Finite.of_surjective F.quotKerEquivRange.symm.toLinearMap
    F.quotKerEquivRange.symm.surjective
  have hdim : finrank k (Y ⧸ cut Y D) = finrank k (LinearMap.range (LinearMap.mul k A x)) := by
    rw [e,F.quotKerEquivRange.finrank_eq]
    unfold F
    rw [rank_previous hY hx]
    exact rank_post _ (show Function.Injective A.val.toLinearMap from Subtype.val_injective)
  rw [memory_iff_image,← hdim]
  constructor
  · rintro ⟨I,hI,hi,hf',hle⟩
    have h : cut Y I ≤ cut Y D := Submodule.comap_mono (forced_cut hY hb hk hl hI hi)
    exact (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective h)).trans hle
  · intro he
    exact ⟨D,hd,hh,by rw [e];exact hf,he⟩

variable {τ : A →ₐ[k] End k M} {q : B →ₗ[k] M}

/-- A separating quotient at the new precision restricts to a
separating quotient at the preceding precision. -/
theorem restrict (hY : Y.toSubmodule = layer A δ) (hx : x.val*δ = 0) (hb : x.val*b = δ)
    (hq : Detects τ q δ) :
    let r := (τ x).comp q
    Y.toSubmodule ≤ LinearMap.ker r ∧ Stable (action Y) (LinearMap.ker r) ∧
      b ∉ LinearMap.ker r ∧ LinearMap.range r = LinearMap.range (τ x) := by
  intro r
  have e (u : B) : r u = q (x.val*u) := (hq.2.2.2 x u).symm
  have m (y : Y) := in_layer.mp (hY ▸ (show y.val ∈ Y.toSubmodule from y.property))
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨a,ha⟩ := earlier_mul hY hx ⟨y,hy⟩
    change x.val*y = _ at ha
    rw [LinearMap.mem_ker,e,ha,hq.2.1]
  · intro y u hu
    obtain ⟨a,c,hy⟩ := m y
    rw [LinearMap.mem_ker] at hu ⊢
    change r (y.val*u) = 0
    rw [e,← mul_assoc,← hy,point,mul_add,mul_smul_comm,hx,smul_zero,add_zero,
      mul_comm x.val a.val,mul_assoc,hq.2.2.2,← e,hu,map_zero]
  · rw [LinearMap.mem_ker,e,hb]
    exact hq.2.2.1
  · rw [show r = (τ x).comp q from rfl,LinearMap.range_comp,LinearMap.range_eq_top.mpr hq.1,Submodule.map_top]

/-- The image of the parameter inside any full-cost minimum detector
is itself a minimum detector for the earlier datum. -/
theorem nested [FiniteDimensional k A] [FiniteDimensional k M]
    (hY : Y.toSubmodule = layer A δ) (hx : x.val*δ = 0) (hb : x.val*b = δ)
    (hk : ∀ u : B, x.val*u = 0 → u ∈ Y)
    (hl : ∀ J : Submodule k B, RightIdeal J → J ≠ ⊥ →
      ∃ a : A, ∃ c : k, c ≠ 0 ∧ point δ (x*a) c ∈ J)
    (hq : Detects τ q δ) (hf : FullCost A δ) (hm : finrank k M = finrank k A) (n : ℕ) :
    retains (action Y) Y.toSubmodule b n ↔ finrank k (LinearMap.range (τ x)) ≤ n := by
  obtain ⟨z,hz⟩ := output hq
  rw [earlier hq.absent hY hx hb hk hl,rank_operator (separates hq hz hf hm.le) hm]


end
end HTGeometry.ConstraintRelativity.Detector
