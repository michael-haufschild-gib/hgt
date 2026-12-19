import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorRealization

/-!
# What is forgotten about a coefficient algebra?

An embedded unital algebra killed by a nondegenerate functional
has at most half the dimension of its ambient algebra. Two such
embeddings of isomorphic pairs into spaces of the same dimension
give isomorphic laws at every level. Only a linear extension between
the two hyperplanes is required.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {D' E F : Type*} [CommRing D'] [Algebra k D']
    [CommRing E] [Algebra k E] [CommRing F] [Algebra k F]
    {f : E →ₐ[k] D} {g : F →ₐ[k] D'} {ℓ : Dual k D} {ℓ' : Dual k D'}
    {p : D} {p' : D'} {U : Submodule k E} {V : Submodule k F} {s : ℕ}

/-- The inclusion of E into the kernel of restriction to E is forced
by the vanishing of ℓ on the embedded subalgebra. -/
theorem half [FiniteDimensional k D] [FiniteDimensional k E] (hf : Function.Injective f)
    (h : ∀ a, ℓ (f a) = 0) (hℓ : Pairs ℓ) :
    2 * finrank k E ≤ finrank k D := by
  let b : E →ₗ[k] Dual k D := {
    toFun := fun a => ℓ.comp (LinearMap.mul k D (f a))
    map_add' := by
      intro a c
      ext x
      simp only [map_add,LinearMap.comp_apply,LinearMap.mul_apply',LinearMap.add_apply]
    map_smul' := by
      intro c a
      ext x
      simp only [map_smul,LinearMap.comp_apply,LinearMap.mul_apply',
        LinearMap.smul_apply,RingHom.id_apply] }
  have hinj : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro a ha
    by_contra hn
    obtain ⟨y,hy⟩ := hℓ (f a) (by rw [← map_zero f];exact mt (@hf a 0) hn)
    exact hy (LinearMap.congr_fun (LinearMap.mem_ker.mp ha) y)
  have hsur : Function.Surjective b.flip := (LinearMap.flip_injective_iff₂ (B := b.flip)).mp hinj
  have hle : LinearMap.range f.toLinearMap ≤ LinearMap.ker b.flip := by
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext y
    change ℓ (f y * f a) = 0
    rw [← map_mul,h]
  have hi := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (f := f.toLinearMap) hf] at hi
  have he := b.flip.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Subspace.dual_finrank_eq] at he
  omega

section
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k Y] [FiniteDimensional k Z]

theorem extend_embeddings (a : X →ₗ[k] Y) (b : X →ₗ[k] Z)
    (ha : Function.Injective a) (hb : Function.Injective b) (he : finrank k Y = finrank k Z) :
    ∃ H : Y ≃ₗ[k] Z, ∀ x, H (a x) = b x := by
  obtain ⟨P,hP⟩ := (LinearMap.range a).exists_isCompl
  obtain ⟨Q,hQ⟩ := (LinearMap.range b).exists_isCompl
  let e := (LinearEquiv.ofInjective a ha).symm.trans (LinearEquiv.ofInjective b hb)
  have h : finrank k P = finrank k Q := by
    have hy := Submodule.finrank_add_eq_of_isCompl hP
    have hz := Submodule.finrank_add_eq_of_isCompl hQ
    rw [LinearMap.finrank_range_of_inj ha,he] at hy
    rw [LinearMap.finrank_range_of_inj hb] at hz
    omega
  let L := LinearEquiv.ofFinrankEq P Q h
  let A := Submodule.prodEquivOfIsCompl _ _ hP
  let B := Submodule.prodEquivOfIsCompl _ _ hQ
  refine ⟨A.symm.trans ((e.prodCongr L).trans B),?_⟩
  intro x
  have hx : A.symm (a x) = (LinearEquiv.ofInjective a ha x,0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hP (LinearEquiv.ofInjective a ha x)
  have ht : B.symm (b x) = (LinearEquiv.ofInjective b hb x,0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hQ (LinearEquiv.ofInjective b hb x)
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hx,LinearEquiv.prodCongr_apply]
  apply B.symm.injective
  rw [LinearEquiv.symm_apply_apply,ht]
  change (e (LinearEquiv.ofInjective a ha x),L 0) = _
  rw [map_zero]
  unfold e
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
end

/-- Split off a single reading from its kernel. -/
def split_line (hp : ℓ p = 1) : D ≃ₗ[k] LinearMap.ker ℓ × k where
  toFun a := (⟨a-ℓ a • p,remainder hp a⟩,ℓ a)
  invFun y := y.1.val + y.2 • p
  left_inv a := sub_add_cancel a _
  right_inv y := by
    have he : ℓ (y.1.val + y.2 • p) = y.2 := by
      rw [map_add,show ℓ y.1.val = 0 from y.1.property,map_smul,hp,smul_eq_mul,mul_one,zero_add]
    exact Prod.ext (Subtype.ext (by
      change y.1.val + y.2 • p - ℓ (y.1.val + y.2 • p) • p = y.1.val
      rw [he,add_sub_cancel_right])) he
  map_add' a b := by
    refine Prod.ext (Subtype.ext ?_) (map_add ℓ a b)
    change a+b-ℓ (a+b) • p = (a-ℓ a • p) + (b-ℓ b • p)
    rw [map_add,add_smul,sub_add_sub_comm]
  map_smul' c a := by
    refine Prod.ext (Subtype.ext ?_) (map_smul ℓ c a)
    change c • a - ℓ (c • a) • p = c • (a-ℓ a • p)
    rw [map_smul,smul_eq_mul,mul_smul,smul_sub]

theorem extend_pair [FiniteDimensional k D] [FiniteDimensional k D']
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a, ℓ (f a) = 0) (h' : ∀ a, ℓ' (g a) = 0)
    (hp : ℓ p = 1) (hp' : ℓ' p' = 1) (he : finrank k D = finrank k D') (e : E ≃ₐ[k] F) :
    ∃ L : D ≃ₗ[k] D', (∀ a, L (f a) = g (e a)) ∧ ∀ x, ℓ' (L x) = ℓ x := by
  let a : E →ₗ[k] LinearMap.ker ℓ := f.toLinearMap.codRestrict _ h
  let b : E →ₗ[k] LinearMap.ker ℓ' :=
    (g.toLinearMap.comp e.toLinearEquiv.toLinearMap).codRestrict _ (fun x => h' (e x))
  have ha : Function.Injective a := fun _ _ h => hf (congrArg Subtype.val h)
  have hb : Function.Injective b := fun _ _ h => e.injective (hg (congrArg Subtype.val h))
  have hk : finrank k (LinearMap.ker ℓ) = finrank k (LinearMap.ker ℓ') := by
    have := hyperplane hp
    have := hyperplane hp'
    omega
  obtain ⟨H,hH⟩ := extend_embeddings a b ha hb hk
  let L := (split_line hp).trans ((H.prodCongr (LinearEquiv.refl k k)).trans (split_line hp').symm)
  have he' (x : D) : split_line hp' (L x) = (H (split_line hp x).1,ℓ x) := by
    unfold L
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply];rfl
  refine ⟨L,?_,fun x => congrArg Prod.snd (he' x)⟩
  intro x
  have hx : (split_line hp (f x)).1 = a x := Subtype.ext (by
    change f x - ℓ (f x) • p = f x
    rw [h,zero_smul,sub_zero])
  apply (split_line hp').injective
  rw [he',hx,hH,h]
  refine Prod.ext (Subtype.ext ?_) (h' _).symm
  change g (e x) = g (e x) - ℓ' (g (e x)) • p'
  rw [h',zero_smul,sub_zero]

theorem partial_of_extension {L : D ≃ₗ[k] D'} (e : E ≃ₐ[k] F)
    (hU : ∀ a, a ∈ U ↔ e a ∈ V) (h : ∀ a, L (f a) = g (e a))
    (hℓ : ∀ x, ℓ' (L x) = ℓ x) (d : ℕ) :
    Partial (U.map f.toLinearMap) (V.map g.toLinearMap) ℓ ℓ' d L := by
  refine ⟨?_,hℓ,?_,?_⟩
  · rw [← map_one f,h,map_one,map_one]
  · intro i _ a
    rw [← Submodule.map_pow,← Submodule.map_pow]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨e u,(power_transport e hU i u).mp hu,(h u).symm⟩
    · rintro ⟨b,hb,he⟩
      obtain ⟨u,rfl⟩ := e.surjective b
      refine ⟨u,(power_transport e hU i u).mpr hb,L.injective ?_⟩
      rw [AlgHom.toLinearMap_apply,h];exact he
  · intro i j _ _ _ a ha b hb
    rw [← Submodule.map_pow] at ha hb
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    rw [AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,← map_mul f,
      h,h,h,map_mul e,map_mul g]

variable [FiniteDimensional k D] [FiniteDimensional k D']

theorem representable (hd : 0 < d) (hU : (1 : E) ∈ U) (h : ∀ a, ℓ (f a) = 0)
    (hp : ℓ p = 1) (hℓ : Pairs ℓ) : FullCost (model hd hU h) (topMark d p) := by
  haveI := finite_jet (D := D) k (2*d+2)
  exact (full_pairing (A := model hd hU h) hp
    (high hd (unit_image f hU) (image_under d h) (by omega) (by omega))).mpr hℓ

theorem same_size_model (hd : 0 < d) (hU : (1 : E) ∈ U) (hV : (1 : F) ∈ V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a, ℓ (f a) = 0) (h' : ∀ a, ℓ' (g a) = 0)
    (hp : ℓ p = 1) (hp' : ℓ' p' = 1) (he : finrank k D = finrank k D')
    (e : E ≃ₐ[k] F) (hUV : ∀ a, a ∈ U ↔ e a ∈ V) :
    Nonempty (model hd hU h ≃ₐ[k] model hd hV h') := by
  obtain ⟨L,hL,hℓ⟩ := extend_pair hf hg h h' hp hp' he e
  exact ⟨lift hd (unit_image f hU) (image_under d h) (unit_image g hV) (image_under d h')
    (partial_of_extension e hUV hL hℓ d)⟩

/-- The dimension of the completion is the only extra datum left
by the ambient algebra once the observations generate. -/
theorem completion [Nontrivial D] (hd : 0 < d) (hU : (1 : E) ∈ U) (hV : (1 : F) ∈ V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a, ℓ (f a) = 0) (h' : ∀ a, ℓ' (g a) = 0)
    (hp : ℓ p = 1) (hp' : ℓ' p' = 1) (hℓ : Pairs ℓ) (hℓ' : Pairs ℓ')
    (hs : 0 < s) (ht : s < d) (ha : U^s = ⊤) (hb : V^s = ⊤) :
    Same (model hd hU h) (topMark d p) (model hd hV h') (topMark d p') ↔
      finrank k D = finrank k D' ∧ ∃ e : E ≃ₐ[k] F, ∀ a, a ∈ U ↔ e a ∈ V := by
  haveI := finite_jet (D := D) k (2*d+2)
  haveI := finite_jet (D := D') k (2*d+2)
  rw [same_iff (representable hd hU h hp hℓ) (representable hd hV h' hp' hℓ')]
  constructor
  · rintro ⟨φ⟩
    obtain ⟨L,_⟩ := (classification hd (unit_image f hU) (image_under d h)
      (unit_image g hV) (image_under d h') hp hp').mp ⟨φ⟩
    obtain ⟨_,_,_,e,⟨_,he⟩,_⟩ := reflects hd hU hV h h' hf hg hs ht ha hb φ
    exact ⟨L.finrank_eq,e,he⟩
  · rintro ⟨he,e,hUV⟩
    exact same_size_model hd hU hV hf hg h h' hp hp' he e hUV

end
end HTGeometry.ConstraintRelativity.Detector.Jets
