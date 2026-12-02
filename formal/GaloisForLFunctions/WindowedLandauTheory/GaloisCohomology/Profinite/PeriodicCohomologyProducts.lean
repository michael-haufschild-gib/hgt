import Mathlib
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicPeriodicOperators
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientConnectingMaps

/-! Kernel-mod-image groups and cyclic Herbrand quotients commute with coordinatewise products. -/

namespace GroundTheory.GroupCoh

open GroundTheory.Global

noncomputable section

section KerModRange

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def kerModRangeEquivOfSurjective {f g : A →+ A} (φ : f.ker →+ B)
    (hs : Function.Surjective φ) (hk : ∀ a : f.ker, φ a = 0 ↔ (a : A) ∈ g.range) :
    KerModRange f g ≃+ B :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
      ext a
      rw [AddMonoidHom.mem_ker, hk, AddSubgroup.mem_addSubgroupOf])).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)

theorem kerModRangeEquivOfSurjective_mk {f g : A →+ A} (φ : f.ker →+ B)
    (hs : Function.Surjective φ) (hk : ∀ a : f.ker, φ a = 0 ↔ (a : A) ∈ g.range) (a : f.ker) :
    kerModRangeEquivOfSurjective φ hs hk (QuotientAddGroup.mk a : KerModRange f g) = φ a :=
  rfl

theorem addEquiv_symm_apply_comm {f : A →+ A} {f' : B →+ B} (e : A ≃+ B)
    (hf : ∀ a, e (f a) = f' (e a)) (b : B) :
    e.symm.toAddMonoidHom (f' b) = f (e.symm.toAddMonoidHom b) := by
  apply e.injective
  simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, hf]

noncomputable def kerModRangeCongr {fA gA : A →+ A} {fB gB : B →+ B} (e : A ≃+ B)
    (hf : ∀ a, e (fA a) = fB (e a)) (hg : ∀ a, e (gA a) = gB (e a)) :
    KerModRange fA gA ≃+ KerModRange fB gB where
  toFun := KerModRange.map e.toAddMonoidHom hf hg
  invFun := KerModRange.map e.symm.toAddMonoidHom (addEquiv_symm_apply_comm e hf)
    (addEquiv_symm_apply_comm e hg)
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H a => exact congrArg QuotientAddGroup.mk (Subtype.ext (e.symm_apply_apply (a : A)))
  right_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H a => exact congrArg QuotientAddGroup.mk (Subtype.ext (e.apply_symm_apply (a : B)))
  map_add' := map_add _

theorem kerModRangeCongr_mk {fA gA : A →+ A} {fB gB : B →+ B} (e : A ≃+ B)
    (hf : ∀ a, e (fA a) = fB (e a)) (hg : ∀ a, e (gA a) = gB (e a)) (a : fA.ker) :
    kerModRangeCongr e hf hg (QuotientAddGroup.mk a : KerModRange fA gA) =
      QuotientAddGroup.mk (kerMap e.toAddMonoidHom hf a) :=
  rfl

noncomputable def kerModRangePiEquiv {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (F G : (∀ i, A i) →+ (∀ i, A i)) (f g : ∀ i, A i →+ A i) (hF : ∀ x i, F x i = f i (x i))
    (hG : ∀ x i, G x i = g i (x i)) :
    KerModRange F G ≃+ ∀ i, KerModRange (f i) (g i) :=
  kerModRangeEquivOfSurjective
    (AddMonoidHom.pi fun i => (QuotientAddGroup.mk' _).comp
      (((Pi.evalAddMonoidHom A i).comp F.ker.subtype).codRestrict (f i).ker fun x => by
        simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, Pi.evalAddMonoidHom_apply,
          AddMonoidHom.mem_ker, ← hF, AddMonoidHom.mem_ker.1 x.2, Pi.zero_apply]))
    (by
      intro y
      choose z hz using fun i => QuotientAddGroup.mk_surjective (y i)
      refine ⟨⟨fun i => z i, AddMonoidHom.mem_ker.2 (funext fun i => ?_)⟩, funext fun i => ?_⟩
      · rw [hF, AddMonoidHom.mem_ker.1 (z i).2, Pi.zero_apply]
      · rw [← hz i]
        rfl)
    (by
      intro x
      constructor
      · intro h
        have h' : ∀ i, (x : ∀ i, A i) i ∈ (g i).range := fun i => by
          have := congrFun h i
          rw [Pi.zero_apply] at this
          exact (KerModRange.mk_eq_zero_iff _).1 this
        choose y hy using fun i => AddMonoidHom.mem_range.1 (h' i)
        exact AddMonoidHom.mem_range.2 ⟨y, funext fun i => by rw [hG, hy]⟩
      · intro h
        obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h
        funext i
        rw [Pi.zero_apply]
        refine (KerModRange.mk_eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨y i, ?_⟩)
        show g i (y i) = (x : ∀ i, A i) i
        rw [← hG, hy])

theorem kerModRangePiEquiv_mk {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (F G : (∀ i, A i) →+ (∀ i, A i)) (f g : ∀ i, A i →+ A i) (hF : ∀ x i, F x i = f i (x i))
    (hG : ∀ x i, G x i = g i (x i)) (x : F.ker) (i : ι) :
    kerModRangePiEquiv F G f g hF hG (QuotientAddGroup.mk x : KerModRange F G) i =
      QuotientAddGroup.mk (⟨(x : ∀ i, A i) i, by
        rw [AddMonoidHom.mem_ker, ← hF, AddMonoidHom.mem_ker.1 x.2, Pi.zero_apply]⟩ : (f i).ker) :=
  rfl

end KerModRange

section Congr

variable {k G V W : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

noncomputable def cycTateZeroCongr {ρ : Representation k G V} {ρ' : Representation k G W}
    (e : V ≃+ W) (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (σ : G) :
    CycTateZero ρ σ ≃+ CycTateZero ρ' σ :=
  kerModRangeCongr e (fun v => by simp [cycSubOne_apply, he])
    (fun v => by simp [cycNorm_apply, map_sum, he])

noncomputable def cycTateNegOneCongr {ρ : Representation k G V} {ρ' : Representation k G W}
    (e : V ≃+ W) (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (σ : G) :
    CycTateNegOne ρ σ ≃+ CycTateNegOne ρ' σ :=
  kerModRangeCongr e (fun v => by simp [cycNorm_apply, map_sum, he])
    (fun v => by simp [cycSubOne_apply, he])

theorem cycHerbrand_congr {ρ : Representation k G V} {ρ' : Representation k G W}
    (e : V ≃+ W) (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (σ : G) :
    cycHerbrand ρ σ = cycHerbrand ρ' σ := by
  rw [cycHerbrand_eq, cycHerbrand_eq, Nat.card_congr (cycTateZeroCongr e he σ).toEquiv,
    Nat.card_congr (cycTateNegOneCongr e he σ).toEquiv]

end Congr

section Pi

variable {k G ι : Type*} [CommRing k] [Group G] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

def piRep (ρ : ∀ i, Representation k G (V i)) : Representation k G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => (ρ i g).comp (LinearMap.proj i)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem piRep_apply (ρ : ∀ i, Representation k G (V i)) (g : G) (x : ∀ i, V i) (i : ι) :
    piRep ρ g x i = ρ i g (x i) :=
  rfl

theorem cycSubOne_piRep_apply (ρ : ∀ i, Representation k G (V i)) (σ : G) (x : ∀ i, V i)
    (i : ι) : cycSubOne (piRep ρ) σ x i = cycSubOne (ρ i) σ (x i) :=
  rfl

variable [Fintype G]

theorem cycNorm_piRep_apply (ρ : ∀ i, Representation k G (V i)) (x : ∀ i, V i) (i : ι) :
    cycNorm (piRep ρ) x i = cycNorm (ρ i) (x i) := by
  rw [cycNorm_apply, cycNorm_apply, Finset.sum_apply]
  rfl

noncomputable def cycTateZeroPiEquiv (ρ : ∀ i, Representation k G (V i)) (σ : G) :
    CycTateZero (piRep ρ) σ ≃+ ∀ i, CycTateZero (ρ i) σ :=
  kerModRangePiEquiv _ _ _ _ (cycSubOne_piRep_apply ρ σ) (cycNorm_piRep_apply ρ)

noncomputable def cycTateNegOnePiEquiv (ρ : ∀ i, Representation k G (V i)) (σ : G) :
    CycTateNegOne (piRep ρ) σ ≃+ ∀ i, CycTateNegOne (ρ i) σ :=
  kerModRangePiEquiv _ _ _ _ (cycNorm_piRep_apply ρ) (cycSubOne_piRep_apply ρ σ)

theorem cycHerbrand_pi [Fintype ι] (ρ : ∀ i, Representation k G (V i)) (σ : G) :
    cycHerbrand (piRep ρ) σ = ∏ i, cycHerbrand (ρ i) σ := by
  simp only [cycHerbrand_eq]
  rw [Nat.card_congr (cycTateZeroPiEquiv ρ σ).toEquiv,
    Nat.card_congr (cycTateNegOnePiEquiv ρ σ).toEquiv, Nat.card_pi, Nat.card_pi,
    Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

end Pi

section KerModRangeProd

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def kerModRangeProdEquiv (F G : A × B →+ A × B) (fA gA : A →+ A) (fB gB : B →+ B)
    (hF : ∀ x, F x = (fA x.1, fB x.2)) (hG : ∀ x, G x = (gA x.1, gB x.2)) :
    KerModRange F G ≃+ KerModRange fA gA × KerModRange fB gB :=
  kerModRangeEquivOfSurjective
    (AddMonoidHom.prod
      ((QuotientAddGroup.mk' _).comp
        (((AddMonoidHom.fst A B).comp F.ker.subtype).codRestrict fA.ker fun x ↦
          AddMonoidHom.mem_ker.2 (congrArg Prod.fst ((hF x).symm.trans (AddMonoidHom.mem_ker.1 x.2)))))
      ((QuotientAddGroup.mk' _).comp
        (((AddMonoidHom.snd A B).comp F.ker.subtype).codRestrict fB.ker fun x ↦
          AddMonoidHom.mem_ker.2 (congrArg Prod.snd ((hF x).symm.trans (AddMonoidHom.mem_ker.1 x.2))))))
    (by
      rintro ⟨y₁, y₂⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y₁
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y₂
      refine ⟨⟨((a : A), (b : B)), AddMonoidHom.mem_ker.2 ?_⟩, rfl⟩
      rw [hF, AddMonoidHom.mem_ker.1 a.2, AddMonoidHom.mem_ker.1 b.2, Prod.mk_zero_zero])
    (by
      intro x
      constructor
      · intro h
        have h1 : (x : A × B).1 ∈ gA.range :=
          (KerModRange.mk_eq_zero_iff (g := gA) _).1 (congrArg Prod.fst h)
        have h2 : (x : A × B).2 ∈ gB.range :=
          (KerModRange.mk_eq_zero_iff (g := gB) _).1 (congrArg Prod.snd h)
        obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 h1
        obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 h2
        exact AddMonoidHom.mem_range.2 ⟨(a, b), by rw [hG, ha, hb]⟩
      · intro h
        obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h
        rw [hG] at hy
        exact Prod.ext
          ((KerModRange.mk_eq_zero_iff (g := gA) _).2
            (AddMonoidHom.mem_range.2 ⟨y.1, congrArg Prod.fst hy⟩))
          ((KerModRange.mk_eq_zero_iff (g := gB) _).2
            (AddMonoidHom.mem_range.2 ⟨y.2, congrArg Prod.snd hy⟩)))

end KerModRangeProd

section Prod

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

theorem cycSubOne_prod_apply (ρ : Representation k G V) (ρ' : Representation k G W) (σ : G)
    (x : V × W) : cycSubOne (ρ.prod ρ') σ x = (cycSubOne ρ σ x.1, cycSubOne ρ' σ x.2) := by
  rw [cycSubOne_apply, cycSubOne_apply, cycSubOne_apply]
  rfl

variable [Fintype G]

theorem cycNorm_prod_apply (ρ : Representation k G V) (ρ' : Representation k G W)
    (x : V × W) : cycNorm (ρ.prod ρ') x = (cycNorm ρ x.1, cycNorm ρ' x.2) := by
  rw [cycNorm_apply, cycNorm_apply, cycNorm_apply]
  exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

def cycTateZeroProdEquiv (ρ : Representation k G V) (ρ' : Representation k G W) (σ : G) :
    CycTateZero (ρ.prod ρ') σ ≃+ CycTateZero ρ σ × CycTateZero ρ' σ :=
  kerModRangeProdEquiv _ _ _ _ _ _ (cycSubOne_prod_apply ρ ρ' σ) (cycNorm_prod_apply ρ ρ')

def cycTateNegOneProdEquiv (ρ : Representation k G V) (ρ' : Representation k G W) (σ : G) :
    CycTateNegOne (ρ.prod ρ') σ ≃+ CycTateNegOne ρ σ × CycTateNegOne ρ' σ :=
  kerModRangeProdEquiv _ _ _ _ _ _ (cycNorm_prod_apply ρ ρ') (cycSubOne_prod_apply ρ ρ' σ)

theorem cycHerbrand_prod_eq_mul (ρ : Representation k G V) (ρ' : Representation k G W) (σ : G) :
    cycHerbrand (ρ.prod ρ') σ = cycHerbrand ρ σ * cycHerbrand ρ' σ := by
  simp only [cycHerbrand_eq]
  rw [Nat.card_congr (cycTateZeroProdEquiv ρ ρ' σ).toEquiv,
    Nat.card_congr (cycTateNegOneProdEquiv ρ ρ' σ).toEquiv, Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

end Prod

section Mul

variable {G : Type*} [Group G]

def additiveProdEquiv (M N : Type*) [CommGroup M] [CommGroup N] :
    Additive (M × N) ≃+ Additive M × Additive N where
  toFun x := (Additive.ofMul x.toMul.1, Additive.ofMul x.toMul.2)
  invFun y := Additive.ofMul (y.1.toMul, y.2.toMul)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def additivePiEquiv {ι : Type*} (M : ι → Type*) [∀ i, CommGroup (M i)] :
    Additive (∀ i, M i) ≃+ ∀ i, Additive (M i) where
  toFun x i := Additive.ofMul (x.toMul i)
  invFun y := Additive.ofMul fun i ↦ (y i).toMul
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

section Prod

variable (M N : Type*) [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] [Fintype G]

def cycTateZeroMulProdEquiv (σ : G) :
    CycTateZero (Representation.ofMulDistribMulAction G (M × N)) σ ≃+
      CycTateZero (Representation.ofMulDistribMulAction G M) σ ×
        CycTateZero (Representation.ofMulDistribMulAction G N) σ :=
  (cycTateZeroCongr (ρ' := (Representation.ofMulDistribMulAction G M).prod
      (Representation.ofMulDistribMulAction G N)) (additiveProdEquiv M N) (fun _ _ ↦ rfl) σ).trans
    (cycTateZeroProdEquiv _ _ σ)

def cycTateNegOneMulProdEquiv (σ : G) :
    CycTateNegOne (Representation.ofMulDistribMulAction G (M × N)) σ ≃+
      CycTateNegOne (Representation.ofMulDistribMulAction G M) σ ×
        CycTateNegOne (Representation.ofMulDistribMulAction G N) σ :=
  (cycTateNegOneCongr (ρ' := (Representation.ofMulDistribMulAction G M).prod
      (Representation.ofMulDistribMulAction G N)) (additiveProdEquiv M N) (fun _ _ ↦ rfl) σ).trans
    (cycTateNegOneProdEquiv _ _ σ)

theorem cycHerbrand_mulProd (σ : G) :
    cycHerbrand (Representation.ofMulDistribMulAction G (M × N)) σ =
      cycHerbrand (Representation.ofMulDistribMulAction G M) σ *
        cycHerbrand (Representation.ofMulDistribMulAction G N) σ := by
  rw [cycHerbrand_congr (ρ' := (Representation.ofMulDistribMulAction G M).prod
      (Representation.ofMulDistribMulAction G N)) (additiveProdEquiv M N) (fun _ _ ↦ rfl) σ,
    cycHerbrand_prod_eq_mul]

end Prod

section Pi

variable {ι : Type*} (M : ι → Type*) [∀ i, CommGroup (M i)] [∀ i, MulDistribMulAction G (M i)]
  [Fintype G]

def cycTateZeroMulPiEquiv (σ : G) :
    CycTateZero (Representation.ofMulDistribMulAction G (∀ i, M i)) σ ≃+
      ∀ i, CycTateZero (Representation.ofMulDistribMulAction G (M i)) σ :=
  (cycTateZeroCongr (ρ' := piRep fun i ↦ Representation.ofMulDistribMulAction G (M i))
      (additivePiEquiv M) (fun _ _ ↦ rfl) σ).trans (cycTateZeroPiEquiv _ σ)

def cycTateNegOneMulPiEquiv (σ : G) :
    CycTateNegOne (Representation.ofMulDistribMulAction G (∀ i, M i)) σ ≃+
      ∀ i, CycTateNegOne (Representation.ofMulDistribMulAction G (M i)) σ :=
  (cycTateNegOneCongr (ρ' := piRep fun i ↦ Representation.ofMulDistribMulAction G (M i))
      (additivePiEquiv M) (fun _ _ ↦ rfl) σ).trans (cycTateNegOnePiEquiv _ σ)

theorem cycHerbrand_mulPi [Fintype ι] (σ : G) :
    cycHerbrand (Representation.ofMulDistribMulAction G (∀ i, M i)) σ =
      ∏ i, cycHerbrand (Representation.ofMulDistribMulAction G (M i)) σ := by
  rw [cycHerbrand_congr (ρ' := piRep fun i ↦ Representation.ofMulDistribMulAction G (M i))
      (additivePiEquiv M) (fun _ _ ↦ rfl) σ, cycHerbrand_pi]

end Pi

end Mul

end

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.cycHerbrand_mulPi
