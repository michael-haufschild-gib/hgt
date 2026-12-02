import Mathlib
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassDirectLimit

/-! Finite normal subfields form a directed cofinal system. Restriction
of the absolute automorphisms gives the finite Galois group at each level. -/

noncomputable section

local notation "ℚ̄" => AlgebraicClosure ℚ

instance GroundTheory.ProfCoh.isGalois_rat_algebraicClosure : IsGalois ℚ ℚ̄ := by
  -- The canonical algebraic-closure algebra is the unique rational algebra.
  let a : Algebra ℚ ℚ̄ := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
  change @IsGalois ℚ _ ℚ̄ _ DivisionRing.toRatAlgebra
  rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ ℚ̄) a]
  letI := a
  exact IsAlgClosure.isGalois ℚ ℚ̄

namespace GroundTheory.Global.FiniteSubfield

open IntermediateField NumberField

def galoisClosure (F : FiniteSubfield) : FiniteSubfield :=
  ⟨normalClosure ℚ F.1 ℚ̄, inferInstance⟩

theorem le_galoisClosure (F : FiniteSubfield) : F ≤ galoisClosure F :=
  show F.1 ≤ normalClosure ℚ F.1 ℚ̄ from IntermediateField.le_normalClosure F.1

instance (F : FiniteSubfield) : IsGalois ℚ (galoisClosure F).1 :=
  IsGalois.normalClosure ℚ F.1 ℚ̄

theorem index_fixingSubgroup (F : FiniteSubfield) :
    F.1.fixingSubgroup.index = Module.finrank ℚ F.1 :=
  (IntermediateField.finrank_eq_fixingSubgroup_index F.1).symm

instance (F : FiniteSubfield) : F.1.fixingSubgroup.FiniteIndex :=
  ⟨by rw [index_fixingSubgroup]; exact Module.finrank_pos.ne'⟩

theorem relIndex_fixingSubgroup {F E : FiniteSubfield} (h : F ≤ E) :
    letI := algebraOfLE h
    E.1.fixingSubgroup.relIndex F.1.fixingSubgroup = Module.finrank F.1 E.1 := by
  letI := algebraOfLE h
  letI : IsScalarTower ℚ F.1 E.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : Module.Free F.1 E.1 := Module.Free.of_divisionRing _ _
  letI : FiniteDimensional F.1 E.1 := FiniteDimensional.right ℚ F.1 E.1
  have h1 := Subgroup.relIndex_mul_index
    (IntermediateField.fixingSubgroup_le (show F.1 ≤ E.1 from h))
  rw [index_fixingSubgroup, index_fixingSubgroup, ← Module.finrank_mul_finrank ℚ F.1 E.1,
    mul_comm (Module.finrank ℚ F.1)] at h1
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1

theorem fixingSubgroup_fixedField_openSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) :
    (fixedField (U : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄))).fixingSubgroup = U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩

def ofOpenSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) : FiniteSubfield :=
  ⟨fixedField (U : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)), (InfiniteGalois.isOpen_iff_finite _).1 (by
    rw [fixingSubgroup_fixedField_openSubgroup]
    exact U.isOpen)⟩

theorem fixingSubgroup_ofOpenSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) :
    (ofOpenSubgroup U).1.fixingSubgroup = U :=
  fixingSubgroup_fixedField_openSubgroup U

instance algebraOfFact {F E : FiniteSubfield} [h : Fact (F ≤ E)] : Algebra F.1 E.1 :=
  algebraOfLE h.out

instance {F E : FiniteSubfield} [Fact (F ≤ E)] : IsScalarTower ℚ F.1 E.1 :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

instance {F E : FiniteSubfield} [Fact (F ≤ E)] : FiniteDimensional F.1 E.1 :=
  FiniteDimensional.right ℚ F.1 E.1

theorem normal_subgroupOf_of_isGalois {F E : FiniteSubfield} [Fact (F ≤ E)]
    [IsGalois F.1 E.1] : (E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal := by
  letI : IsScalarTower F.1 E.1 ℚ̄ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨fun n hn g => ?_⟩
  have hfix := (IntermediateField.mem_fixingSubgroup_iff E.1 n.val).mp
    (Subgroup.mem_subgroupOf.mp hn)
  refine Subgroup.mem_subgroupOf.mpr ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_)
  intro x hx
  let φ : ℚ̄ →ₐ[F.1] ℚ̄ := (F.1.fixingSubgroupEquiv g⁻¹).toAlgHom
  have hφ := φ.restrictNormal_commutes E.1 (⟨x, hx⟩ : E.1)
  have hx' : (g⁻¹ : F.1.fixingSubgroup).val x ∈ E.1 := by
    change ((φ.restrictNormal E.1 ⟨x, hx⟩ : E.1) : ℚ̄) =
      (g⁻¹ : F.1.fixingSubgroup).val x at hφ
    rw [← hφ]
    exact (φ.restrictNormal E.1 ⟨x, hx⟩).2
  change g.val (n.val ((g⁻¹ : F.1.fixingSubgroup).val x)) = x
  rw [hfix _ hx']
  exact g.val.apply_symm_apply x

private theorem apply_mem_of_normal {F E : FiniteSubfield} (h : F ≤ E)
    [hN : (E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
    {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} (hg : g ∈ F.1.fixingSubgroup) {x : ℚ̄} (hx : x ∈ E.1) :
    g x ∈ E.1 := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E.1, mem_fixedField_iff]
  intro l hl
  have hle := IntermediateField.fixingSubgroup_le (show F.1 ≤ E.1 from h)
  have hc : g⁻¹ * l * g ∈ E.1.fixingSubgroup := by
    have hconj := hN.conj_mem ⟨l, hle hl⟩ (Subgroup.mem_subgroupOf.mpr hl)
      (⟨g, hg⟩ : F.1.fixingSubgroup)⁻¹
    have hmem := Subgroup.mem_subgroupOf.mp hconj
    change g⁻¹ * l * (g⁻¹)⁻¹ ∈ E.1.fixingSubgroup at hmem
    simpa only [inv_inv] using hmem
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hc x hx
  calc
    l (g x) = g ((g⁻¹ * l * g) x) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g, mul_inv_cancel,
        AlgEquiv.one_apply]
    _ = g x := by rw [hfix]

variable {F E : FiniteSubfield} [hFE : Fact (F ≤ E)]
  [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]

/-- Restrict an automorphism fixing the base to an intermediate normal level. -/
def restrictHom : F.1.fixingSubgroup →* (E.1 ≃ₐ[F.1] E.1) where
  toFun g := AlgEquiv.ofRingEquiv (f :=
      { toFun := fun x => ⟨(g : ℚ̄ ≃ₐ[ℚ] ℚ̄) x, apply_mem_of_normal hFE.out g.2 x.2⟩
        invFun := fun x => ⟨(g : ℚ̄ ≃ₐ[ℚ] ℚ̄)⁻¹ x, apply_mem_of_normal hFE.out (inv_mem g.2) x.2⟩
        left_inv := fun x => Subtype.ext (g.val.symm_apply_apply x)
        right_inv := fun x => Subtype.ext (g.val.apply_symm_apply x)
        map_mul' := fun x y => Subtype.ext (map_mul g.val x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add g.val x.val y.val) })
      (fun x => Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff F.1 _).mp g.2 x x.2))
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem coe_restrictHom_apply (g : F.1.fixingSubgroup) (x : E.1) :
    ((restrictHom g x : E.1) : ℚ̄) = g.val x :=
  rfl

theorem restrictHom_surjective :
    Function.Surjective (restrictHom : F.1.fixingSubgroup →* (E.1 ≃ₐ[F.1] E.1)) := by
  intro σ
  let σ' : ℚ̄ ≃ₐ[ℚ] ℚ̄ := (σ.restrictScalars ℚ).liftNormal ℚ̄
  have hσ' (x : E.1) : σ' x = σ x := (σ.restrictScalars ℚ).liftNormal_commutes ℚ̄ x
  have hmem : σ' ∈ F.1.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := hσ' (algebraMap F.1 E.1 ⟨x, hx⟩)
    rw [σ.commutes] at h
    exact h
  exact ⟨⟨σ', hmem⟩, AlgEquiv.ext fun x => Subtype.ext (hσ' x)⟩

theorem ker_restrictHom : (restrictHom : F.1.fixingSubgroup →* (E.1 ≃ₐ[F.1] E.1)).ker =
    E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    exact congrArg (fun σ : E.1 ≃ₐ[F.1] E.1 => ((σ ⟨x, hx⟩ : E.1) : ℚ̄)) hg
  · intro hg
    exact AlgEquiv.ext fun x => Subtype.ext (hg x x.2)

theorem isGalois_of_normal : IsGalois F.1 E.1 := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← relIndex_fixingSubgroup hFE.out, ← Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective _
      (restrictHom_surjective (F := F) (E := E))).toEquiv, ker_restrictHom]
  rfl

end GroundTheory.Global.FiniteSubfield

namespace GroundTheory.ProfCoh

open IntermediateField NumberField GroundTheory.Global FiniteSubfield

variable (K : FiniteSubfield)

abbrev GLevel : Type := {F : FiniteSubfield // K ≤ F ∧ F.1.fixingSubgroup.Normal}

theorem normal_fixingSubgroup_galoisClosure (S : FiniteSubfield) :
    (galoisClosure S).1.fixingSubgroup.Normal := by
  show (normalClosure ℚ S.1 ℚ̄).fixingSubgroup.Normal
  haveI : IsGalois ℚ (normalClosure ℚ S.1 ℚ̄) := IsGalois.normalClosure ℚ S.1 ℚ̄
  exact IsGalois.fixingSubgroup_normal_of_isGalois _

namespace GLevel

variable {K}

instance (p : GLevel K) : Fact (K ≤ p.1) := ⟨p.2.1⟩

instance (p : GLevel K) : p.1.1.fixingSubgroup.Normal := p.2.2

theorem le_def {p q : GLevel K} : p ≤ q ↔ p.1 ≤ q.1 := Iff.rfl

instance : IsDirectedOrder (GLevel K) where
  directed p q := by
    let S : FiniteSubfield := ⟨p.1.1 ⊔ q.1.1, inferInstance⟩
    refine ⟨⟨galoisClosure S, p.2.1.trans ((show p.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_left).trans
      (le_galoisClosure S)), normal_fixingSubgroup_galoisClosure S⟩, ?_, ?_⟩
    · exact (show p.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_left).trans (le_galoisClosure S)
    · exact (show q.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_right).trans (le_galoisClosure S)

theorem exists_ge (p q : GLevel K) : ∃ r : GLevel K, p ≤ r ∧ q ≤ r :=
  exists_ge_ge p q

instance : Nonempty (GLevel K) :=
  ⟨⟨galoisClosure K, le_galoisClosure K, normal_fixingSubgroup_galoisClosure K⟩⟩

theorem exists_le (E : FiniteSubfield) : ∃ p : GLevel K, E ≤ p.1 := by
  let S : FiniteSubfield := ⟨K.1 ⊔ E.1, inferInstance⟩
  exact ⟨⟨galoisClosure S, (show K.1 ≤ K.1 ⊔ E.1 from le_sup_left).trans (le_galoisClosure S),
    normal_fixingSubgroup_galoisClosure S⟩,
    (show E.1 ≤ K.1 ⊔ E.1 from le_sup_right).trans (le_galoisClosure S)⟩

end GLevel

variable {K}

section Level

variable {F : FiniteSubfield} [Fact (K ≤ F)]

instance normal_subgroupOf [F.1.fixingSubgroup.Normal] :
    (F.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal :=
  Subgroup.Normal.subgroupOf inferInstance _

instance [F.1.fixingSubgroup.Normal] : IsGalois K.1 F.1 := isGalois_of_normal

theorem continuous_restrictHom [(F.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] :
    Continuous (restrictHom : K.1.fixingSubgroup →* (F.1 ≃ₐ[K.1] F.1)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  have hopen : IsOpen ((F.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup : Subgroup _) :
      Set K.1.fixingSubgroup) :=
    F.1.fixingSubgroup_isOpen.preimage continuous_subtype_val
  filter_upwards [hopen.mem_nhds (one_mem _)] with g hg
  have hg' : restrictHom (E := F) g = 1 := by
    rw [← MonoidHom.mem_ker, ker_restrictHom]
    exact hg
  change restrictHom (E := F) g ∈ s
  rw [hg', ← map_one (restrictHom (F := K) (E := F))]
  exact mem_of_mem_nhds hs

end Level

end GroundTheory.ProfCoh

#print axioms GroundTheory.Global.FiniteSubfield.isGalois_of_normal
#print axioms GroundTheory.ProfCoh.continuous_restrictHom
