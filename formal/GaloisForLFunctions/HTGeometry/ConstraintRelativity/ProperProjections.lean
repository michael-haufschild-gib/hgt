import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RestrictionCotangent
import Mathlib.Algebra.Algebra.Pi

/-!
# The fibre of all proper projections

For an algebra A of tuples with possibly different coordinate algebras,
C is the algebra of tuples that restrict correctly whenever one coordinate
is deleted. The complete collection of proper images determines C.
With at least three coordinates, the entire fibre over those images is
the cotangent arrangement of C with the single-coordinate ideals marked.
-/

namespace HTGeometry.ConstraintRelativity.Restrictions
open KaehlerDifferential

noncomputable section
variable {R ι : Type*} [CommRing R] {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra R (B i)]

/-- The response on S is the restriction of one global element of A. -/
def imageOn (A : Subalgebra R (∀ i, B i)) (S : Set ι) : Set (∀ i, B i) :=
  {x | ∃ y ∈ A, ∀ i ∈ S, y i = x i}

def SameProper (A F : Subalgebra R (∀ i, B i)) : Prop :=
  ∀ S, S ≠ Set.univ → imageOn A S = imageOn F S

/-- Compatibility allows the realizer to depend on the omitted coordinate. -/
def compatible (A : Subalgebra R (∀ i, B i)) : Subalgebra R (∀ i, B i) where
  carrier := {x | ∀ i, ∃ y ∈ A, ∀ j, j ≠ i → y j = x j}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨u,hu,eu⟩ := hx i
    obtain ⟨v,hv,ev⟩ := hy i
    exact ⟨u+v,A.add_mem hu hv,fun j hj => by simp only [Pi.add_apply,eu j hj,ev j hj]⟩
  mul_mem' := by
    intro x y hx hy i
    obtain ⟨u,hu,eu⟩ := hx i
    obtain ⟨v,hv,ev⟩ := hy i
    exact ⟨u*v,A.mul_mem hu hv,fun j hj => by simp only [Pi.mul_apply,eu j hj,ev j hj]⟩
  zero_mem' := fun _ => ⟨0,A.zero_mem,fun _ _ => rfl⟩
  one_mem' := fun _ => ⟨1,A.one_mem,fun _ _ => rfl⟩
  algebraMap_mem' := fun r _ => ⟨_,A.algebraMap_mem r,fun _ _ => rfl⟩

variable {A F : Subalgebra R (∀ i, B i)}

theorem le_compatible (A : Subalgebra R (∀ i, B i)) : A ≤ compatible A :=
  fun x hx _ => ⟨x,hx,fun _ _ => rfl⟩

private theorem off_proper (i : ι) : {j | j ≠ i} ≠ (Set.univ : Set ι) := by
  intro he
  have h : i ∈ {j | j ≠ i} := he ▸ Set.mem_univ _
  exact h rfl

/-- Compatibility gives the same image on every proper set, including
infinite sets of coordinates. -/
theorem same_compatible (A : Subalgebra R (∀ i, B i)) : SameProper (compatible A) A := by
  intro S hS
  obtain ⟨i,hi⟩ := not_forall.mp (fun e => hS (Set.eq_univ_of_forall e))
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨z,hz,g⟩ := hy i
    refine ⟨z,hz,fun j hj => (g j ?_).trans (e j hj)⟩
    exact fun he => hi (he ▸ hj)
  · rintro ⟨y,hy,e⟩
    exact ⟨y,le_compatible A hy,e⟩

theorem sameProper_iff : SameProper A F ↔ compatible A = compatible F := by
  constructor
  · intro he
    apply SetLike.ext
    intro x
    change (∀ i, x ∈ imageOn A {j | j ≠ i}) ↔ ∀ i, x ∈ imageOn F {j | j ≠ i}
    exact forall_congr' (fun i => by rw [he _ (off_proper i)])
  · intro e S hS
    rw [← same_compatible A S hS,← same_compatible F S hS,e]

/-- Changes supported on a single site inside the compatible algebra. -/
def singleSite (C : Subalgebra R (∀ i, B i)) (i : ι) : Ideal C where
  carrier := {x | ∀ j, j ≠ i → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    change x.val j + y.val j = 0
    rw [hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro x y hy j hj
    change x.val j * y.val j = 0
    rw [hy j hj,mul_zero]

theorem disjoint_singleSite (C : Subalgebra R (∀ i, B i)) :
    DisjointChanges (singleSite C) := by
  intro i j hij x hx y hy
  apply Subtype.ext
  funext k
  change x.val k * y.val k = 0
  by_cases he : k = i
  · subst k; rw [hy i hij,mul_zero]
  · rw [hx k he,zero_mul]

theorem full_iff_compatible (C : Subalgebra R (∀ i, B i)) (U : Subalgebra R C) :
    Full (singleSite C) U ↔ C ≤ compatible (U.map C.val) := by
  constructor
  · intro h x hx i
    obtain ⟨z,hz,ha⟩ := h i ⟨x,hx⟩
    refine ⟨_,Subalgebra.mem_map.mpr ⟨_,ha,rfl⟩,fun j hj => ?_⟩
    change x j - z.val j = x j
    rw [hz j hj,sub_zero]
  · intro h i x
    obtain ⟨_,hy,e⟩ := h x.property i
    obtain ⟨u,hu,rfl⟩ := Subalgebra.mem_map.mp hy
    refine ⟨x-u,?_,by simpa only [sub_sub_cancel] using hu⟩
    intro j hj
    exact sub_eq_zero.mpr (e j hj).symm

private theorem map_comap (C : Subalgebra R (∀ i, B i)) (h : F ≤ C) :
    (F.comap C.val).map C.val = F := by
  refine le_antisymm ?_ (fun x hx => Subalgebra.mem_map.mpr ⟨(⟨x,h hx⟩ : C),hx,rfl⟩)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Subalgebra.mem_map.mp hx
  exact hy

private theorem comap_map (C : Subalgebra R (∀ i, B i)) (U : Subalgebra R C) :
    (U.map C.val).comap C.val = U := by
  apply SetLike.ext
  intro x
  rw [Subalgebra.mem_comap,Subalgebra.mem_map]
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (show y = x from Subtype.ext he) ▸ hy

private theorem map_same (U : Subalgebra R (compatible A))
    (h : Full (singleSite (compatible A)) U) :
    SameProper (U.map (compatible A).val) A := by
  apply sameProper_iff.mpr
  refine le_antisymm ?_ ((full_iff_compatible _ _).mp h)
  intro x hx i
  obtain ⟨_,hy,e⟩ := hx i
  obtain ⟨u,_,rfl⟩ := Subalgebra.mem_map.mp hy
  obtain ⟨y,hy,g⟩ := u.property i
  exact ⟨y,hy,fun j hj => (g j hj).trans (e j hj)⟩

/-- Passing inside the maximal compatible algebra loses no information. -/
def inside (A : Subalgebra R (∀ i, B i)) :
    {U : Subalgebra R (compatible A) // Full (singleSite (compatible A)) U} ≃o
    {F : Subalgebra R (∀ i, B i) // SameProper F A} where
  toFun U := ⟨_,map_same U.val U.property⟩
  invFun F := ⟨F.val.comap (compatible A).val,by
    have e := sameProper_iff.mp F.property
    have h : F.val ≤ compatible A := (le_compatible F.val).trans_eq e
    rw [full_iff_compatible,map_comap _ h,e]⟩
  left_inv U := Subtype.ext (comap_map _ _)
  right_inv F := Subtype.ext (map_comap _
    ((le_compatible F.val).trans_eq (sameProper_iff.mp F.property)))
  map_rel_iff' := by
    intro U V
    change U.val.map _ ≤ V.val.map _ ↔ U.val ≤ V.val
    refine ⟨?_,Subalgebra.map_mono⟩
    intro h x hx
    have he := h (Subalgebra.mem_map.mpr ⟨x,hx,rfl⟩)
    have hinside : x ∈ (V.val.map (compatible A).val).comap (compatible A).val := he
    rwa [comap_map] at hinside

/-- The entire fibre of all proper restriction maps. -/
def properClassification (A : Subalgebra R (∀ i, B i))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {K : Submodule (compatible A) Ω[↥(compatible A)⁄R] //
        Admissible (singleSite (compatible A)) K} ≃o
      {F : Subalgebra R (∀ i, B i) // SameProper F A} :=
  (classification R (disjoint_singleSite (compatible A)) hij hik hjk).trans (inside A)

/-- A marked response adds exactly one incidence condition on K. -/
theorem marked_iff (A : Subalgebra R (∀ i, B i)) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (K : Submodule (compatible A) Ω[↥(compatible A)⁄R])
    (hk : Admissible (singleSite (compatible A)) K) (x : compatible A) :
    x.val ∈ (properClassification A hij hik hjk ⟨K,hk⟩).val ↔ D R (compatible A) x ∈ K := by
  change x ∈ ((equations K).map (compatible A).val).comap (compatible A).val ↔ _
  rw [comap_map,mem_equations]

/-- If all sites are copies of the base, each coordinate gives the entire
action on the discrepancy module. -/
theorem eval_action {C : Subalgebra R (ι → R)} {K : Submodule C Ω[↥C⁄R]}
    (hk : Admissible (singleSite C) K) (x : C) (i : ι) (v : Ω[↥C⁄R] ⧸ K) :
    x • v = x.val i • v := by
  obtain ⟨z,hz,rfl⟩ := realize_at hk i v
  have he : x*z = x.val i • z := by
    apply Subtype.ext
    funext j
    change x.val j * z.val j = x.val i * z.val j
    by_cases hj : j = i
    · rw [hj]
    · rw [hz j hj,mul_zero,mul_zero]
  have hv : K.mkQ (z • D R C x) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hk.1 i _ hz _
  have hx := congrArg (differential K) he
  rw [map_smul,differential_apply,Derivation.leibniz,map_add,hv,add_zero,map_smul] at hx
  exact hx

/-- The discrepancy lives only on the locus where all sites agree. -/
theorem difference_kills {C : Subalgebra R (ι → R)} {K : Submodule C Ω[↥C⁄R]}
    (hk : Admissible (singleSite C) K) (x : C) (i j : ι) (v : Ω[↥C⁄R] ⧸ K) :
    (x.val i - x.val j) • v = 0 := by
  rw [sub_smul,← eval_action hk x i,← eval_action hk x j,sub_self]

end
end HTGeometry.ConstraintRelativity.Restrictions
