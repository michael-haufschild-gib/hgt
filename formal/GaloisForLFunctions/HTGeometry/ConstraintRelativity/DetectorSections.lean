import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorTangents

/-!
# Recovering embedded algebras from a single missing line

The discarded direction δ has square zero, and the known algebra A
acts on it by a character ε. All subalgebras transverse to that line
with the same image modulo the line are graphs of point derivations.
A further marked direction excludes exactly one affine equation.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]

variable {A L : Subalgebra k B} {δ y : B} {ε : A →ₐ[k] k}

/-- The space of data before distinguishing the last direction. -/
def layer (A : Subalgebra k B) (δ : B) := A.toSubmodule ⊔ Submodule.span k {δ}

/-- All embedded refinements at this step. -/
abbrev Refinements (A : Subalgebra k B) (δ : B) :=
  {L : Subalgebra k B // δ ∉ L ∧ layer L δ = layer A δ}

def point (δ : B) (a : A) (c : k) := a.val + c • δ

theorem in_layer : y ∈ layer A δ ↔ ∃ (a : A) (c : k), point δ a c = y := by
  rw [layer,Submodule.mem_sup]
  constructor
  · rintro ⟨b,hb,w,hw,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨⟨b,hb⟩,c,rfl⟩
  · rintro ⟨a,c,rfl⟩
    exact ⟨a,a.property,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩

theorem drop (hδ : δ ∉ L) {c : k} (hc : c • δ ∈ L) : c = 0 := by
  by_contra he
  exact hδ (by simpa only [inv_smul_smul₀ he] using L.smul_mem hc c⁻¹)

theorem point_unique (hδ : δ ∉ A) (a b : A) (c d : k)
    (h : point δ a c = point δ b d) : a = b ∧ c = d := by
  have he : (c-d) • δ = b.val - a.val := by
    rw [sub_smul]
    unfold point at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,h])
  have e := sub_eq_zero.mp (drop (c := c-d) hδ (by rw [he]; exact A.sub_mem b.property a.property))
  unfold point at h
  rw [e] at h
  exact ⟨Subtype.ext (add_right_cancel h),e⟩

theorem point_add (δ : B) (a b : A) (c d : k) :
    point δ (a+b) (c+d) = point δ a c + point δ b d := by
  rw [point,Subalgebra.coe_add,add_smul,add_add_add_comm]
  rfl

theorem point_smul (δ : B) (a : A) (c d : k) :
    point δ (c • a) (c*d) = c • point δ a d := by
  rw [point,point,Subalgebra.coe_smul,mul_smul,smul_add]

theorem point_mul (hn : δ*δ = 0) (he : ∀ a : A, a.val*δ = ε a • δ)
    (a b : A) (c d : k) :
    point δ (a*b) (ε a*d + ε b*c) = point δ a c * point δ b d := by
  rw [point,point,point,Subalgebra.coe_mul,add_mul,mul_add,mul_add,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,hn,smul_zero,smul_zero,add_zero,
    mul_comm δ b.val,he,he,add_smul,mul_smul,mul_smul,
    smul_comm d (ε a),smul_comm c (ε b),add_assoc]

def sectionMap (hn : δ*δ = 0) (he : ∀ a : A, a.val*δ = ε a • δ) (d : tangent ε) :
    A →ₐ[k] B where
  toFun := fun a => point δ a (d.val a)
  map_one' := by rw [point,at_one d.property,zero_smul,add_zero]; rfl
  map_mul' a b := by rw [d.property a b,point_mul hn he]
  map_zero' := by rw [point,map_zero,zero_smul,add_zero]; rfl
  map_add' a b := by rw [map_add,point_add]
  commutes' c := by
    have h : d.val (algebraMap k A c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,at_one d.property,smul_zero]
    rw [point,h,zero_smul,add_zero,Subalgebra.coe_algebraMap]

variable (hδ : δ ∉ A) (hn : δ*δ = 0) (he : ∀ a : A, a.val*δ = ε a • δ)

def graph (d : tangent ε) := (sectionMap hn he d).range

include hδ in
theorem graph_point (d : tangent ε) (a : A) (c : k) :
    point δ a c ∈ graph hn he d ↔ d.val a = c := by
  rw [graph,AlgHom.mem_range]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨rfl,e⟩ := point_unique hδ b a _ _ h
    exact e
  · exact fun h => ⟨a,by rw [← h];rfl⟩

def presentation (hδ : δ ∉ A) (d : tangent ε) : A ≃ₐ[k] graph hn he d :=
  AlgEquiv.ofInjective (sectionMap hn he d)
    (fun a b h => (point_unique hδ a b _ _ h).1)

include hδ in
theorem excludes (d : tangent ε) : δ ∉ graph hn he d := by
  have e := graph_point hδ hn he d 0 1
  rw [point,one_smul,Subalgebra.coe_zero,zero_add,map_zero] at e
  exact mt e.mp zero_ne_one

theorem common_layer (d : tangent ε) : layer (graph hn he d) δ = layer A δ := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro _ ⟨a,rfl⟩
    exact in_layer.mpr ⟨a,_,rfl⟩
  · refine sup_le ?_ le_sup_right
    intro x hx
    let a : A := ⟨x,hx⟩
    apply in_layer.mpr
    refine ⟨⟨sectionMap hn he d a,⟨a,rfl⟩⟩,-d.val a,?_⟩
    change (x+d.val a • δ) + (-d.val a) • δ = x
    rw [neg_smul,add_neg_cancel_right]

theorem unique_component (h : δ ∉ L) {a : A} {c d : k}
    (hc : point δ a c ∈ L) (hd : point δ a d ∈ L) : c = d := by
  apply sub_eq_zero.mp
  apply drop h
  simpa only [point,sub_smul,add_sub_add_left_eq_sub] using L.sub_mem hc hd

include hn he in
theorem section_exists (l : Refinements A δ) :
    ∃ d : tangent ε, ∀ a, point δ a (d.val a) ∈ l.val := by
  have e (a : A) : ∃ c, point δ a c ∈ l.val := by
    have h : a.val ∈ layer l.val δ := by rw [l.property.2];exact Submodule.mem_sup_left a.property
    obtain ⟨b,c,hc⟩ := in_layer.mp h
    refine ⟨-c,?_⟩
    rw [point,← hc,point,neg_smul,add_neg_cancel_right]
    exact b.property
  choose f hf using e
  let d : Dual k A :=
    { toFun := f
      map_add' := fun a b => unique_component l.property.1 (hf (a+b))
        (by rw [point_add]; exact l.val.add_mem (hf a) (hf b))
      map_smul' := fun c a => unique_component l.property.1 (hf (c • a))
        (by change point δ (c • a) (c*f a) ∈ l.val
            rw [point_smul]
            exact l.val.smul_mem (hf a) c) }
  refine ⟨⟨d,?_⟩,hf⟩
  intro a b
  apply unique_component l.property.1 (hf _)
  rw [point_mul hn he]
  exact l.val.mul_mem (hf a) (hf b)


def refineLaw (hδ : δ ∉ A) (d : tangent ε) : Refinements A δ :=
  ⟨graph hn he d,excludes hδ hn he d,common_layer hn he d⟩

theorem bijective : Function.Bijective (refineLaw hn he hδ) := by
  constructor
  · intro d f e
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    have hh : graph hn he d = graph hn he f := congrArg Subtype.val e
    apply (graph_point hδ hn he d a _).mp
    rw [hh,graph_point hδ hn he]
  · intro l
    obtain ⟨d,hd⟩ := section_exists hn he l
    refine ⟨d,Subtype.ext (SetLike.ext fun y => ?_)⟩
    change y ∈ graph hn he d ↔ y ∈ l.val
    constructor
    · rintro ⟨a,rfl⟩
      exact hd a
    · intro hy
      have h : y ∈ layer A δ := by rw [← l.property.2];exact Submodule.mem_sup_left hy
      obtain ⟨a,c,rfl⟩ := in_layer.mp h
      exact (graph_point hδ hn he d a c).mpr (unique_component l.property.1 (hd a) hy)

/-- One parametrization of the whole fibre, without identifying
different embeddings of isomorphic algebras. -/
def sections (hδ : δ ∉ A) : tangent ε ≃ Refinements A δ :=
  Equiv.ofBijective _ (bijective hδ hn he)

theorem layer_point (h : δ ∉ L) (hy : y ∈ layer L δ) :
    layer L y = layer L δ ↔ y ∉ L := by
  have hd : δ ∈ layer L δ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,one_smul k δ⟩)
  constructor
  · intro he hm
    rw [← he,layer,sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)] at hd
    exact h hd
  · intro hm
    obtain ⟨a,c,rfl⟩ := in_layer.mp hy
    have hc : c ≠ 0 := by
      intro e
      rw [point,e,zero_smul,add_zero] at hm
      exact hm a.property
    refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (in_layer.mpr ⟨a,c,rfl⟩))) (sup_le le_sup_left
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
    let P := layer L (point δ a c)
    have he : point δ a c ∈ P := Submodule.mem_sup_right
      (Submodule.mem_span_singleton.mpr ⟨1,one_smul k _⟩)
    have ha : a.val ∈ P := Submodule.mem_sup_left a.property
    have h' := P.smul_mem c⁻¹ (P.sub_mem he ha)
    rw [point,add_sub_cancel_left,inv_smul_smul₀ hc] at h'
    exact h'

include hδ in
theorem proper_iff (d : tangent ε) (a : A) (c : k) :
    layer (graph hn he d) (point δ a c) = layer A δ ↔ d.val a ≠ c := by
  have hl := common_layer hn he d
  have hx : point δ a c ∈ layer (graph hn he d) δ := by rw [hl];exact in_layer.mpr ⟨a,c,rfl⟩
  rw [← hl,layer_point (excludes hδ hn he d) hx,graph_point hδ hn he]

end
end HTGeometry.ConstraintRelativity.Detector
