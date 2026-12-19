import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorConjugacy

/-!
# Maps of configurations are relative multipliers

For a finite-dimensional joint law A, put all scalar experiments in
A*. Each site gives a subspace of A* with its own local multiplications.
Maps L* → A* preserving those subspaces and intertwining their local
actions are precisely the transposes of multiplications taking A to L.
Composition multiplies the coefficients. A map onto every site exists
precisely when A is contained in L.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

def Separates (π : (i : ι) → B →ₐ[k] D i) : Prop :=
  ∀ a b, (∀ i, π i a = π i b) → a = b

def Full (π : (i : ι) → B →ₐ[k] D i) (A : Subalgebra k B) : Prop :=
  ∀ i y, ∃ a : A, π i a.val = y

def localMap (π : (i : ι) → B →ₐ[k] D i) (A : Subalgebra k B) (i : ι) :
    A →ₗ[k] D i := (π i).toLinearMap.comp A.val.toLinearMap

/-- Pull a scalar question on a site back to the entire law. -/
def view (π : (i : ι) → B →ₐ[k] D i) (A : Subalgebra k B) (i : ι) :
    Dual k (D i) →ₗ[k] Dual k A := (localMap π A i).dualMap

theorem at_view (i : ι) (f : Dual k (D i)) (a : A) :
    view π A i f a = f (π i a.val) := rfl

def site (π : (i : ι) → B →ₐ[k] D i) (A : Subalgebra k B) (i : ι) :=
  LinearMap.range (view π A i)

theorem view_injective (h : Full π A) (i : ι) : Function.Injective (view π A i) :=
  LinearMap.dualMap_injective_of_surjective (f := localMap π A i) (h i)

def times {R : Type*} [CommRing R] [Algebra k R] (x : R) (f : Dual k R) : Dual k R :=
  (LinearMap.mul k R x).dualMap f

theorem times_apply {R : Type*} [CommRing R] [Algebra k R] (x : R) (f : Dual k R) (y : R) :
    times x f y = f (x*y) := rfl

theorem times_one {R : Type*} [CommRing R] [Algebra k R] (f : Dual k R) : times 1 f = f := by
  ext y;rw [times_apply,one_mul]

/-- A local image and all its translates must come from the same
scalar question. At x=1 this already implies preservation of sites. -/
def Respects (π : (i : ι) → B →ₐ[k] D i) (T : Dual k L →ₗ[k] Dual k A) : Prop :=
  ∀ i (f : Dual k (D i)), ∃ g, ∀ x, T (view π L i (times x f)) = view π A i (times x g)

/-- The relative multiplier space, often written (L : A). -/
def colon (L A : Subalgebra k B) : Submodule k B where
  carrier := {c | ∀ a : A, c * a.val ∈ L}
  zero_mem' a := by rw [zero_mul];exact L.zero_mem
  add_mem' hx hy a := by rw [add_mul];exact L.add_mem (hx a) (hy a)
  smul_mem' c _ hx a := by rw [smul_mul_assoc];exact L.smul_mem (hx a) c

def byScalar (c : colon L A) : A →ₗ[k] L where
  toFun a := ⟨_,c.property a⟩
  map_add' a b := Subtype.ext (mul_add c.val a.val b.val)
  map_smul' r a := Subtype.ext (mul_smul_comm r c.val a.val)

def arrow (c : colon L A) : Dual k L →ₗ[k] Dual k A := (byScalar c).dualMap

theorem arrow_apply (c : colon L A) (z : Dual k L) (a : A) :
    arrow c z a = z (byScalar c a) := rfl

theorem arrow_on_site (c : colon L A) (i : ι) (f : Dual k (D i)) :
    arrow c (view π L i f) = view π A i (times (π i c.val) f) := by
  ext a
  rw [arrow_apply,at_view,at_view,times_apply]
  exact congrArg f (map_mul (π i) c.val a.val)

theorem arrow_respects (π : (i : ι) → B →ₐ[k] D i) (c : colon L A) :
    Respects π (arrow c) := by
  intro i f
  refine ⟨times (π i c.val) f,?_⟩
  intro x
  rw [arrow_on_site]
  congr 1
  ext y
  rw [times_apply,times_apply,times_apply,times_apply,mul_left_comm]

def composite (c : colon L A) (b : colon H L) : colon H A :=
  ⟨c.val*b.val,fun a => by
    rw [mul_comm c.val,mul_assoc]
    exact b.property (byScalar c a)⟩

theorem composition (c : colon L A) (b : colon H L) :
    (arrow c).comp (arrow b) = arrow (composite c b) := by
  ext z a
  rw [LinearMap.comp_apply,arrow_apply,arrow_apply,arrow_apply]
  apply congrArg
  apply Subtype.ext
  change b.val * (c.val*a.val) = c.val*b.val*a.val
  rw [← mul_assoc,mul_comm b.val]

section
variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem dual_ext {x y : X} (h : ∀ f : Dual k X, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [map_sub,h,sub_self]

variable [FiniteDimensional k Y]

def transpose (T : Dual k Y →ₗ[k] Dual k X) (x : X) : Y :=
  (evalEquiv k Y).symm (T.dualMap (Dual.eval k X x))

theorem transpose_eval (T : Dual k Y →ₗ[k] Dual k X) (x : X) (f : Dual k Y) :
    f (transpose T x) = T f x := by
  have he := LinearMap.congr_fun ((evalEquiv k Y).apply_symm_apply
    (T.dualMap (Dual.eval k X x))) f
  exact he
end

theorem arrow_injective : Function.Injective (arrow (L := L) (A := A)) := by
  intro b c h
  have he : byScalar b 1 = byScalar c 1 :=
    dual_ext (k := k) fun f => LinearMap.congr_fun (LinearMap.congr_fun h f) 1
  apply Subtype.ext
  have hb := congrArg Subtype.val he
  change b.val * 1 = c.val * 1 at hb
  rwa [mul_one,mul_one] at hb

variable [FiniteDimensional k L] {T : Dual k L →ₗ[k] Dual k A}

theorem pointwise (h : Respects π T) (i : ι) (a : A) :
    π i (transpose T a).val = π i (transpose T 1).val * π i a.val := by
  apply dual_ext (k := k)
  intro f
  obtain ⟨g,hg⟩ := h i f
  have he := hg 1
  rw [times_one,times_one] at he
  have hx := LinearMap.congr_fun (hg (π i a.val)) 1
  rw [← transpose_eval,at_view,times_apply,at_view,times_apply,
    Subalgebra.coe_one,map_one,mul_one,mul_comm] at hx
  rw [← at_view (π := π) (A := L) i f,transpose_eval,he,at_view,hx]

theorem maps (hs : Separates π) :
    Respects π T ↔ ∃! c : colon L A, T = arrow c := by
  constructor
  · intro h
    have he (a : A) : (transpose T a).val = (transpose T 1).val * a.val := by
      apply hs
      intro i
      rw [map_mul,pointwise h]
    let c : colon L A := ⟨(transpose T 1).val,fun a => he a ▸ (transpose T a).property⟩
    have ht : T = arrow c := by
      ext f a
      rw [← transpose_eval,arrow_apply]
      exact congrArg f (Subtype.ext (he a))
    exact ⟨c,ht,fun b hb => arrow_injective (hb.symm.trans ht)⟩
  · rintro ⟨c,rfl,_⟩
    exact arrow_respects π c

def Covers (π : (i : ι) → B →ₐ[k] D i) (T : Dual k L →ₗ[k] Dual k A) : Prop :=
  ∀ i, site π A i ≤ (site π L i).map T

omit [FiniteDimensional k L] in
/-- Being onto at a site tests cancellation by the multiplier
in that site algebra. -/
theorem regular (hA : Full π A) (c : colon L A) (hc : Covers π (arrow c)) (i : ι) :
    Function.Injective (fun x => π i c.val * x) := by
  intro x y he
  apply dual_ext (k := k)
  intro f
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := hc i (show view π A i f ∈ site π A i from ⟨f,rfl⟩)
  rw [arrow_on_site] at hg
  rw [← view_injective hA i hg,times_apply,times_apply]
  exact congrArg g he

theorem inclusion (hs : Separates π) (hA : Full π A) :
    (∃ T : Dual k L →ₗ[k] Dual k A, Respects π T ∧ Covers π T) ↔ A ≤ L := by
  constructor
  · rintro ⟨T,hT,hc⟩
    obtain ⟨c,rfl,_⟩ := (maps hs).mp hT
    have hi : Function.Injective (fun b : B => c.val*b) := by
      intro x y he
      apply hs
      intro i
      apply regular hA c hc i
      exact (map_mul (π i) _ _).symm.trans ((congrArg (π i) he).trans (map_mul (π i) _ _))
    have hm : c.val ∈ L := by simpa only [Subalgebra.coe_one,mul_one] using c.property 1
    let C : L := ⟨c.val,hm⟩
    have he : Function.Injective (LinearMap.mul k L C) :=
      fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
    intro a ha
    obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp he) (byScalar c ⟨a,ha⟩)
    have hx : b.val = a := hi (congrArg Subtype.val hb)
    exact hx ▸ b.property
  · intro h
    let c : colon L A := ⟨1,fun a => by rw [one_mul];exact h a.property⟩
    refine ⟨arrow c,arrow_respects π c,?_⟩
    rintro i _ ⟨f,rfl⟩
    refine ⟨_,⟨f,rfl⟩,?_⟩
    rw [arrow_on_site,show c.val = 1 from rfl,map_one,times_one]

omit [FiniteDimensional k L] in
/-- Endomorphisms recover all multipliers of the law. -/
theorem endomorphisms [FiniteDimensional k A] (hs : Separates π)
    (T : End k (Dual k A)) :
    Respects π T ↔ ∃ a : A, T = (LinearMap.mul k A a).dualMap := by
  constructor
  · intro h
    obtain ⟨c,rfl,_⟩ := (maps hs).mp h
    have hm : c.val ∈ A := by simpa only [Subalgebra.coe_one,mul_one] using c.property 1
    exact ⟨⟨_,hm⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact arrow_respects π (L := A) (A := A) ⟨a.val,fun b => (a*b).property⟩

omit [FiniteDimensional k L] in
/-- Only the marked local actions are given. They determine membership
of each tuple in the original embedded law. -/
theorem reconstruct [FiniteDimensional k A] (hs : Separates π) (b : B) :
    b ∈ A ↔ ∃ T : End k (Dual k A), ∀ i (f : Dual k (D i)),
      T (view π A i f) = view π A i (times (π i b) f) := by
  constructor
  · intro hb
    exact ⟨arrow (A := A) (L := A) ⟨b,fun a => A.mul_mem hb a.property⟩,fun i f =>
      arrow_on_site _ i f⟩
  · rintro ⟨T,hT⟩
    have he : (transpose T 1).val = b := by
      apply hs
      intro i
      apply dual_ext (k := k)
      intro f
      rw [← at_view (π := π) (A := A) i f,transpose_eval,hT,at_view,times_apply,
        Subalgebra.coe_one,map_one,mul_one]
    exact he ▸ (transpose T 1).property

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
