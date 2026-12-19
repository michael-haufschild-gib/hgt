import GaloisForLFunctions.HTGeometry.ConstraintRelativity.OverlapIdeals

/-!
# When two readings determine all the others

Prescribe the image of every pair to be the congruence relation
modulo I in a commutative ring R, and include the diagonal R.
With a third site present, determination by two sites forces I² = 0.
Every such joint law is specified by points in End_R(I) with two
points fixed at zero and one. Every difference between distinct
points must be surjective. The determining pairs are precisely the
ones with invertible difference.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Pairs
variable {R : Type*} [CommRing R] {I : Ideal R} {A : Subalgebra R (ι → R)}
  {o e l i j : ι} {p q : ι → End R I}

def SamePairs (I : Ideal R) (A : Subalgebra R (ι → R)) :=
  ∀ i j, i ≠ j → ∀ x y : R,
    (∃ a ∈ A, a i = x ∧ a j = y) ↔ y-x ∈ I

def Determines (A : Subalgebra R (ι → R)) (o e : ι) :=
  ∀ a ∈ A, a o = 0 → a e = 0 → a = 0

def SquareZero (I : Ideal R) := ∀ x ∈ I, ∀ y ∈ I, x*y = 0

def Normal (p : ι → End R I) (o e : ι) :=
  p o = 0 ∧ p e = 1 ∧ ∀ i j, i ≠ j → Function.Surjective (p j - p i)

def value (p : ι → End R I) (x : R) (d : I) (i : ι) : R := x + (p i d).val

def family (p : ι → End R I) : Set (ι → R) := {a | ∃ x d, value p x d = a}

theorem first (h : p o = 0) (x : R) (d : I) : value p x d o = x := by
  rw [value,h,LinearMap.zero_apply,Submodule.coe_zero,add_zero]

theorem second (h : p e = 1) (x : R) (d : I) : value p x d e = x + d.val := by
  rw [value,h,End.one_apply]

theorem difference (p : ι → End R I) (i j : ι) (x : R) (d : I) :
    value p x d j - value p x d i = ((p j - p i) d).val := by
  rw [value,value,add_sub_add_left_eq_sub,LinearMap.sub_apply,Submodule.coe_sub]

theorem square (h : SamePairs I A) (ha : Determines A o e) (ho : o ≠ l) (he : e ≠ l) :
    SquareZero I := by
  intro x hx y hy
  obtain ⟨a,ha',hao,hal⟩ := (h o l ho 0 x).mpr (by rwa [sub_zero])
  obtain ⟨b,hb,hbe,hbl⟩ := (h e l he 0 y).mpr (by rwa [sub_zero])
  have h0 := ha _ (A.mul_mem ha' hb)
    (by rw [Pi.mul_apply,hao,zero_mul]) (by rw [Pi.mul_apply,hbe,mul_zero])
  have hh := congrFun h0 l
  rwa [Pi.mul_apply,Pi.zero_apply,hal,hbl] at hh

theorem ext (h : Determines A o e) {a b : ι → R} (ha : a ∈ A) (hb : b ∈ A)
    (ho : a o = b o) (he : a e = b e) : a = b :=
  sub_eq_zero.mp (h _ (A.sub_mem ha hb) (sub_eq_zero.mpr ho) (sub_eq_zero.mpr he))

theorem family_unique (hp : p o = 0) (hp' : p e = 1) (hq : q o = 0) (hq' : q e = 1)
    (h : family p ⊆ family q) : p = q := by
  funext i
  apply LinearMap.ext
  intro d
  obtain ⟨x,c,hc⟩ := h (show value p 0 d ∈ family p from ⟨_,_,rfl⟩)
  have he := congrFun hc o
  rw [first hq,first hp] at he
  subst x
  have hd := congrFun hc e
  rw [second hq',second hp',zero_add,zero_add] at hd
  have hcd : c = d := Subtype.ext hd
  subst c
  have hi := congrFun hc i
  rw [value,value,zero_add,zero_add] at hi
  exact Subtype.ext hi.symm

/-- The normalized local value maps come from varying only the
second reading. The uniqueness of a lift supplies linearity. -/
theorem directions (h : SamePairs I A) (ha : Determines A o e) (hne : o ≠ e) :
    ∃! p : ι → End R I, Normal p o e ∧ (A : Set (ι → R)) = family p := by
  have hs (d : I) : ∃ a ∈ A, a o = 0 ∧ a e = d.val :=
    (h o e hne 0 d.val).mpr (by rw [sub_zero];exact d.property)
  choose z hz ho he using hs
  have hd (i : ι) (d : I) : z d i ∈ I := by
    by_cases hi : o = i
    · subst i; rw [ho];exact I.zero_mem
    · have hr := (h o i hi _ _).mp ⟨_,hz d,rfl,rfl⟩
      rwa [ho,sub_zero] at hr
  have hadd (c d : I) : z (c+d) = z c + z d :=
    ext ha (hz _) (A.add_mem (hz _) (hz _))
      (by rw [Pi.add_apply,ho,ho,ho,zero_add])
      (by rw [Pi.add_apply,he,he,he,Submodule.coe_add])
  have hmul (r : R) (d : I) : z (r • d) = r • z d :=
    ext ha (hz _) (A.smul_mem (hz _) _)
      (by rw [Pi.smul_apply,ho,ho,smul_zero]) (by rw [Pi.smul_apply,he,he,Submodule.coe_smul])
  let p (i : ι) : End R I := {
    toFun d := ⟨z d i,hd i d⟩
    map_add' c d := Subtype.ext (congrFun (hadd c d) i)
    map_smul' r d := Subtype.ext (congrFun (hmul r d) i) }
  have hp : p o = 0 := LinearMap.ext fun d => Subtype.ext (ho d)
  have hp' : p e = 1 := LinearMap.ext fun d => Subtype.ext (he d)
  have hv (x : R) (d : I) : value p x d ∈ A := A.add_mem (A.algebraMap_mem x) (hz d)
  have hf : (A : Set (ι → R)) = family p := by
    apply Set.ext
    intro a
    constructor
    · intro hu
      let d : I := ⟨a e - a o,(h o e hne _ _).mp ⟨a,hu,rfl,rfl⟩⟩
      refine ⟨a o,d,ext ha (hv _ _) hu (first hp _ _) ?_⟩
      rw [second hp']
      exact add_sub_cancel _ _
    · rintro ⟨_,_,rfl⟩
      exact hv _ _
  refine ⟨p,⟨⟨hp,hp',?_⟩,hf⟩,?_⟩
  · intro i j hij d
    obtain ⟨a,ha',h0,h1⟩ := (h i j hij 0 d.val).mpr (by rw [sub_zero];exact d.property)
    obtain ⟨x,c,rfl⟩ := (show a ∈ family p by rw [← hf];exact ha')
    refine ⟨c,Subtype.ext ?_⟩
    rw [← difference,h0,h1,sub_zero]
  · rintro q ⟨⟨h0,h1,_⟩,hq⟩
    exact family_unique h0 h1 hp hp' (hq.symm.trans hf).subset

theorem value_add (p : ι → End R I) (x y : R) (c d : I) :
    value p (x+y) (c+d) = value p x c + value p y d := by
  funext i
  rw [value,map_add,Submodule.coe_add,Pi.add_apply,value,value,add_add_add_comm]

theorem value_mul (h : SquareZero I) (p : ι → End R I) (x y : R) (c d : I) :
    value p (x*y) (x • d + y • c) = value p x c * value p y d := by
  funext i
  rw [value,map_add,map_smul,map_smul,Submodule.coe_add,Submodule.coe_smul,Submodule.coe_smul,
    smul_eq_mul,smul_eq_mul,Pi.mul_apply,value,value,add_mul,mul_add,mul_add,
    h _ (p i c).property _ (p i d).property,add_zero,mul_comm (p i c).val y,add_assoc]

theorem value_constant (p : ι → End R I) (x : R) : value p x 0 = fun _ => x :=
  funext fun _ => by rw [value,map_zero,Submodule.coe_zero,add_zero]

def law (h : SquareZero I) (p : ι → End R I) : Subalgebra R (ι → R) where
  carrier := family p
  zero_mem' := ⟨0,0,value_constant _ _⟩
  one_mem' := ⟨1,0,value_constant _ _⟩
  algebraMap_mem' x := ⟨x,0,value_constant _ _⟩
  add_mem' := by
    rintro _ _ ⟨x,c,rfl⟩ ⟨y,d,rfl⟩
    exact ⟨_,_,value_add _ _ _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨x,c,rfl⟩ ⟨y,d,rfl⟩
    exact ⟨_,_,value_mul h _ _ _ _ _⟩

theorem pair (h : SquareZero I) (p : ι → End R I)
    {i j : ι} (hs : Function.Surjective (p j - p i)) (x y : R) :
    (∃ a ∈ law h p, a i = x ∧ a j = y) ↔ y-x ∈ I := by
  constructor
  · rintro ⟨_,⟨u,d,rfl⟩,rfl,rfl⟩
    rw [difference]
    exact Subtype.property _
  · intro hx
    obtain ⟨d,hd⟩ := hs ⟨_,hx⟩
    let u := x - (p i d).val
    have h0 : value p u d i = x := sub_add_cancel _ _
    have h1 : value p u d j - value p u d i = y-x := by rw [difference,hd]
    rw [h0] at h1
    exact ⟨_,⟨u,d,rfl⟩,h0,by rw [← sub_add_cancel (value p u d j) x,h1,sub_add_cancel]⟩

theorem determined (h : SquareZero I) (hp : Normal p o e) (i j : ι) :
    Determines (law h p) i j ↔ Function.Injective (p j - p i) := by
  constructor
  · intro hd
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro c hc
    let x := -(p i c).val
    have h0 : value p x c i = 0 := neg_add_cancel _
    have h1 := difference p i j x c
    rw [LinearMap.mem_ker.mp hc,Submodule.coe_zero,h0,sub_zero] at h1
    have he := hd _ ⟨x,c,rfl⟩ h0 h1
    apply Subtype.ext
    have hx := congrFun he o
    rw [first hp.1,Pi.zero_apply] at hx
    have h' := congrFun he e
    rw [second hp.2.1,hx,zero_add] at h'
    exact h'
  · rintro hi _ ⟨x,c,rfl⟩ h0 h1
    have hc : c = 0 := by
      apply hi
      apply Subtype.ext
      rw [← difference,h0,h1,sub_zero,map_zero,Submodule.coe_zero]
    subst c
    rw [value_constant] at h0 ⊢
    exact funext fun _ => h0

theorem classification (hne : o ≠ e) (ho : o ≠ l) (he : e ≠ l) :
    SamePairs I A ∧ Determines A o e ↔
      ∃ (h : SquareZero I), ∃! p : ι → End R I, Normal p o e ∧ A = law h p := by
  constructor
  · rintro ⟨h,ha⟩
    exact ⟨square h ha ho he,by
      obtain ⟨p,⟨hp,hp'⟩,hu⟩ := directions h ha hne
      exact ⟨p,⟨hp,SetLike.coe_injective hp'⟩,fun q hq => hu q
        ⟨hq.1,congrArg SetLike.coe hq.2⟩⟩⟩
  · rintro ⟨h,p,⟨hp,rfl⟩,_⟩
    refine ⟨fun i j hij => pair h p (hp.2.2 i j hij),(determined h hp o e).mpr ?_⟩
    rw [hp.1,hp.2.1,sub_zero]
    exact fun _ _ hx => hx

end Pairs

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
