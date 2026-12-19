import GaloisForLFunctions.HilbertMetric.Kernels.ExtensionsOfForms

/-!
# Parametrizing all orthogonal completions

Restriction to the orthogonal complement identifies the pointwise
stabilizer with the full isometry group of that complement. Composing
with one completion then gives all completions without repetitions.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

open LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}

def restrictChange (b : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V)
    (g : Fixing b W) : Motion (b.restrict (b.orthogonal W)) := by
  let A := b.orthogonal W
  have e (x : A) : g.val x ∈ A := by
    intro w hw
    calc
      _ = b (g.val w) (g.val x) := by rw [g.property.2 w hw]
      _ = b w x := g.property.1 _ _
      _ = 0 := x.property w hw
  exact ⟨(g.val.comp A.subtype).codRestrict A e,fun x y => g.property.1 _ _⟩

theorem change_value (g : Fixing b W) (z : b.orthogonal W) :
    ((restrictChange b W g).val z).val = g.val z.val := rfl

variable [FiniteDimensional ℝ V]

theorem restriction_bijective (hs : ∀ x y, b x y = b y x) (hd : ∀ x, b x x = 0 → x = 0)
    (W : Submodule ℝ V) : Function.Bijective (restrictChange b W) := by
  constructor
  · intro u v he
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨w,hw,z,hz,rfl⟩ := parts hs hd W x
    rw [map_add,map_add,u.property.2 _ hw,v.property.2 _ hw]
    have ha := congrArg (fun f : Motion (b.restrict (b.orthogonal W)) =>
      (f.val ⟨z,hz⟩).val) he
    exact congrArg (w + ·) ha
  intro u
  let S : Set (V × V) :=
    {p | (∃ w ∈ W, (w,w) = p) ∨ (∃ z : b.orthogonal W, (z.val,(u.val z).val) = p)}
  have hp : ∀ x ∈ S, ∀ y ∈ S, b x.1 y.1 = b x.2 y.2 := by
    rintro _ (⟨w,hw,rfl⟩|⟨z,rfl⟩) _ (⟨v,hv,rfl⟩|⟨t,rfl⟩)
    · rfl
    · exact (t.property w hw).trans ((u.val t).property w hw).symm
    · exact (hs _ _).trans (((z.property v hv).trans ((u.val z).property v hv).symm).trans (hs _ _))
    · exact (u.property z t).symm
  obtain ⟨f,hf,he⟩ := complete hs hd hp
  have hw (x : V) (hx : x ∈ W) : f x = x := he (x,x) (Or.inl ⟨x,hx,rfl⟩)
  refine ⟨⟨f,hf,hw⟩,Subtype.ext (LinearMap.ext fun z => Subtype.ext ?_)⟩
  exact he (z.val,(u.val z).val) (Or.inr ⟨z,rfl⟩)

def choices (hs : ∀ x y, b x y = b y x) (hd : ∀ x, b x x = 0 → x = 0)
    (W : Submodule ℝ V) {f : End ℝ V} (hf : Keeps b f) :
    Extensions b W f ≃ Motion (b.restrict (b.orthogonal W)) :=
  (translate W hf hd).symm.trans (Equiv.ofBijective _ (restriction_bijective hs hd W))

end Memory

end
end HilbertMetric.PolynomialFrame
