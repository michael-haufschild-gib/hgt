import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeCohomologyTheory

/-! Pullbacks in a Hecke tower compose in reverse order.
An element of the stabilizing subgroup acts by the identity. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3.Tower

variable {B : Scheme.{0}} {G R : Type} [Group G] [Field R]
  (X : Tower B G) (T : Th B R)

open Classical in
def pl (i j : X.ι) (h : G) : T.H (X.q j) →ₗ[R] T.H (X.q i) :=
  if a : X.admitted i j h then T.pull (X.tr i j h a.1 a.2) (X.tr_q i j h a.1 a.2) else 0

theorem admitted_mul {i j m : X.ι} {g h : G}
    (hg : X.admitted i j g) (hh : X.admitted j m h) : X.admitted i m (h * g) := by
  refine ⟨X.Δ.mul_mem hh.1 hg.1, fun u hu => ?_⟩
  have hm := hh.2 (g * u * g⁻¹) (hg.2 u hu)
  simpa only [mul_inv_rev, mul_assoc] using hm

theorem admitted_self (i : X.ι) {g : G} (hg : g ∈ X.K i) : X.admitted i i g :=
  ⟨X.K_le i g hg, fun u hu => (X.K i).mul_mem ((X.K i).mul_mem hg hu) ((X.K i).inv_mem hg)⟩

theorem pl_of_mem_level (i : X.ι) {g : G} (hg : g ∈ X.K i) :
    X.pl T i i g = LinearMap.id := by
  rw [pl, dif_pos (X.admitted_self i hg)]
  apply LinearMap.ext
  intro x
  have he := X.tr_self i g (X.admitted_self i hg).1 (X.admitted_self i hg).2 hg
  have hc (f : X.Z i ⟶ X.Z i) (e : f = 𝟙 _) (h : f ≫ X.q i = X.q i) :
      T.pull f h x = x := by
    subst f
    exact T.pull_id (X.q i) h x
  exact hc _ he _

theorem pl_comp_of_admitted {i j m : X.ι} {g h : G}
    (hg : X.admitted i j g) (hh : X.admitted j m h) :
    (X.pl T i j g).comp (X.pl T j m h) = X.pl T i m (h * g) := by
  let a := X.admitted_mul hg hh
  simp only [pl, dif_pos hg, dif_pos hh, dif_pos a]
  apply LinearMap.ext
  intro x
  change T.pull (X.tr i j g hg.1 hg.2) _ (T.pull (X.tr j m h hh.1 hh.2) _ x) =
    T.pull (X.tr i m (h * g) a.1 a.2) _ x
  have he := X.tr_mul i j m g h hg.1 hg.2 hh.1 hh.2 a.1 a.2
  have hcomp : (X.tr i j g hg.1 hg.2 ≫ X.tr j m h hh.1 hh.2) ≫ X.q m = X.q i :=
    he.symm ▸ X.tr_q i m (h * g) a.1 a.2
  have hf (_u v : X.Z i ⟶ X.Z m) (e : _u = v)
      (hu : _u ≫ X.q m = X.q i) (hv : v ≫ X.q m = X.q i) :
      T.pull _u hu x = T.pull v hv x := by
    subst v
    rfl
  exact (T.pull_comp _ _ _ _ hcomp x).symm.trans (hf _ _ he hcomp _)

end UpperTheory.Gal.G3.Tower

#print axioms UpperTheory.Gal.G3.Tower.pl_comp_of_admitted
