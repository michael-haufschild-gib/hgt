import GaloisForLFunctions.HilbertMetric.Kernels.MetricRestriction

/-!
# An interval of algebras from arbitrary linear families

A tuple has a common term and a correction divisible by X^N. A linear
map on corrections tests membership in a prescribed polynomial family.
At precision 2N, the product of two corrections vanishes. This makes
the new family an algebra for every input family of depth N.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact

abbrev Test (ι κ : Type*) := VectorPolys ι →ₗ[ℝ[X]] VectorPolys κ

variable {ρ : Test ι κ} {L H : Family κ}

def common (p : ℝ[X]) : VectorPolys ι := fun _ => p

theorem common_mul (p : ℝ[X]) (y : VectorPolys ι) : common p * y = p • y := rfl

theorem kills_common (hz : ρ 1 = 0) (p : ℝ[X]) : ρ (common p) = 0 := by
  have he : common p = p • (1:VectorPolys ι) := funext fun _ => (mul_one p).symm
  rw [he,map_smul,hz,smul_zero]

/-- Keep a common jet through order N−1, then test the correction. -/
def cover (ρ : Test ι κ) (N : ℕ) (L : Family κ) : Family ι where
  carrier := {z | ∃ p : ℝ[X], ∃ x : VectorPolys ι, ρ x ∈ L ∧
    z = common p + (X:ℝ[X])^N • x}
  zero_mem' := ⟨0,0,by rw [map_zero];exact L.zero_mem,by rw [smul_zero,add_zero];rfl⟩
  add_mem' := by
    rintro _ _ ⟨p,x,hx,rfl⟩ ⟨q,y,hy,rfl⟩
    refine ⟨p+q,x+y,by rw [map_add];exact L.add_mem hx hy,?_⟩
    rw [add_add_add_comm,smul_add]
    rfl
  smul_mem' := by
    rintro c _ ⟨p,x,hx,rfl⟩
    refine ⟨c • p,c • x,by rw [LinearMap.map_smul_of_tower];exact L.smul_mem _ hx,?_⟩
    rw [smul_add,smul_comm c]
    rfl

theorem includes_base (ρ : Test ι κ) (N : ℕ) (L : Family κ) (p : ℝ[X]) :
    common p ∈ cover ρ N L :=
  ⟨p,0,by rw [map_zero];exact L.zero_mem,by rw [smul_zero,add_zero]⟩

theorem includes_change {x : VectorPolys ι} (hx : ρ x ∈ L) (N : ℕ) :
    (X:ℝ[X])^N • x ∈ cover ρ N L :=
  ⟨0,x,hx,by rw [show common 0 = (0:VectorPolys ι) from rfl,zero_add]⟩

theorem change_iff (hz : ρ 1 = 0) (N : ℕ) (L : Family κ) (x : VectorPolys ι) :
    (X:ℝ[X])^N • x ∈ cover ρ N L ↔ ρ x ∈ L := by
  refine ⟨?_,fun h => includes_change h N⟩
  rintro ⟨p,y,hy,he⟩
  have ht := congrArg ρ he
  rw [map_smul,map_add,kills_common hz,zero_add,map_smul] at ht
  have hx : ρ x = ρ y := funext fun i =>
    mul_left_cancel₀ (pow_ne_zero N X_ne_zero) (congrFun ht i)
  rwa [hx]

theorem mono (ρ : Test ι κ) (N : ℕ) (h : L ≤ H) : cover ρ N L ≤ cover ρ N H := by
  rintro _ ⟨p,x,hx,rfl⟩
  exact ⟨p,x,h hx,rfl⟩

theorem reflect (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (N : ℕ) (L H : Family κ) :
    cover ρ N L ≤ cover ρ N H ↔ L ≤ H := by
  refine ⟨?_,mono _ _⟩
  intro h y hy
  obtain ⟨x,rfl⟩ := ho y
  exact (change_iff hz N H x).mp (h (includes_change hy _))

theorem depth (ρ : Test ι κ) (h : Depth N L) : Depth (2*N) (cover ρ N L) := by
  constructor
  · rintro a _ ⟨p,x,hx,rfl⟩
    refine ⟨a*p,a • x,by rw [map_smul];exact h.1 _ _ hx,?_⟩
    rw [smul_add,smul_comm a]
    rfl
  · intro v
    rw [two_mul,pow_add,mul_smul]
    exact includes_change (by rw [map_smul];exact h.2 _) N

theorem closed (h : Depth N L) {x y : VectorPolys ι}
    (hx : x ∈ cover ρ N L) (hy : y ∈ cover ρ N L) : x*y ∈ cover ρ N L := by
  have hx' := hx
  have hy' := hy
  obtain ⟨f,u,_,hu⟩ := hx'
  obtain ⟨g,v,_,hv⟩ := hy'
  have hd := depth ρ h
  have he : x*y = f • y + g • x - common (f*g) + (X:ℝ[X])^(2*N) • (u*v) := by
    rw [hu,hv,two_mul,pow_add]
    funext i
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,common]
    ring
  rw [he]
  exact (cover ρ N L).add_mem ((cover ρ N L).sub_mem
    ((cover ρ N L).add_mem (hd.1 _ _ hy) (hd.1 _ _ hx)) (includes_base _ _ _ _)) (hd.2 _)

theorem law [Fintype ι] [DecidableEq ι] (ρ : Test ι κ) (h : Depth N L) :
    AlgebraMetric (metric (2*N) (cover ρ N L)) :=
  (algebra_metric (depth ρ h)).mpr
    ⟨includes_base _ _ _ 1,fun _ hx _ hy => closed h hx hy⟩

end Contact

end
end HilbertMetric.PolynomialFrame
