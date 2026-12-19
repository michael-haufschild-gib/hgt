import GaloisForLFunctions.HilbertMetric.Kernels.ContactInterval

/-!
# Every intermediate family has a unique residual

The lower endpoint uses only corrections in the kernel of the test,
up to precision 2N. The upper endpoint allows all corrections.
The entire interval consists of algebras, and it has exactly the
order of the linear families of depth N on the residual coordinates.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Contact

variable {ρ : Test ι κ} {L H : Family κ} {U : Family ι}

def bottom (ι : Type*) (N : ℕ) : Family ι := LinearMap.ker (cut N).toLinearMap

theorem low (N : ℕ) (x : VectorPolys ι) : x ∈ bottom ι N ↔ ∃ y, x = (X:ℝ[X])^N • y :=
  cut_change _ _

theorem low_depth (ι : Type*) (N : ℕ) : Depth N (bottom ι N) := by
  constructor
  · intro a v hv
    obtain ⟨x,rfl⟩ := (low _ _).mp hv
    exact (low _ _).mpr ⟨a • x,smul_comm _ _ _⟩
  · exact fun v => (low _ _).mpr ⟨v,rfl⟩

theorem low_le (h : Depth N L) : bottom κ N ≤ L := by
  intro v hv
  obtain ⟨x,rfl⟩ := (low _ _).mp hv
  exact h.2 x

theorem high_depth (ι : Type*) (N : ℕ) : Depth N (⊤ : Family ι) :=
  ⟨fun _ _ _ => trivial,fun _ => trivial⟩

/-- Read the residual of all changes first visible in layer N. -/
def residual (ρ : Test ι κ) (N : ℕ) (U : Family ι) : Family κ where
  carrier := {y | ∃ x : VectorPolys ι, (X:ℝ[X])^N • x ∈ U ∧ ρ x = y}
  zero_mem' := ⟨0,by rw [smul_zero];exact U.zero_mem,map_zero ρ⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [smul_add];exact U.add_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨c • x,by rw [smul_comm];exact U.smul_mem _ hx,ρ.map_smul_of_tower _ _⟩

theorem residual_depth (ho : Function.Surjective ρ) (hu : Depth (2*N) U) :
    Depth N (residual ρ N U) := by
  constructor
  · rintro a _ ⟨x,hx,rfl⟩
    exact ⟨a • x,by rw [smul_comm];exact hu.1 _ _ hx,map_smul _ _ _⟩
  · intro y
    obtain ⟨x,rfl⟩ := ho y
    refine ⟨(X:ℝ[X])^N • x,?_,map_smul _ _ _⟩
    rw [← mul_smul,← pow_add,← two_mul]
    exact hu.2 x

theorem residual_cover (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (L : Family κ) (N : ℕ) :
    residual ρ N (cover ρ N L) = L := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (change_iff hz _ _ _).mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨x,includes_change hy _,rfl⟩

def Inside (ρ : Test ι κ) (N : ℕ) (U : Family ι) :=
  Depth (2*N) U ∧ cover ρ N (bottom κ N) ≤ U ∧ U ≤ cover ρ N ⊤

theorem inside (ρ : Test ι κ) (h : Depth N L) : Inside ρ N (cover ρ N L) :=
  ⟨depth ρ h,mono _ _ (low_le h),mono _ _ le_top⟩

theorem cover_residual (hu : Inside ρ N U) :
    cover ρ N (residual ρ N U) = U := by
  have base (p : ℝ[X]) : common p ∈ U := hu.2.1 (includes_base _ _ _ p)
  apply le_antisymm
  · rintro _ ⟨p,x,⟨y,hy,he⟩,rfl⟩
    have hm : ρ (x-y) ∈ bottom κ N := by
      rw [map_sub,he,sub_self]
      exact (bottom κ N).zero_mem
    have hs := hu.2.1 (includes_change hm N)
    rw [smul_sub] at hs
    exact U.add_mem (base p) (by simpa only [sub_add_cancel] using U.add_mem hs hy)
  · intro z hz
    obtain ⟨p,x,_,rfl⟩ := hu.2.2 hz
    exact ⟨p,x,⟨x,by simpa only [add_sub_cancel_left] using U.sub_mem hz (base p),rfl⟩,rfl⟩

theorem classify (hz : ρ 1 = 0) (ho : Function.Surjective ρ) (U : Family ι) :
    Inside ρ N U ↔ ∃! L : Family κ, Depth N L ∧ cover ρ N L = U := by
  constructor
  · intro h
    refine ⟨_,⟨residual_depth ho h.1,cover_residual h⟩,?_⟩
    rintro L ⟨_,rfl⟩
    exact (residual_cover hz ho _ _).symm
  · rintro ⟨L,⟨h,rfl⟩,_⟩
    exact inside _ h

theorem inside_algebra [Fintype ι] [DecidableEq ι] (ho : Function.Surjective ρ)
    (hu : Inside ρ N U) : AlgebraMetric (metric (2*N) U) := by
  rw [← cover_residual hu]
  exact law _ (residual_depth ho hu.1)

end Contact

end
end HilbertMetric.PolynomialFrame
