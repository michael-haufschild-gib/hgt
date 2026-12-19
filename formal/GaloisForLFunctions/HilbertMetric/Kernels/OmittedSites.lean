import GaloisForLFunctions.HilbertMetric.Kernels.ContactCodimension

/-!
# Conditional changes and orders of volumes

Split the loss of a polynomial family into the loss on a chosen set
of labels and the loss on the other labels when the first are held
fixed. The latter uses a subspace of changes, not an image.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Omission
variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def put (S : Finset ι) : VectorPolys ↥(Sᶜ) →ₗ[ℝ] VectorPolys ι where
  toFun x i := if h : i ∈ Sᶜ then x ⟨i,h⟩ else 0
  map_add' x y := by funext i;by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by funext i;by_cases h : i ∈ S <;> simp [h]

theorem put_at {S : Finset ι} (x : VectorPolys ↥(Sᶜ)) {i : ι} (hi : i ∈ S) :
    put S x i = 0 := dif_neg (fun he => Finset.mem_compl.mp he hi)

theorem put_away {S : Finset ι} (x : VectorPolys ↥(Sᶜ)) (i : ↥(Sᶜ)) :
    put S x i.val = x i := dif_pos i.property

theorem put_mul (S : Finset ι) (p : ℝ[X]) (x : VectorPolys ↥(Sᶜ)) :
    put S (p • x) = p • put S x := by
  funext i
  by_cases hi : i ∈ S
  · rw [put_at _ hi,Pi.smul_apply,put_at _ hi,smul_zero]
  · have hj : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    simp only [put,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,dif_pos hj]

def changes (L : Family ι) (S : Finset ι) := L.comap (put S)

theorem depth (h : Depth N L) (S : Finset ι) : Depth N (changes L S) := by
  constructor
  · intro p x hx
    rw [changes,Submodule.mem_comap,put_mul]
    exact h.1 _ _ hx
  · intro x
    rw [changes,Submodule.mem_comap,put_mul]
    exact h.2 _

def observe (L : Family ι) (S : Finset ι) :
    (VectorPolys ι ⧸ L) →ₗ[ℝ] (VectorPolys S ⧸ onSites L S) :=
  L.mapQ (onSites L S) (subset S) fun x hx => ⟨x,hx,rfl⟩

omit [Fintype ι] in
theorem onto (L : Family ι) (S : Finset ι) : Function.Surjective (observe L S) := by
  intro y
  obtain ⟨v,rfl⟩ := (onSites L S).mkQ_surjective y
  let w : VectorPolys ι := fun i => if h : i ∈ S then v ⟨i,h⟩ else 0
  have e : subset S w = v := funext fun i => dif_pos i.property
  exact ⟨L.mkQ w,congrArg (onSites L S).mkQ e⟩

theorem kernel (L : Family ι) (S : Finset ι) :
    LinearMap.ker (observe L S) = LinearMap.range (L.mkQ.comp (put S)) := by
  ext z
  obtain ⟨x,rfl⟩ := L.mkQ_surjective z
  rw [LinearMap.mem_ker]
  change (onSites L S).mkQ (subset S x) = 0 ↔ _
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨subset Sᶜ (x-y),?_⟩
    have ht : put S (subset Sᶜ (x-y)) = x-y := by
      funext i
      by_cases hi : i ∈ S
      · rw [put_at _ hi,Pi.sub_apply,eq_comm,sub_eq_zero]
        exact (congrFun he ⟨i,hi⟩).symm
      · exact put_away _ (⟨i,Finset.mem_compl.mpr hi⟩ : ↥(Sᶜ))
    have hz : L.mkQ y = 0 := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ];exact hy
    rw [LinearMap.comp_apply,ht,map_sub,hz,sub_zero]
  · rintro ⟨y,hy⟩
    have hm : x - put S y ∈ L := (Submodule.Quotient.eq L).mp hy.symm
    refine ⟨_,hm,?_⟩
    funext i
    change x i.val - put S y i.val = x i.val
    rw [put_at _ i.property,sub_zero]

theorem split_loss (h : Depth N L) (S : Finset ι) :
    loss L = loss (onSites L S) + loss (changes L S) := by
  letI := h.finite
  have e := (observe L S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto L S),finrank_top,kernel,
    ← (LinearMap.quotKerEquivRange _).finrank_eq,LinearMap.ker_comp,Submodule.ker_mkQ] at e
  exact e.symm

end Omission

end
end HilbertMetric.PolynomialFrame
