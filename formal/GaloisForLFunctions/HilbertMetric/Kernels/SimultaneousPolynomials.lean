import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs
import GaloisForLFunctions.HilbertMetric.Kernels.ProductMetric

/-!
# Simultaneous action on cyclic input spaces

For an algebra law a tuple is attainable exactly when one operator
implements the specified polynomial of the advance on each site.
The cyclic subspaces suffice. Their input vectors may be forgotten.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

def Simultaneous (h : Depth N L) (b : VectorPolys ι) (F : End ℝ (State L)) :=
  ∀ i, ∀ x ∈ plane L i, F x = (aeval (advance h) (b i)) x

theorem simultaneous_iff (h : Depth N L) (b : VectorPolys ι) (F : End ℝ (State L)) :
    Simultaneous h b F ↔ ∀ v, F (L.mkQ v) = L.mkQ (b*v) := by
  constructor
  · intro he v
    have hv (i : ι) : F (L.mkQ (v i • mark i)) = L.mkQ (b * (v i • mark i)) := by
      have hm : L.mkQ (v i • mark i) ∈ plane L i := ⟨v i,rfl⟩
      rw [he i _ hm,act_history,isolate_multiple,smul_comm (b i) (v i)]
    calc
      _ = F (L.mkQ (∑ i, v i • mark i)) := by rw [split_sites]
      _ = L.mkQ (b * ∑ i, v i • mark i) := by
        rw [map_sum,map_sum,Finset.mul_sum,map_sum]
        exact Finset.sum_congr rfl fun i _ => hv i
      _ = _ := by rw [split_sites]
  intro he i x hx
  obtain ⟨p,rfl⟩ := hx
  change F (L.mkQ (p • mark i)) = (aeval (advance h) (b i)) (L.mkQ (p • mark i))
  rw [he,act_history,isolate_multiple,smul_comm p (b i)]

theorem can_act (h : Depth N L) (b : VectorPolys ι) :
    (∃! F, Simultaneous h b F) ↔ ∀ v ∈ L, b*v ∈ L := by
  constructor
  · rintro ⟨F,hf,_⟩ v hv
    have hz : L.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    have he := (simultaneous_iff h b F).mp hf v
    rw [hz,map_zero] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he.symm
  intro hb
  let F := L.mapQ L (LinearMap.mul ℝ _ b) (fun v hv => hb v hv)
  refine ⟨F,(simultaneous_iff h b F).mpr (fun _ => rfl),fun G hg => ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := L.mkQ_surjective z
  exact (simultaneous_iff h b G).mp hg v

theorem metric_action (h : Depth N L) :
    AlgebraMetric (metric N L) ↔ ∀ b : VectorPolys ι, b ∈ L ↔ ∃! F, Simultaneous h b F := by
  simp only [algebra_metric h,can_act h]
  constructor
  · rintro ⟨h₁,hm⟩ b
    refine ⟨hm b,fun e => ?_⟩
    simpa only [mul_one] using e 1 h₁
  intro e
  exact ⟨(e 1).mpr (fun v hv => by rwa [one_mul]),fun x => (e x).mp⟩
end Memory

end
end HilbertMetric.PolynomialFrame
