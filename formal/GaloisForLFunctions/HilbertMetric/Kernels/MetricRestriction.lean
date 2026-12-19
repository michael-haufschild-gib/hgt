import GaloisForLFunctions.HilbertMetric.Kernels.WeightedMetric

/-!
# Restriction and the order of reciprocal metrics

Deleting labels is not in general deletion of rows and columns in the
metric. Its result is the least reciprocal majorant of the principal
submatrix. The set of all metrics at a fixed precision has binary
meets and joins, corresponding to intersection and sum.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {m n : ℕ}

/-- Principal submatrix keeping the labels in a chosen subset. -/
def principal (G : PolyMatrix ι ι) (S : Finset ι) : PolyMatrix S S :=
  G.submatrix (fun i : S => i.val) (fun i : S => i.val)

omit [Fintype ι] in
theorem restricted_inner [Fintype κ] {M : PolyMatrix ι κ} (h : InnerRows M) (S : Finset ι) :
    InnerRows (selected M S) := by
  intro z hz
  ext i j
  change (atDisk z M * (atDisk z M)ᴴ) i.val j.val = _
  simp only [h z hz,Matrix.one_apply,Subtype.val_inj]

theorem restriction (h : Depth N L) (S : Finset ι) {U : Family S} (k : Depth n U) :
    Below (principal (metric N L) S) (metric n U) ↔ onSites L S ≤ U := by
  have hs := selected_represents (represents h) S
  change Below (gram (selected (frame N L) S)) (gram (frame n U)) ↔ _
  rw [comparison_iff (frame_det k) (frame_inner _ _) (restricted_inner (frame_inner _ _) S)]
  constructor
  · rintro ⟨C,hc⟩ v hv
    obtain ⟨x,rfl⟩ := (hs _).mp hv
    exact (represents k _).mpr ⟨C *ᵥ x,by rw [mulVec_mulVec,hc]⟩
  · intro he
    apply (solve_columns _ _).mpr
    exact fun j => (represents k _).mp
      (he ((hs _).mpr ⟨_,mulVec_single_one _ j⟩))

/-- The universal property of the restriction, including targets of
different precision. -/
theorem least_majorant (h : Depth N L) (S : Finset ι) {G : PolyMatrix S S} (g : Reciprocal n G) :
    Below (metric N (onSites L S)) G ↔ Below (principal (metric N L) S) G := by
  obtain ⟨U,k,rfl,_⟩ := realize_metric g
  exact (order k (onSites_depth h S)).trans (restriction h S k).symm

omit [Fintype ι] [DecidableEq ι] in
theorem Depth.meet (h : Depth N L) (k : Depth N H) : Depth N (L ⊓ H) :=
  ⟨fun p v hv => ⟨h.1 p v hv.1,k.1 p v hv.2⟩,fun v => ⟨h.2 v,k.2 v⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Depth.join (h : Depth N L) (k : Depth N H) : Depth N (L ⊔ H) := by
  constructor
  · intro p v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [smul_add]
    exact Submodule.mem_sup.mpr ⟨_,h.1 _ _ hx,_,k.1 _ _ hy,rfl⟩
  · exact fun v => (show L ≤ L ⊔ H from le_sup_left) (h.2 v)

theorem metric_meet (h : Depth N L) (k : Depth N H) {G : PolyMatrix ι ι} (g : Reciprocal n G) :
    Below G (metric N (L ⊓ H)) ↔ Below G (metric N L) ∧ Below G (metric N H) := by
  obtain ⟨U,hu,rfl,_⟩ := realize_metric g
  rw [order (h.meet k) hu,order h hu,order k hu,le_inf_iff]

theorem metric_join (h : Depth N L) (k : Depth N H) {G : PolyMatrix ι ι} (g : Reciprocal n G) :
    Below (metric N (L ⊔ H)) G ↔ Below (metric N L) G ∧ Below (metric N H) G := by
  obtain ⟨U,hu,rfl,_⟩ := realize_metric g
  rw [order hu (h.join k),order hu h,order hu k,sup_le_iff]

end
end HilbertMetric.PolynomialFrame
