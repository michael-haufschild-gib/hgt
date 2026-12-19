import GaloisForLFunctions.HilbertMetric.Kernels.GramOrder

/-!
# Subfamily volumes and shared questions

The exponent of any principal Gram determinant is twice the colength
of the restricted polynomial family. For the image of an algebra its
complementary dimension measures the span of the corresponding sites in
the dual. Inserting a new row increases the colength by the dimension of
its overlap with that span.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open HTGeometry.ConstraintRelativity.Detector
open Configuration Configuration.Diagram Jets

/-- Restrict to the labels in S, retaining all questions at each one. -/
def subset (S : Finset ι) : VectorPolys ι →ₗ[ℝ] VectorPolys S where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onSites (L : Family ι) (S : Finset ι) := L.map (subset S)

theorem onSites_depth {L : Family ι} (h : Depth N L) (S : Finset ι) :
    Depth N (onSites L S) := by
  constructor
  · rintro p _ ⟨x,hx,rfl⟩
    exact ⟨p • x,h.1 _ _ hx,rfl⟩
  · intro x
    classical
    let v : VectorPolys ι := fun i => if hi : i ∈ S then x ⟨i,hi⟩ else 0
    refine ⟨_,h.2 v,?_⟩
    funext i
    change (X:ℝ[X])^N * v i.val = (X:ℝ[X])^N * x i
    simp only [v,dif_pos i.property]

def selected (M : PolyMatrix ι κ) (S : Finset ι) : PolyMatrix S κ :=
  M.submatrix (fun i : S => i.val) id

theorem selected_represents [Fintype κ] {L : Family ι} {M : PolyMatrix ι κ}
    (hm : Represents M L) (S : Finset ι) : Represents (selected M S) (onSites L S) := by
  intro x
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := (hm v).mp hv
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨M *ᵥ w,(hm _).mpr ⟨w,rfl⟩,rfl⟩

theorem selected_gram [Fintype κ] (M : PolyMatrix ι κ) (S : Finset ι) :
    gram (selected M S) = (gram M).submatrix (fun i : S => i.val) (fun i : S => i.val) := rfl

variable (A : Subalgebra ℝ (Orders ι N))

def restrictTo (S : Finset ι) : A →ₗ[ℝ] Orders S N where
  toFun a i := a.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onSites_jets (S : Finset ι) :
    jets N (onSites (liftLaw A) S) = LinearMap.range (restrictTo A S) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨cut N x,hx⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx⟩ := cut_onto N a.val
    have hl : x ∈ liftLaw A := (lifted A _).mpr (hx.symm ▸ a.property)
    refine ⟨_,⟨x,hl,rfl⟩,?_⟩
    exact funext fun i => congrFun hx i.val

theorem questions (S : Finset ι) :
    block (D := Filtration.Branch ℝ N) A S = LinearMap.range (restrictTo A S).dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  ext f
  rw [in_block,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h a ha => h a fun i hi => congrFun (LinearMap.mem_ker.mp ha) ⟨i,hi⟩
  · exact fun h a ha => h a (LinearMap.mem_ker.mpr (funext fun i => ha i.val i.property))

/-- A restricted colength counts precisely the linear dependencies of
the questions at those sites. -/
theorem span_rank (ha : ∀ u, (fun _ : ι => u) ∈ A) (S : Finset ι) :
    loss (onSites (liftLaw A) S) + finrank ℝ (block (D := Filtration.Branch ℝ N) A S) =
      S.card * N := by
  have hs := (onSites_depth (lift_depth A ha) S).size
  rw [onSites_jets,Fintype.card_coe] at hs
  rw [questions,LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact hs

theorem add_question [DecidableEq ι] (i : ι) (S : Finset ι) :
    block (D := Filtration.Branch ℝ N) A (insert i S) =
      site (coordinates ℝ (Filtration.Branch ℝ N)) A i ⊔
        block (D := Filtration.Branch ℝ N) A S := by
  unfold block
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le ⟨j,hj⟩ le_rfl)
  · refine sup_le (le_iSup_of_le ⟨i,Finset.mem_insert_self i S⟩ le_rfl) (iSup_le fun j => ?_)
    exact le_iSup_of_le ⟨j.val,Finset.mem_insert_of_mem j.property⟩ le_rfl

variable [Fintype ι] [DecidableEq ι]

theorem extra_loss (ha : ∀ u, (fun _ : ι => u) ∈ A) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    loss (onSites (liftLaw A) (insert i S)) = loss (onSites (liftLaw A) S) +
      finrank ℝ (overlap (D := Filtration.Branch ℝ N) A i S) := by
  letI := finite_jet (D := ℝ) ℝ N
  let D : ι → Type := Filtration.Branch ℝ N
  have hr : LinearMap.range (localMap (coordinates ℝ D) A i) = ⊤ :=
    LinearMap.range_eq_top.mpr fun y => ⟨⟨fun _ => y,ha _⟩,rfl⟩
  have hd : finrank ℝ (site (coordinates ℝ D) A i) = N := by
    rw [site,view,LinearMap.finrank_range_dualMap_eq_finrank_range,hr,finrank_top]
    exact jet_size N
  have hs := span_rank A ha S
  have hu := span_rank A ha (insert i S)
  rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,add_question] at hu
  have he := Submodule.finrank_sup_add_finrank_inf_eq (site (coordinates ℝ D) A i)
    (block (D := D) A S)
  rw [hd] at he
  unfold D at he
  unfold overlap
  omega

theorem volumes (ha : ∀ u, (fun _ : ι => u) ∈ A) (S : Finset ι) :
    ∃ p : ℝ[X], (∀ t, 0 < eval t p) ∧
      ((gram (frame N (liftLaw A))).submatrix (fun i : S => i.val) (fun i : S => i.val)).det =
        X^(2 * loss (onSites (liftLaw A) S)) * p := by
  have h := lift_depth A ha
  exact volume (onSites_depth h S) (selected_represents (represents h) S)

end
end HilbertMetric.PolynomialFrame
