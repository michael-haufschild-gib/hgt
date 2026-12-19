import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PointObservations

/-!
# A calibration lost by the operator algebra

Repeating the same observations on four labels in ratios 3 to 1
or 2 to 2 gives conjugate minimum detector operators at every
level from two on. They cannot be identified by an isomorphism
of the actual label algebras preserving the observations.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Points
variable {X Y κ : Type*} [Fintype ι] [Fintype κ] {U : Submodule k (X → k)}
  {V : Submodule k (Y → k)}

/-- A single relabelling of the actual inputs must work for all
observations. -/
def Marked (U : Submodule k (X → k)) (V : Submodule k (Y → k))
    (p : ι → X) (q : κ → Y) : Prop :=
  ∃ e : Y ≃ X, (∀ a, a ∈ U ↔ a ∘ e ∈ V) ∧
    ∃ φ : (ι → k) ≃ₐ[k] (κ → k), ∀ a ∈ U, φ (a ∘ p) = (a ∘ e) ∘ q

theorem marked_iff (h : Separates U) (p : ι → X) (q : κ → Y) :
    Marked U V p q ↔ ∃ e : Y ≃ X, (∀ a, a ∈ U ↔ a ∘ e ∈ V) ∧
      ∃ σ : κ ≃ ι, ∀ i, p (σ i) = e (q i) := by
  constructor
  · rintro ⟨e,he,φ,hφ⟩
    obtain ⟨σ,hσ⟩ := coordinates_of_iso φ
    refine ⟨e,he,σ,?_⟩
    intro i
    by_contra hn
    obtain ⟨a,ha,hne⟩ := h _ _ hn
    exact hne (congrFun ((hσ _).symm.trans (hφ a ha)) i)
  · rintro ⟨e,he,σ,hσ⟩
    exact ⟨e,he,rename k σ,fun a _ => funext fun i => congrArg a (hσ i)⟩

def uneven (i : Bool × Bool) := i.1 && i.2
def balanced (i : Bool × Bool) := i.1

theorem uneven_onto : Function.Surjective uneven := by
  intro y;exact ⟨(true,y),by cases y <;> rfl⟩

theorem balanced_onto : Function.Surjective balanced := fun y => ⟨(y,false),rfl⟩

theorem separates_all (k : Type*) [Field k] (X : Type*) :
    Separates (⊤ : Submodule k (X → k)) := by
  classical
  intro x y h
  refine ⟨Pi.single x 1,Submodule.mem_top,?_⟩
  rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm h)]
  exact one_ne_zero

theorem not_marked (k : Type*) [Field k] :
    ¬ Marked (⊤ : Submodule k (Bool → k)) ⊤ uneven balanced := by
  rw [marked_iff (separates_all k _)]
  rintro ⟨e,_,σ,hσ⟩
  have h := σ.sum_comp (fun x => if uneven x then (1 : ℕ) else 0)
  simp only [hσ] at h
  have h1 : (∑ i, if uneven i then (1 : ℕ) else 0) = 1 := by decide
  have hs : (∑ i, if e (balanced i) then (1 : ℕ) else 0) =
      (∑ i : Bool × Bool, if balanced i then (1 : ℕ) else 0) :=
    (Equiv.prodCongr e (Equiv.refl Bool)).sum_comp
      (fun i => if balanced i then (1 : ℕ) else 0)
  have hb : (∑ i, if balanced i then (1 : ℕ) else 0) = 2 := by decide
  omega

theorem indistinguishable (k : Type*) [Field k] (hd : 2 ≤ d) :
    Same (system (by omega : 0 < d) (Submodule.mem_top : (1 : Bool → k) ∈ ⊤) uneven)
      (topMark d (spike k (false,false)))
      (system (by omega : 0 < d) (Submodule.mem_top : (1 : Bool → k) ∈ ⊤) balanced)
      (topMark d (spike k (false,false))) ∧
    ¬ Marked (⊤ : Submodule k (Bool → k)) ⊤ uneven balanced := by
  have ht : Fintype.card Bool ≤ d := by rw [Fintype.card_bool];exact hd
  refine ⟨?_,not_marked k⟩
  exact (repeated (by omega : 0 < d) Submodule.mem_top Submodule.mem_top (separates_all k _)
    (separates_all k _) hd ht ht uneven_onto balanced_onto _ _).mpr
    ⟨rfl,Equiv.refl _,fun _ => iff_of_true Submodule.mem_top Submodule.mem_top⟩

end Points

end
end HTGeometry.ConstraintRelativity.Detector.Jets
