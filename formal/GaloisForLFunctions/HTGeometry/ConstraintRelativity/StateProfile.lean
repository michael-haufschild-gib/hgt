import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RelativeDuality
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TwoLayers

/-!
# One experiment with a different state budget on each input space

Fix any family of invariant subspaces Cᵢ of a representation of an algebra R.
A single detector must distinguish b from A while using at most nᵢ states
on Cᵢ. This is equivalent to finding right ideals Iᵢ of codimension at most
nᵢ such that b lies outside A + ∑ Iᵢ Cᵢ. The right ideals may be chosen
in reverse inclusion along every inclusion among the input spaces.

All the budgets constrain one and the same detector. Include the full
space among the Cᵢ to impose an overall budget.
-/

namespace HTGeometry.ConstraintRelativity.Profile
open Module Continuation RelativeDuality
noncomputable section

variable {k V ι σ R : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Ring R] [Algebra k R]

/-- Codimension at most n, even in an infinite-dimensional space. -/
def Small (P : Submodule k V) (n : ℕ) : Prop :=
  FiniteDimensional k (V ⧸ P) ∧ finrank k (V ⧸ P) ≤ n

theorem Small.mono {P Q : Submodule k V} {n : ℕ} (h : Small P n) (e : P ≤ Q) :
    Small Q n := by
  obtain ⟨hf,hn⟩ := h
  exact ⟨Module.Finite.of_surjective (Submodule.factor e) (Submodule.factor_surjective e),
    (LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective e)).trans hn⟩

/-- The state space on Cᵢ is its image in the common quotient by P. -/
def feasible (T : ι → End k V) (A : Submodule k V) (C : σ → Submodule k V) (b : V)
    (n : σ → ℕ) : Prop :=
  ∃ P : Submodule k V, A ≤ P ∧ Stable T P ∧ b ∉ P ∧ ∀ i, Small (P.submoduleOf (C i)) (n i)

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The two radicals of a scalar pairing have the same finite codimension. -/
theorem Small.transpose {P : Submodule k V} {n : ℕ} (h : Small P n)
    (p : V →ₗ[k] Dual k W) (he : P ≤ LinearMap.ker p) :
    Small (LinearMap.ker p.flip) n := by
  obtain ⟨hf,hn⟩ := h
  let q : W →ₗ[k] Dual k (V ⧸ P) := (P.liftQ p he).flip
  have hk : LinearMap.ker p.flip = LinearMap.ker q := by
    ext y
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro e
      apply LinearMap.ext
      intro u
      obtain ⟨x,rfl⟩ := P.mkQ_surjective u
      exact LinearMap.congr_fun e x
    · intro e
      exact LinearMap.ext fun x => LinearMap.congr_fun e (P.mkQ x)
  rw [hk]
  let e := q.quotKerEquivRange
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,?_⟩
  rw [e.finrank_eq]
  exact ((Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq).trans hn

variable (ρ : R →ₐ[k] End k V)

/-- All changes generated from C using the indicated space of operators. -/
def products (I : Submodule k R) (C : Submodule k V) : Submodule k V :=
  ⨆ a : I, C.map (ρ a.val)

theorem products_le {I : Submodule k R} {C B : Submodule k V} :
    products ρ I C ≤ B ↔ ∀ a ∈ I, ∀ x ∈ C, ρ a x ∈ B := by
  rw [products,iSup_le_iff]
  constructor
  · exact fun h a ha x hx => h ⟨a,ha⟩ (Submodule.mem_map_of_mem hx)
  · rintro h ⟨a,ha⟩ _ ⟨x,hx,rfl⟩
    exact h a ha x hx

/-- Pair operator coefficients against inputs by one common readout. -/
def pairing (f : Dual k V) (C : Submodule k V) : R →ₗ[k] Dual k C :=
  ((LinearMap.compRight k f).comp ρ.toLinearMap).compl₂ C.subtype

theorem mem_pairing {f : Dual k V} {C : Submodule k V} {a : R} :
    a ∈ LinearMap.ker (pairing ρ f C) ↔ ∀ x ∈ C, f (ρ a x) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => LinearMap.congr_fun h ⟨x,hx⟩,
    fun h => LinearMap.ext fun x => h x.val x.property⟩

theorem right {C : Submodule k V} (hc : Stable ρ C) (f : Dual k V) :
    RightIdeal (LinearMap.ker (pairing ρ f C)) := by
  intro a ha r
  rw [mem_pairing] at ha ⊢
  intro x hx
  rw [map_mul, End.mul_apply]
  exact ha _ (hc r x hx)

/-- The largest common invariant kernel for f. -/
def invisible (f : Dual k V) : Submodule k V :=
  LinearMap.ker ((LinearMap.compRight k f).comp ρ.toLinearMap).flip

theorem mem_invisible {f : Dual k V} {x : V} :
    x ∈ invisible ρ f ↔ ∀ a, f (ρ a x) = 0 := by
  rw [invisible,LinearMap.mem_ker]
  exact ⟨fun h a => LinearMap.congr_fun h a,fun h => LinearMap.ext h⟩

theorem stable (f : Dual k V) : Stable ρ (invisible ρ f) := by
  intro a x hx
  rw [mem_invisible] at hx ⊢
  intro r
  rw [← End.mul_apply,← map_mul]
  exact hx _

theorem restricted (f : Dual k V) (C : Submodule k V) :
    (invisible ρ f).submoduleOf C = LinearMap.ker (pairing ρ f C).flip := by
  ext x
  rw [Submodule.submoduleOf,Submodule.mem_comap,mem_invisible,LinearMap.mem_ker]
  exact ⟨fun h => LinearMap.ext fun a => h a,fun h a => LinearMap.congr_fun h a⟩

variable {A : Submodule k V} {C : σ → Submodule k V} {n : σ → ℕ} {b : V}

/-- With a single readout the selected ideals automatically reverse
inclusions, even when the given budgets do not have this property. -/
theorem choose_ideals (hc : ∀ i, Stable ρ (C i)) (h : feasible ρ A C b n) :
    ∃ I : σ → Submodule k R,
      (∀ i, RightIdeal (I i) ∧ Small (I i) (n i)) ∧
      (∀ i j, C i ≤ C j → I j ≤ I i) ∧
      b ∉ A ⊔ ⨆ i, products ρ (I i) (C i) := by
  obtain ⟨P,ha,hs,hb,hn⟩ := h
  obtain ⟨f,hf,he⟩ := TwoLayers.separate P b hb
  let I := fun i => LinearMap.ker (pairing ρ f (C i))
  refine ⟨I,fun i => ⟨right ρ (hc i) f,?_⟩,?_,?_⟩
  · have hk : P.submoduleOf (C i) ≤ LinearMap.ker (pairing ρ f (C i)).flip := by
      intro x hx
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun a => LinearMap.mem_ker.mp (hf (hs a _ hx))
    have e := (hn i).transpose _ hk
    rwa [LinearMap.flip_flip] at e
  · intro i j hij a h
    exact (mem_pairing ρ).mpr fun x hx => (mem_pairing ρ).mp h x (hij hx)
  · have hle : (⨆ i, products ρ (I i) (C i)) ≤ LinearMap.ker f :=
      iSup_le fun i => (products_le ρ).mpr fun _ hm _ hx =>
        LinearMap.mem_ker.mpr ((mem_pairing ρ).mp hm _ hx)
    exact fun h => he (LinearMap.mem_ker.mp ((sup_le (ha.trans hf) hle) h))

/-- Simultaneous feasibility. The single exclusion from the sum is
essential. Exclusion from each summand gives separate experiments. -/
theorem ideals (ha : Stable ρ A) (hc : ∀ i, Stable ρ (C i)) :
    feasible ρ A C b n ↔ ∃ I : σ → Submodule k R,
      (∀ i, RightIdeal (I i) ∧ Small (I i) (n i)) ∧
      b ∉ A ⊔ ⨆ i, products ρ (I i) (C i) := by
  constructor
  · intro h
    obtain ⟨I,hi,_,he⟩ := choose_ideals ρ hc h
    exact ⟨I,hi,he⟩
  · rintro ⟨I,hi,he⟩
    obtain ⟨f,hf,hb⟩ := TwoLayers.separate _ _ he
    refine ⟨invisible ρ f,?_,stable ρ f,?_,?_⟩
    · intro x hx
      rw [mem_invisible]
      exact fun a => LinearMap.mem_ker.mp (hf (Submodule.mem_sup_left (ha a _ hx)))
    · intro h
      have hh := (mem_invisible ρ).mp h 1
      rw [map_one,End.one_apply] at hh
      exact hb hh
    · intro i
      rw [restricted]
      apply (hi i).2.transpose
      have hle : products ρ (I i) (C i) ≤ LinearMap.ker f :=
        (le_iSup (fun j => products ρ (I j) (C j)) i).trans (le_sup_right.trans hf)
      intro a hm
      exact (mem_pairing ρ).mpr fun _ hx =>
        LinearMap.mem_ker.mp ((products_le ρ).mp hle a hm _ hx)

end
end HTGeometry.ConstraintRelativity.Profile
