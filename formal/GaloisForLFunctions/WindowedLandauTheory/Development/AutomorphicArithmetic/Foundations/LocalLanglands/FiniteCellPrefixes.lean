import Mathlib.Topology.Basic

/-! If the closure of each cell stays in that cell and later cells,
an initial union in the finite enumeration is open. -/

open Set

namespace GlobalTheory.GLp

variable {X : Type*} {k : ℕ} (C : Fin k → Set X)

def cellUnion (j : ℕ) : Set X := ⋃ l : Fin k, ⋃ (_ : (l : ℕ) < j), C l

theorem mem_cellUnion {j : ℕ} {x : X} : x ∈ cellUnion C j ↔ ∃ l : Fin k, (l : ℕ) < j ∧ x ∈ C l := by
  simp [cellUnion]

variable {C}

theorem cellUnion_zero : cellUnion C 0 = ∅ := by
  ext x
  simp [mem_cellUnion]

theorem cellUnion_mono {i j : ℕ} (h : i ≤ j) : cellUnion C i ⊆ cellUnion C j := fun x hx => by
  obtain ⟨l, hl, hx⟩ := (mem_cellUnion C).1 hx
  exact (mem_cellUnion C).2 ⟨l, lt_of_lt_of_le hl h, hx⟩

theorem cellUnion_succ (j : Fin k) : cellUnion C ((j : ℕ) + 1) = cellUnion C j ∪ C j := by
  ext x
  simp only [mem_cellUnion, mem_union]
  constructor
  · rintro ⟨l, hl, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · exact Or.inl ⟨l, hl, hx⟩
    · exact Or.inr (Fin.ext hl ▸ hx)
  · rintro (⟨l, hl, hx⟩ | hx)
    · exact ⟨l, by omega, hx⟩
    · exact ⟨j, by omega, hx⟩

theorem cellUnion_of_cover (hcov : ∀ x, ∃ l, x ∈ C l) : cellUnion C k = univ := by
  ext x
  obtain ⟨l, hl⟩ := hcov x
  simp only [mem_univ, iff_true]
  exact (mem_cellUnion C).2 ⟨l, l.2, hl⟩

variable [TopologicalSpace X]
variable (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcov : ∀ x, ∃ l, x ∈ C l)
  (hcl : ∀ j, closure (C j) ⊆ ⋃ l : Fin k, ⋃ (_ : j ≤ l), C l)
include hdisj hcov hcl

theorem isOpen_cellUnion (j : ℕ) : IsOpen (cellUnion C j) := by
  have hc : (cellUnion C j)ᶜ = ⋃ l : Fin k, ⋃ (_ : j ≤ (l : ℕ)), closure (C l) := by
    ext x
    simp only [mem_compl_iff, mem_cellUnion, mem_iUnion, not_exists, not_and, exists_prop]
    constructor
    · intro h
      obtain ⟨l, hl⟩ := hcov x
      exact ⟨l, not_lt.1 fun h' => h l h' hl, subset_closure hl⟩
    · rintro ⟨l, hjl, hx⟩ l' hl' hx'
      obtain ⟨l'', hll'', hx''⟩ := mem_iUnion₂.1 (hcl l hx)
      have : l'' = l' := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) hx'' hx'
      subst this
      have : (l : ℕ) ≤ l'' := hll''
      omega
  have hc' : (⋃ l : Fin k, ⋃ (_ : j ≤ (l : ℕ)), closure (C l)) =
      ⋃ l ∈ Finset.univ.filter (fun l : Fin k => j ≤ (l : ℕ)), closure (C l) := by
    ext x
    simp
  rw [← isClosed_compl_iff, hc, hc']
  exact isClosed_biUnion_finset fun l _ => isClosed_closure

omit hcov in

theorem closure_inter_cellUnion_succ (j : Fin k) :
    closure (C j) ∩ cellUnion C ((j : ℕ) + 1) = C j := by
  apply subset_antisymm
  · rintro x ⟨hx, hxu⟩
    obtain ⟨l, hl, hxl⟩ := (mem_cellUnion C).1 hxu
    obtain ⟨l', hjl', hx'⟩ := mem_iUnion₂.1 (hcl j hx)
    have : l' = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) hx' hxl
    subst this
    have : j = l' := Fin.ext (by have : (j : ℕ) ≤ l' := hjl'; omega)
    subst this
    exact hx'
  · intro x hx
    refine ⟨subset_closure hx, ?_⟩
    rw [cellUnion_succ (C := C) j]
    exact Or.inr hx

omit [TopologicalSpace X] hcov hcl in
theorem disjoint_cellUnion (j : Fin k) : Disjoint (C j) (cellUnion C j) := by
  rw [Set.disjoint_left]
  intro x hx hxu
  obtain ⟨l, hl, hxl⟩ := (mem_cellUnion C).1 hxu
  have hne : l ≠ j := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  exact Set.disjoint_left.1 (hdisj hne) hxl hx

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.isOpen_cellUnion
