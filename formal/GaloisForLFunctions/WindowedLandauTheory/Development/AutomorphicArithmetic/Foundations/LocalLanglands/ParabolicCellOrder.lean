import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.MatrixRankOpen
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ParabolicCellRank

/-! Rank can only decrease in the closure of a parabolic double coset.
The sum of block ranks orders the cells by decreasing height. -/

noncomputable section

open Matrix Topology Set DoubleCoset

namespace GlobalTheory.GLp

variable {F : Type} [Field F] {n : ℕ}

section Height

variable (β γ : Fin n → ℕ)

def cellHeight (g : GL (Fin n) F) : ℕ :=
  ∑ a ∈ Finset.range (Finset.univ.sup β + 2), ∑ b ∈ Finset.range (Finset.univ.sup γ + 1),
    cellRank β γ g a b

variable {β γ}

theorem cellRank_eq_zero_of_lt {a : ℕ} (ha : Finset.univ.sup β < a) (g : GL (Fin n) F) (b : ℕ) :
    cellRank β γ g a b = 0 := by
  unfold cellRank
  have hcard : Fintype.card {i : Fin n // a ≤ β i} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun i => absurd (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i.1)) ha) (not_lt.2 i.2)⟩
  exact Nat.le_zero.1 (hcard ▸ Matrix.rank_le_card_height _)

theorem cellRank_eq_of_le {b : ℕ} (hb : Finset.univ.sup γ ≤ b) (g : GL (Fin n) F) (a : ℕ) :
    cellRank β γ g a b = cellRank β γ g a (Finset.univ.sup γ) := by
  classical
  have key : ∀ c, Finset.univ.sup γ ≤ c → cellRank β γ g a c =
      ((g : Matrix (Fin n) (Fin n) F).submatrix (fun i : {i : Fin n // a ≤ β i} => (i : Fin n))
        id).rank := by
    intro c hc
    have hall : ∀ j, γ j ≤ c := fun j => (Finset.le_sup (Finset.mem_univ j)).trans hc
    unfold cellRank
    rw [← Matrix.rank_submatrix _ (Equiv.refl _) (Equiv.subtypeUnivEquiv hall)]
    rfl
  rw [key b hb, key _ le_rfl]

theorem cellRank_clip (g : GL (Fin n) F) (a b : ℕ) :
    cellRank β γ g a b =
      cellRank β γ g (min a (Finset.univ.sup β + 1)) (min b (Finset.univ.sup γ)) := by
  rcases le_or_gt a (Finset.univ.sup β + 1) with ha | ha
  · rw [min_eq_left ha]
    rcases le_or_gt b (Finset.univ.sup γ) with hb | hb
    · rw [min_eq_left hb]
    · rw [min_eq_right hb.le, cellRank_eq_of_le hb.le]
  · rw [min_eq_right ha.le, cellRank_eq_zero_of_lt (by omega), cellRank_eq_zero_of_lt (by omega)]

theorem cellRank_eq_of_le_of_cellHeight_le {g x : GL (Fin n) F}
    (h : ∀ a b, cellRank β γ x a b ≤ cellRank β γ g a b)
    (hh : cellHeight β γ g ≤ cellHeight β γ x) : ∀ a b, cellRank β γ x a b = cellRank β γ g a b := by
  have hbox : ∀ a ∈ Finset.range (Finset.univ.sup β + 2),
      ∀ b ∈ Finset.range (Finset.univ.sup γ + 1), cellRank β γ x a b = cellRank β γ g a b := by
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, b, hb, hne⟩ := hne
    have : cellHeight β γ x < cellHeight β γ g :=
      Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => h a b)
        ⟨a, ha, Finset.sum_lt_sum (fun b _ => h a b) ⟨b, hb, lt_of_le_of_ne (h a b) hne⟩⟩
    omega
  intro a b
  rw [cellRank_clip x, cellRank_clip g]
  apply hbox <;> rw [Finset.mem_range] <;> omega

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

theorem isOpen_setOf_le_cellRank (a b k : ℕ) :
    IsOpen {x : GL (Fin n) F | k ≤ cellRank β γ x a b} :=
  (isOpen_setOf_le_rank k).preimage (Units.continuous_val.matrix_submatrix _ _)

theorem closure_doubleCoset_subset (g : GL (Fin n) F) :
    closure (doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ)) ⊆
      doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ) ∪
        {x | cellHeight β γ x < cellHeight β γ g} := by
  set Z := {x : GL (Fin n) F | ∀ a b, cellRank β γ x a b ≤ cellRank β γ g a b}
  have hZ : IsClosed Z := by
    have : Z = ⋂ a, ⋂ b, {x : GL (Fin n) F | cellRank β γ g a b + 1 ≤ cellRank β γ x a b}ᶜ := by
      ext x
      simp only [Z, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, not_le, Nat.lt_succ_iff]
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      (isOpen_setOf_le_cellRank a b _).isClosed_compl
  have hsub : doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ) ⊆ Z :=
    fun x hx a b => (cellRank_of_mem_doubleCoset hx a b).le
  intro x hx
  have hxZ : x ∈ Z := closure_minimal hsub hZ hx
  by_cases hlt : cellHeight β γ x < cellHeight β γ g
  · exact Or.inr hlt
  · exact Or.inl (mem_doubleCoset_of_cellRank_eq
      (cellRank_eq_of_le_of_cellHeight_le hxZ (not_lt.1 hlt)))

omit [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] in

theorem cellHeight_of_mem_doubleCoset {g x : GL (Fin n) F}
    (hx : x ∈ doubleCoset g (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ)) :
    cellHeight β γ x = cellHeight β γ g := by
  unfold cellHeight
  simp only [cellRank_of_mem_doubleCoset hx]


end Height

section Cells

variable {F : Type} [Field F] {n : ℕ} (β γ : Fin n → ℕ)

theorem exists_cellEnumeration :
    ∃ (k : ℕ) (w : Fin k → Equiv.Perm (Fin n)),
      (∀ g : GL (Fin n) F, ∃! j, g ∈ doubleCoset (blockPermMatrix F (w j))
        (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ)) ∧
      Antitone fun j => cellHeight β γ (blockPermMatrix F (w j)) := by
  classical
  let rk : Equiv.Perm (Fin n) → ℕ → ℕ → ℕ := fun w a b => cellRank β γ (blockPermMatrix F w) a b
  let S : Finset (ℕ → ℕ → ℕ) := Finset.univ.image rk
  let e0 : Fin S.card ≃ S := S.equivFin.symm
  have hrep : ∀ r : S, ∃ w, rk w = r := fun r => by
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 r.2
    exact ⟨w, hw⟩
  choose rep hrep using hrep
  have hrep' : ∀ (r : S) (a b : ℕ), cellRank β γ (blockPermMatrix F (rep r)) a b = (r : ℕ → ℕ → ℕ) a b :=
    fun r a b => congrFun (congrFun (hrep r) a) b
  let ht : Fin S.card → ℕ := fun i => cellHeight β γ (blockPermMatrix F (rep (e0 i)))
  let s := Tuple.sort (fun i => OrderDual.toDual (ht i))
  have hs : Monotone ((fun i => OrderDual.toDual (ht i)) ∘ s) := Tuple.monotone_sort _
  refine ⟨S.card, fun j => rep (e0 (s j)), fun g => ?_, fun i j hij => ?_⟩
  · obtain ⟨w, hw⟩ := exists_blockParabolic_doubleCoset_perm β γ g
    have hmem : rk w ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ w)
    obtain ⟨j', hj⟩ := (s.trans e0).surjective ⟨rk w, hmem⟩
    have hj2 : e0 (s j') = ⟨rk w, hmem⟩ := hj
    have hg : g ∈ doubleCoset (blockPermMatrix F (rep (e0 (s j')))) (blockParabolic F β : Set (GL (Fin n) F))
        (blockParabolic F γ) := by
      apply mem_doubleCoset_of_cellRank_eq
      intro a b
      rw [hrep', cellRank_of_mem_doubleCoset hw, hj2]
    refine ⟨j', hg, fun j'' hj'' => ?_⟩
    apply s.injective
    apply e0.injective
    apply Subtype.ext
    funext a b
    have h1 := hrep' (e0 (s j'')) a b
    have h2 := hrep' (e0 (s j')) a b
    rw [← cellRank_of_mem_doubleCoset hj''] at h1
    rw [← cellRank_of_mem_doubleCoset hg] at h2
    rw [← h1, ← h2]
  · exact hs hij

end Cells

section CellsTopology

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] {n : ℕ}
  {β γ : Fin n → ℕ}

theorem closure_doubleCoset_subset_of_antitone {k : ℕ} {w : Fin k → Equiv.Perm (Fin n)}
    (hcov : ∀ g : GL (Fin n) F, ∃! j, g ∈ doubleCoset (blockPermMatrix F (w j))
      (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ))
    (hanti : Antitone fun j => cellHeight β γ (blockPermMatrix F (w j))) (j : Fin k) :
    closure (doubleCoset (blockPermMatrix F (w j)) (blockParabolic F β : Set (GL (Fin n) F))
        (blockParabolic F γ)) ⊆
      ⋃ l : Fin k, ⋃ (_ : j ≤ l), doubleCoset (blockPermMatrix F (w l))
        (blockParabolic F β : Set (GL (Fin n) F)) (blockParabolic F γ) := by
  intro x hx
  obtain ⟨l, hl, -⟩ := hcov x
  refine mem_iUnion₂.2 ⟨l, ?_, hl⟩
  rcases closure_doubleCoset_subset _ hx with h | h
  · obtain ⟨j', -, hu⟩ := hcov x
    have h1 := hu j h
    have h2 := hu l hl
    rw [h1, h2]
  · by_contra hjl
    have := hanti (le_of_lt (not_le.1 hjl))
    rw [Set.mem_setOf_eq, cellHeight_of_mem_doubleCoset hl] at h
    exact absurd this (not_le.2 h)

end CellsTopology

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.closure_doubleCoset_subset_of_antitone
#print axioms GlobalTheory.GLp.exists_cellEnumeration
