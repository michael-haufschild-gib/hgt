import Mathlib.Topology.Algebra.Group.Quotient

/-! Equivariance of a finite-level character on the limiting subgroup holds on a sufficiently deep level by compactness. -/

noncomputable section

open Set Filter Topology

namespace UpperTheory.V.Kum

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group D] [TopologicalSpace D] [DiscreteTopology D] [IsTopologicalGroup D]

theorem continuous_character_of_open_ker {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] (ψ : X →* D) (hψ : IsOpen (ψ.ker : Set X)) : Continuous ψ := by
  refine continuous_of_continuousAt_one ψ ?_
  rw [ContinuousAt, map_one, nhds_discrete D, Filter.tendsto_pure]
  exact hψ.mem_nhds ψ.ker.one_mem

theorem exists_equivariant_character_refinement
    (H : Subgroup G) [H.Normal] (L : ℕ → Subgroup G) (hL : Antitone L)
    (hnorm : ∀ n, (L n).Normal) (hclosed : ∀ n, IsClosed (L n : Set G))
    (hH : (H : Set G) = ⋂ n, (L n : Set G)) (n : ℕ)
    (χ : H →* D) (ψ : L n →* D) (hψ : IsOpen (ψ.ker : Set (L n)))
    (hagree : ∀ x : H, ∀ hx : x.val ∈ L n, ψ ⟨x.val, hx⟩ = χ x)
    (ρ : G → D → D) (hρ : Continuous (Function.uncurry ρ))
    (hχ : ∀ (g : G) (x : H),
      χ ⟨g * x.val * g⁻¹, (inferInstance : H.Normal).conj_mem x.val x.2 g⟩ = ρ g (χ x)) :
    ∃ m : ℕ, ∀ (g : G) (x : L (n + m)),
      ψ ⟨g * x.val * g⁻¹, (hnorm n).conj_mem x.val (hL (Nat.le_add_right n m) x.2) g⟩ =
        ρ g (ψ ⟨x.val, hL (Nat.le_add_right n m) x.2⟩) := by
  letI : CompactSpace (L n) := isCompact_iff_compactSpace.mp (hclosed n).isCompact
  let conjugate (p : G × L n) : L n :=
    ⟨p.1 * p.2.val * p.1⁻¹, (hnorm n).conj_mem p.2.val p.2.2 p.1⟩
  have hconj : Continuous conjugate :=
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv).subtype_mk _
  have hcont := continuous_character_of_open_ker ψ hψ
  let U : Set (G × L n) := {p | ψ (conjugate p) = ρ p.1 (ψ p.2)}
  have hopen : IsOpen U :=
    (isOpen_discrete {q : D × D | q.1 = q.2}).preimage
      ((hcont.comp hconj).prodMk (hρ.comp (continuous_fst.prodMk (hcont.comp continuous_snd))))
  let V (m : ℕ) : Set (G × L n) := {p | p.2.val ∈ L (n + m)}
  have hclosedV (m : ℕ) : IsClosed (V m) :=
    (hclosed (n + m)).preimage (continuous_subtype_val.comp continuous_snd)
  have hfilter (i j : ℕ) : ∃ r, V r ⊆ V i ∧ V r ⊆ V j :=
    ⟨max i j, fun _ hx => hL (Nat.add_le_add_left (le_max_left i j) n) hx,
      fun _ hx => hL (Nat.add_le_add_left (le_max_right i j) n) hx⟩
  obtain ⟨m, hm⟩ := exists_subset_nhds_of_compactSpace hfilter hclosedV (U := U) fun p hp => by
    apply hopen.mem_nhds
    have hx : p.2.val ∈ H := by
      change p.2.val ∈ (H : Set G)
      rw [hH, Set.mem_iInter]
      exact fun i => hL (Nat.le_add_left i n) (Set.mem_iInter.mp hp i)
    let x : H := ⟨p.2.val, hx⟩
    let y : H := ⟨p.1 * x.val * p.1⁻¹, (inferInstance : H.Normal).conj_mem x.val x.2 p.1⟩
    change ψ ⟨y.val, _⟩ = ρ p.1 (ψ ⟨x.val, _⟩)
    rw [hagree y _, hagree x _]
    exact hχ p.1 x
  refine ⟨m, fun g x => hm (show (g, (⟨x.val, hL (Nat.le_add_right n m) x.2⟩ : L n)) ∈ V m from x.2)⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_equivariant_character_refinement
