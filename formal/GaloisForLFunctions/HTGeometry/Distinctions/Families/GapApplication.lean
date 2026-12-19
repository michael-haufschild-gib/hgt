import GaloisForLFunctions.HTGeometry.Distinctions.Families.AffineUnions

/-!
# Two geometric alternatives for a deficit

A simultaneous parity obstruction has a first detectable order. It
either has many rows relative to that order, or consists of an affine
cube on which every active probe contains a translation direction.
This holds inside any collection of unpaired negatives outnumbering
the unpaired positives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Gap Contrast.Margins

variable {I : Type*} {C X U : Set (Set I)} {i : I} {D K : Set I}

section Minimal

variable [Fintype I] {w : Set I → ZMod 2}

private theorem first_detector (m : (Contrast.occupied w).Nonempty)
    (l : Contrast.occupied w ⊆ stuck C i) : ∃ D, i ∉ D ∧ Exact entry w D := by
  let P := {D | Contrast.Detects entry w D}
  have a : ({i}ᶜ : Set I) ∈ P := detects_elsewhere m l
  obtain ⟨_,⟨D,p,rfl⟩,h⟩ := ((Set.toFinite P).image Set.ncard).exists_minimal
    ⟨_,Set.mem_image_of_mem _ a⟩
  have e : Exact entry w D := ⟨Set.toFinite _,fun A _ b d =>
    b.not_ge (h (Set.mem_image_of_mem _ (show A ∈ P from d)) b.le),p⟩
  obtain ⟨S,s,t⟩ := Contrast.weight_inside (all_patterns_live e.essential {i})
  exact ⟨D,fun q => (l t).1.2 ((match_iff.mp s _ q).mpr rfl),e⟩

private theorem cube_survives (u : UnionClosed C) (l : Contrast.occupied w ⊆ stuck C i)
    (q : ∀ T ∈ rigid C i, Contrast.total w (𝒫 T) = 0)
    (a : Contrast.Tight entry w D) (k : K ∈ affirmative C i) (g : Disjoint D K) :
    Contrast.occupied w ⊆ erased C i K := by
  intro S s
  obtain ⟨T,t,p⟩ := erased_patterns u l q a.1 k g S
  exact (a.separated s t.1 p).symm ▸ t.2

end Minimal

/-- Every disjoint probe permits erasure on every input. For a probe
retaining even one output a direction inside it pairs the whole cube. -/
def AffineObstruction (C U : Set (Set I)) (i : I) (D : Set I) : Prop :=
  U.ncard = 2 ^ D.ncard ∧ AffineRows U ∧
    (∀ K ∈ affirmative C i, Disjoint D K → U ⊆ erased C i K) ∧
    ∀ K ∈ affirmative C i, (∃ S ∈ U, S ∪ K ∈ rigid C i) → ∃ A ⊆ K, Direction U A

variable [Finite I]

theorem obstruction_inside (u : UnionClosed C) (l : X ⊆ stuck C i)
    (b : (rigid C i).ncard < X.ncard) :
    ∃ U ⊆ X, ∃ D : Set I, i ∉ D ∧ D ∈ shattered U ∧
      2 ^ D.ncard ≤ U.ncard ∧ U.ncard ≤ (rigid C i).ncard + 1 ∧
      (∀ K ∈ affirmative C i, Disjoint D K → D ∈ shattered (U ∩ erased C i K)) ∧
      (3 * 2 ^ D.ncard ≤ 2 * U.ncard ∨ AffineObstruction C U i D) := by
  letI := Fintype.ofFinite I
  obtain ⟨w,m,r,h,q⟩ := silent_weights b (fun T => 𝒫 T)
  have p := r.trans l
  obtain ⟨D,d,e⟩ := first_detector m p
  refine ⟨_,r,D,d,?_,e.essential.occupied_size,h,
    fun _ k g => erased_patterns u p q e.essential k g,?_⟩
  · intro O
    obtain ⟨S,s,t⟩ := Contrast.weight_inside (all_patterns_live e.essential O)
    exact ⟨S,t,s⟩
  rcases affine_gap e with a|⟨a,f⟩
  · exact .inl a
  refine .inr ⟨a.2.1,f,fun _ k g => cube_survives u p q a k g,?_⟩
  rintro K k ⟨S,s,t⟩
  have z : ∀ T ∈ rigid C i, Even {R ∈ Contrast.occupied w | R ∪ K = T}.ncard := by
    intro T v
    have j := silent_unions u p q k T v
    rw [parity_count,ZMod.natCast_eq_zero_iff_even] at j
    exact j
  exact ((f.probe_iff _ K).mp z).resolve_left fun v => v _ s t

/-- Either a small pattern survives every disjoint probe or an affine
subset of the unpaired negatives loses a direction to every active probe. -/
theorem rare_gap (u : UnionClosed C) (n : ¬ Abundant C i) :
    ∃ D : Set I, i ∉ D ∧ D ∈ shattered (stuck C i) ∧
      2 ^ D.ncard ≤ (rigid C i).ncard + 1 ∧
      ((3 * 2 ^ D.ncard ≤ 2 * ((rigid C i).ncard + 1) ∧
        ∀ K ∈ affirmative C i, Disjoint D K → D ∈ shattered (erased C i K)) ∨
       ∃ U ⊆ stuck C i, D ∈ shattered U ∧ AffineObstruction C U i D) := by
  obtain ⟨U,l,D,d,a,h,b,q,v⟩ := obstruction_inside u Set.Subset.rfl (rare_unpaired.mp n)
  refine ⟨D,d,fun O => ?_,h.trans b,?_⟩
  · obtain ⟨S,s,p⟩ := a O
    exact ⟨S,l s,p⟩
  rcases v with v|v
  · refine .inl ⟨by omega,fun K k g O => ?_⟩
    obtain ⟨S,s,p⟩ := q K k g O
    exact ⟨S,s.2,p⟩
  exact .inr ⟨U,l,a,v⟩

/-- Beyond two thirds of the support bound, only affine obstructions
need be tested. The separating probe may depend on the entire cube. -/
theorem abundant_of_gap (u : UnionClosed C)
    (p : ∀ D : Set I, i ∉ D → D ∈ shattered (stuck C i) →
      3 * 2 ^ D.ncard ≤ 2 * ((rigid C i).ncard + 1) →
      ∃ K ∈ affirmative C i, Disjoint D K ∧ D ∉ shattered (erased C i K))
    (q : ∀ U ⊆ stuck C i, U.Nonempty → AffineRows U → U.ncard ≤ (rigid C i).ncard + 1 →
      ∃ K ∈ affirmative C i, (∃ S ∈ U, S ∪ K ∈ rigid C i) ∧
        ∀ A ⊆ K, ¬ Direction U A) :
    Abundant C i := by
  by_contra n
  obtain ⟨D,d,h,b,⟨r,t⟩|⟨U,l,s,e⟩⟩ := rare_gap u n
  · obtain ⟨K,k,g,z⟩ := p D d h r
    exact z (t K k g)
  obtain ⟨R,a,_⟩ := s ∅
  obtain ⟨K,k,j,z⟩ := q U l ⟨R,a⟩ e.2.1 (e.1.le.trans b)
  obtain ⟨A,v,w⟩ := e.2.2.2 K k j
  exact z A v w

#print axioms obstruction_inside
#print axioms rare_gap
#print axioms abundant_of_gap

end GaloisForLFunctions.HTGeometry.Distinctions.Families
