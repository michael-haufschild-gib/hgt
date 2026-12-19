import GaloisForLFunctions.HTGeometry.Distinctions.ExtendingResets

/-!
# Simultaneous choice follows from individual choice

In a finite family closed under common refinement, any
coherent choices made on a lower set extend to the entire
family. Individual admissibility is the only obstruction.
When joins are present composition must represent them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

def Refines (S : Set (Setoid X)) := ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S

def Lower (S U : Set (Setoid X)) := ∀ K ∈ U, ∀ L ∈ S, L ≤ K → L ∈ U

theorem Family.complete (s : S.Finite) (m : Refines S) (k : ∀ K ∈ S, Splits H K)
    (u : U ⊆ S) (a : Lower S U) (p : Family H U F) :
    ∃ G, Family H S G ∧ ∀ L ∈ U, G L = F L := by
  let pool := {V | V ⊆ S ∧ Lower S V ∧ U ⊆ V ∧ ∃ G, Family H V G ∧ ∀ L ∈ U, G L = F L}
  have t : pool.Finite := s.powerset.subset fun _ h => h.1
  have h : U ∈ pool := ⟨u,a,Set.Subset.rfl,F,p,fun _ _ => rfl⟩
  obtain ⟨V,⟨l,d,i,G,g,r⟩,z⟩ := t.exists_maximal ⟨_,h⟩
  by_cases v : S ⊆ V
  · exact ⟨G,(Set.Subset.antisymm l v) ▸ g,r⟩
  obtain ⟨K,⟨b,n⟩,y⟩ := (s.subset (show S \ V ⊆ S from Set.sdiff_subset)).exists_minimal
    (Set.sdiff_nonempty.mpr v)
  have x (L) (c : L ∈ V) : K ⊓ L ∈ V := d _ c _ (m _ b _ (l c)) inf_le_right
  obtain ⟨J,j,w⟩ := g.extend (s.subset l) (k _ b) x n
  have q : insert K V ∈ pool := by
    refine ⟨Set.insert_subset b l,?_,i.trans (Set.subset_insert _ _),J,j,fun L c =>
      (w L (i c)).trans (r L c)⟩
    rintro L (e|f) R c h
    · subst L
      by_cases t : R ∈ V
      · exact .inr t
      exact .inl (le_antisymm h (y ⟨c,t⟩ h))
    exact .inr (d _ f _ c h)
  exact (n (z q (Set.subset_insert _ _) (Or.inl rfl))).elim

theorem simultaneous (s : S.Finite) (m : Refines S) :
    (∃ F, Family H S F) ↔ ∀ K ∈ S, Splits H K := by
  constructor
  · rintro ⟨F,p⟩ K k
    exact ⟨_,p.1 K k⟩
  intro k
  have a : Family H ∅ (fun _ => id) := ⟨fun _ t => t.elim,fun _ t => t.elim⟩
  obtain ⟨F,p,_⟩ := a.complete s m k (Set.empty_subset _) (fun _ t => t.elim)
  exact ⟨F,p⟩

theorem simultaneous_slices (s : S.Finite) (m : Refines S) :
    (∃ F, Family H S F) ↔ ∀ K ∈ S, K ∈ closure H ∧ ∃ V, Slice H K V := by
  simp only [simultaneous s m,splits_iff]

#print axioms Family.complete
#print axioms simultaneous
#print axioms simultaneous_slices

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
