import GaloisForLFunctions.HTGeometry.Distinctions.OrderMaps

/-!
# Three distinct output classes force single comparison thresholds

The cuts identified by each comparison form a linear kernel. Three
comparisons seeing three distinct output classes cover the cut space
by three proper kernels. Their membership patterns force each kernel
to have index two. The corresponding threshold is a single atom.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {K L M : Set (Set Y)} {F : Setoid Y → Setoid X}

private theorem misses (a : Linear K) (b : Linear L) (k : K ≠ Set.univ) (l : L ≠ Set.univ) :
    ∃ S, S ∉ K ∧ S ∉ L := by
  obtain ⟨S,i⟩ := Set.nonempty_compl.mpr k
  obtain ⟨T,j⟩ := Set.nonempty_compl.mpr l
  by_cases s : S ∈ L
  · by_cases t : T ∈ K
    · exact ⟨toggle S T,fun h => i ((a.shift t S).mp (by rw [toggle_commute]; exact h)),
        fun h => j ((b.shift s T).mp h)⟩
    exact ⟨T,t,j⟩
  exact ⟨S,i,s⟩

private theorem opposite_branches (b : Linear L) (c : Linear M)
    (w : ∀ S, S ∈ M ↔ (S ∈ K ↔ S ∈ L))
    {S T : Set Y} (i : S ∉ K) (j : T ∉ K) (s : S ∈ L) (t : T ∉ L) :
    toggle S T ∈ K := by
  have u : S ∉ M := fun k => i ((w S).mp k |>.mpr s)
  have v : T ∈ M := (w T).mpr (iff_of_false j t)
  have p : toggle S T ∉ L := fun k => t ((b.shift s _).mp k)
  have q : toggle S T ∉ M := fun k => u ((c.shift v _).mp (by rw [toggle_commute]; exact k))
  exact by_contra fun n => q ((w _).mpr (iff_of_false n p))

private theorem parallel (a : Linear K) {S T U : Set Y} (p : toggle S U ∈ K)
    (q : toggle T U ∈ K) : toggle S T ∈ K := by
  have w := a.2 p q
  rwa [toggle_commute T U,toggle_assoc,toggle_twice] at w

theorem three_kernels (a : Linear K) (b : Linear L) (c : Linear M)
    (k : K ≠ Set.univ) (l : L ≠ Set.univ) (m : M ≠ Set.univ)
    (w : ∀ S, S ∈ M ↔ (S ∈ K ↔ S ∈ L)) : Character K := by
  intro S T
  by_cases i : S ∈ K
  · rw [a.shift i]; tauto
  by_cases j : T ∈ K
  · rw [toggle_commute,a.shift j]; tauto
  refine iff_of_true ?_ (iff_of_false i j)
  by_cases s : S ∈ L
  · by_cases t : T ∈ L
    · obtain ⟨U,p,q⟩ := misses a b k l
      exact parallel a (opposite_branches b c w i p s q) (opposite_branches b c w j p t q)
    exact opposite_branches b c w i j s t
  by_cases t : T ∈ L
  · rw [toggle_commute]
    exact opposite_branches b c w j i t s
  obtain ⟨U,p,q⟩ := misses a c k m
  have g : U ∈ L := by_contra fun n => q ((w U).mpr (iff_of_false p n))
  have z := opposite_branches b c w p i g s
  have y := opposite_branches b c w p j g t
  rw [toggle_commute] at z y
  exact parallel a z y

theorem maximal (c : Character K) (l : Linear L) (p : K ⊆ L) (m : L ≠ Set.univ) : K = L := by
  refine Set.Subset.antisymm p ?_
  intro S i
  by_contra j
  apply m
  apply Set.eq_univ_of_forall
  intro T
  by_cases k : T ∈ K
  · exact p k
  exact (l.shift i T).mp (p ((c S T).mpr (iff_of_false j k)))

def coarser (r : Setoid Y) := {S | r ≤ questionOf S}

theorem coarser_linear (r : Setoid Y) : Linear (coarser r) := by
  refine ⟨Setoid.le_def.mpr (fun {_ _} _ => rfl),?_⟩
  intro S T i j
  apply Setoid.le_def.mpr
  intro x y k
  change r ≤ questionOf S at i
  change r ≤ questionOf T at j
  have a := (asks _ _ _).mp (i k)
  have b := (asks _ _ _).mp (j k)
  rw [asks,mem_toggle,mem_toggle,a,b]

theorem coarser_sub {p q : Setoid Y} : coarser p ⊆ coarser q ↔ q ≤ p := by
  constructor
  · intro t
    apply coatoms_detect.mp (coatomistic Y)
    intro r n k
    obtain ⟨S,rfl⟩ := narrow_iff.mp (coatom_iff.mp n).2
    exact t (show S ∈ coarser p from k)
  intro h S i
  exact h.trans i

theorem proper {p : Setoid Y} : coarser p ≠ Set.univ ↔ p ≠ ⊥ := by
  refine ⟨fun k => ?_,fun n e => n (le_antisymm ?_ bot_le)⟩
  · rintro rfl
    exact k (Set.eq_univ_of_forall fun S => (show (⊥ : Setoid Y) ≤ questionOf S from bot_le))
  exact coarser_sub.mp (by rw [e]; exact Set.subset_univ _)

theorem single_loss {p : Setoid Y} (c : Character (coarser p)) (n : p ≠ ⊥) : IsAtom p := by
  refine ⟨n,fun q i => by_contra fun m => ?_⟩
  have w := maximal c (coarser_linear q) (coarser_sub.mpr i.le) (proper.mpr m)
  exact i.not_ge (coarser_sub.mp w.ge)

namespace Lawful
variable (h : Lawful F)
include h

theorem at_cut (S : Set Y) (x y : X) :
    F (questionOf S) x y ↔ S ∈ coarser (threshold F x y) :=
  Simultaneous.comparison h.1 _ _ _

theorem active {x y : X} (n : ¬ F ⊥ x y) : threshold F x y ≠ ⊥ :=
  fun e => n ((Simultaneous.comparison h.1 _ _ _).mpr e.le)

theorem atomic (k : ¬Narrow (F ⊥)) {x y : X} (n : ¬F ⊥ x y) : IsAtom (threshold F x y) := by
  obtain ⟨z,u,v⟩ := three_classes k n
  refine single_loss (three_kernels (coarser_linear _) (coarser_linear (threshold F x z))
    (coarser_linear (threshold F y z)) (proper.mpr (h.active n)) (proper.mpr (h.active u))
    (proper.mpr (h.active v)) ?_) (h.active n)
  intro S
  rw [← h.at_cut,← h.at_cut,← h.at_cut]
  exact narrow_triangle (h.2 _ (narrow_question S)) x y z

end Lawful

#print axioms three_kernels
#print axioms maximal
#print axioms coarser_linear
#print axioms coarser_sub
#print axioms single_loss
#print axioms Lawful.atomic

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
