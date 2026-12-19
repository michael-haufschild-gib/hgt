import GaloisForLFunctions.HTGeometry.Distinctions.Families.DualLoss

/-!
# What minimal nonempty rows force in all separating reports

If x lies in a minimal row K and y rises to half after x is
fixed absent, at least two union labels must be lost. When y lies
in K, the row K itself cannot be an opposite union. Otherwise,
pairing K with all 01 rows already supplies both losses.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C P : Set (Set I)} {R S K : Set I} {x y : I}

/-- The atoms of the inclusion order with the empty row adjoined. -/
def atoms (C : Set (Set I)) :=
  {K ∈ C | K.Nonempty ∧ ∀ S ∈ C, S.Nonempty → S ⊆ K → K ⊆ S}

theorem atoms_below (b : K ⊆ R) : K ∈ atoms (below C R) ↔ K ∈ atoms C :=
  ⟨fun k => ⟨k.1.1,k.2.1,fun S s n l => k.2.2 S ⟨s,l.trans b⟩ n l⟩,
    fun k => ⟨⟨k.1,b⟩,k.2.1,fun S s => k.2.2 S s.1⟩⟩

theorem atom_not_join (k : K ∈ atoms C) (p : x ∈ K) (P : Set (Set I)) (y : I) :
    K ∉ Prod.fst '' labelled C P x y := by
  rintro ⟨_,⟨S,s,T,_,rfl⟩,w⟩
  change S ∪ T = K at w
  have l : S ⊆ K := w ▸ Set.subset_union_left
  exact s.1.2 (k.2.2 S s.1.1 ⟨y,s.2⟩ l p)

/-- Any legal test fitting both the atom and a negative row is empty.
Consequently the atom's report cannot erase a varying bit. -/
theorem atom_report_injective (p : P ⊆ C) (k : K ∈ atoms C) (v : x ∈ K)
    (i : Set.InjOn (report P) (opposite C x y)) :
    Set.InjOn (fun S => (S ∪ K,report P S ∪ report P K)) (opposite C x y) := by
  have z (S) (s : S ∈ opposite C x y) (T : Set I) (U)
      (a : U ∈ report P S) (b : U ∈ report P K) : U ∈ report P T := by
    refine ⟨a.1,fun j m => ?_⟩
    exact (s.1.2 (a.2 (k.2.2 U (p a.1) ⟨j,m⟩ b.2 v))).elim
  intro S s T t e
  have h : report P S ∪ report P K = report P T ∪ report P K := congrArg Prod.snd e
  refine i s t (Set.ext fun U => ⟨fun a => ?_,fun b => ?_⟩)
  · exact ((Set.ext_iff.mp h U).mp (Or.inl a)).elim id (z S s T U a)
  exact ((Set.ext_iff.mp h U).mpr (Or.inl b)).elim id (z T t S U b)

variable [Finite I]

theorem atom_subset (s : S ∈ C) (m : S.Nonempty) : ∃ K ∈ atoms C, K ⊆ S := by
  let A := {K ∈ C | K.Nonempty ∧ K ⊆ S}
  obtain ⟨K,⟨k,n,l⟩,r⟩ := (Set.toFinite A).exists_minimal ⟨S,s,m,Set.Subset.rfl⟩
  exact ⟨K,⟨k,n,fun T t q f => r ⟨t,q,f.trans l⟩ f⟩,l⟩

theorem atom_union_cost (p : P ⊆ C) (k : K ∈ atoms C) (v : x ∈ K)
    (w : y ∉ K) (i : Set.InjOn (report P) (opposite C x y)) :
    unionLoss C x y K ≤ dualLoss C P x y := by
  let A := (fun S => (S ∪ K,report P S ∪ report P K)) '' opposite C x y
  have l : A ⊆ labelled C P x y := by
    rintro _ ⟨S,s,rfl⟩
    exact ⟨S,s,K,⟨⟨k.1,w⟩,v⟩,rfl⟩
  have r : A.ncard = (opposite C x y).ncard := (atom_report_injective p k v i).ncard_image
  have f : Prod.fst '' A = (fun S => S ∪ K) '' opposite C x y := by
    unfold A
    rw [Set.image_image]
  have b := image_loss_mono Prod.fst l
  rw [r,f] at b
  exact b

theorem atom_dual_cost (u : UnionClosed C) (e : ∅ ∈ C)
    (n : ∀ z, ¬ Abundant C z) (a : Abundant (negative C x) y)
    (k : K ∈ atoms C) (v : x ∈ K) (p : P ⊆ C)
    (i : Set.InjOn (report P) (opposite C x y))
    (j : Set.InjOn (report P) (opposite C y x)) :
    2 ≤ dualLoss C P x y := by
  by_cases w : y ∈ K
  · have f : Prod.fst '' labelled C P x y ⊂ bothYes C x y :=
      ⟨labelled_rows u P x y,fun h => atom_not_join k v P y (h ⟨⟨k.1,v⟩,w⟩)⟩
    have t := Set.ncard_lt_ncard f
    have r := label_count u e p (n y) a i j
    have g := (shortfall_eq (n y)).1
    unfold dualLoss
    omega
  exact (two_union_collisions u n a k.1 v).trans (atom_union_cost p k v w i)

#print axioms atoms_below
#print axioms atom_not_join
#print axioms atom_report_injective
#print axioms atom_subset
#print axioms atom_union_cost
#print axioms atom_dual_cost

end GaloisForLFunctions.HTGeometry.Distinctions.Families
