import GaloisForLFunctions.HTGeometry.UniformObservations.StaticAmbiguity

/-!
# Exact number of binary inputs for the marked shape criterion

Zero inputs suffice if all shapes are lines or squares. One suffices
for a nonsquare size. Two are necessary and sufficient when the size
admits a square and also an unequal rectangle with both sides nontrivial.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture Intrinsic

variable {E : Type*} [Fintype E]

/-- Equal answer strings must give the same truth value for the specified
property. The quantification includes every admissible labelling. -/
def Determines (P : Set (E → ℂ) → Prop) (k : ℕ) : Prop :=
  ∃ q : Fin k → E → ℂ, ∀ N M : Set (Set E),
    Mixes (accepted (returned N)) → Mixes (accepted (returned M)) →
    (∀ i, q i ∈ accepted (returned N) ↔ q i ∈ accepted (returned M)) →
    (P (accepted (returned N)) ↔ P (accepted (returned M)))

theorem determines_congr {P Q : Set (E → ℂ) → Prop}
    (e : ∀ N : Set (Set E), Mixes (accepted (returned N)) →
      (P (accepted (returned N)) ↔ Q (accepted (returned N)))) (k : ℕ) :
    Determines P k ↔ Determines Q k := by
  unfold Determines
  apply exists_congr
  intro q
  constructor
  · exact fun h N M u v t => (e N u).symm.trans ((h N M u v t).trans (e M v))
  exact fun h N M u v t => (e N u).trans ((h N M u v t).trans (e M v).symm)

def OtherShape (n : ℕ) : Prop := ∃ a b : ℕ, a*b = n ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b

def SquareSize (n : ℕ) : Prop := ∃ d : ℕ, d*d = n

def questions (n : ℕ) : ℕ :=
  if OtherShape n then if SquareSize n then 2 else 1 else 0

def Knows (o : E) := Determines (fun B => Predicts B o)

theorem knows_two (o : E) : Knows o 2 := by
  refine ⟨![test o 1,test o (boundary (Fintype.card E))],fun N M g h e => ?_⟩
  change Predicts (accepted (returned N)) o ↔ Predicts (accepted (returned M)) o
  rw [two_tests o g,two_tests o h]
  exact or_congr (not_congr (e 0)) (e 1)

private theorem only_shapes (o : E) (u : ¬ OtherShape (Fintype.card E))
    {N : Set (Set E)} (g : Mixes (accepted (returned N))) : Predicts (accepted (returned N)) o := by
  obtain ⟨_,h⟩ := g.responds
  rw [predicts_iff h]
  by_contra bad
  exact u ⟨_,_,sizes_product h,fun p => bad (.inl p),fun p => bad (.inr (.inl p)),
    fun p => bad (.inr (.inr p))⟩

theorem knows_zero (o : E) : Knows o 0 ↔ ¬ OtherShape (Fintype.card E) := by
  constructor
  · rintro ⟨_,p⟩ ⟨a,b,n,l,r,d⟩
    let e : E ≃ Fin a × Fin b := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,n])
    have t : Predicts (accepted (returned (arranged e))) o :=
      (p _ _ (closed (flat E)) (closed_table e) (fun i => Fin.elim0 i)).mp (flat_predicts o)
    rw [prediction,Fintype.card_fin,Fintype.card_fin] at t
    exact d ((t.resolve_left l).resolve_left r)
  intro u
  exact ⟨Fin.elim0,fun _ _ g h _ => iff_of_true (only_shapes o u g) (only_shapes o u h)⟩

theorem nonsquare (o : E) (s : ¬ SquareSize (Fintype.card E))
    {N : Set (Set E)} (g : Mixes (accepted (returned N))) :
    Predicts (accepted (returned N)) o ↔ test o 1 ∉ accepted (returned N) := by
  obtain ⟨_,h⟩ := g.responds
  rw [two_tests o g,second_test h o]
  apply or_iff_left
  intro e
  exact s ⟨_,by rw [← sizes_product h,e]⟩

theorem knows_one (o : E) (u : OtherShape (Fintype.card E)) :
    Knows o 1 ↔ ¬ SquareSize (Fintype.card E) := by
  refine ⟨?_,fun s => ⟨fun _ => test o 1,fun _ _ g h t => ?_⟩⟩
  · rintro ⟨q,v⟩ ⟨d,eq⟩
    obtain ⟨a,b,n,l,r,w⟩ := u
    let e : E ≃ Fin d × Fin d := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,eq])
    let f : E ≃ Fin a × Fin b := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,n])
    obtain ⟨N,M,g,h,p,t,i⟩ := ambiguous o e f l r w (q 0)
    exact t ((v _ _ g h (fun j => by rw [Subsingleton.elim j 0]; exact i)).mp p)
  exact (nonsquare o s g).trans ((not_congr (t 0)).trans (nonsquare o s h).symm)

theorem least (o : E) : IsLeast {k | Knows o k} (questions (Fintype.card E)) := by
  by_cases u : OtherShape (Fintype.card E)
  · have no : ¬ Knows o 0 := fun q => (knows_zero o).mp q u
    rw [questions,if_pos u]
    by_cases s : SquareSize (Fintype.card E)
    · rw [if_pos s]
      refine ⟨knows_two o,fun k t => ?_⟩
      have a : k ≠ 0 := by rintro rfl; exact no t
      have b : k ≠ 1 := by rintro rfl; exact (knows_one o u).mp t s
      omega
    rw [if_neg s]
    refine ⟨(knows_one o u).mpr s,fun k t => ?_⟩
    have a : k ≠ 0 := by rintro rfl; exact no t
    omega
  rw [questions,if_neg u]
  exact ⟨(knows_zero o).mpr u,fun _ _ => Nat.zero_le _⟩

theorem at_sixteen : questions 16 = 2 := by
  rw [questions,if_pos (show OtherShape 16 from
    ⟨2,8,rfl,by decide,by decide,by decide⟩),if_pos (show SquareSize 16 from ⟨4,rfl⟩)]

#print axioms determines_congr
#print axioms knows_two
#print axioms knows_zero
#print axioms nonsquare
#print axioms knows_one
#print axioms least
#print axioms at_sixteen

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
