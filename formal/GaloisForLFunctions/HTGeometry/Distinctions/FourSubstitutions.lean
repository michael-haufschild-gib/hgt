import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeObstructions

/-!
# Rigidity of a change supported on one disagreement set

Every label a change moves gives a lower bound on its
support. If the different lower bounds are incomparable,
the only possibilities at one bound are doing nothing,
copying in either direction and exchanging.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

open Statements.Experiments


theorem changes_one_label (d : Interprets r p s) (k : Faithful (family r))
    (n : point p ≠ point id) : ∃ i, i ≠ s i := by
  by_contra t
  exact point_ne.mp n ((d.id_iff k).mpr (funext fun i =>
    (show i = s i from by_contra fun m => t ⟨i,m⟩).symm))

theorem DistinctCuts.constrain (l : DistinctCuts r) (d : Interprets r p s)
    (n : i₁ ≠ i₂) (b : support (point p) ⊆ disagree r i₁ i₂) (i : decoded r) :
    s i = i ∨ s i = switch i₁ i₂ i := by
  by_cases m : i = s i
  · exact .inl m.symm
  have t := l i (s i) _ _ m n ((d.below _).trans b)
  exact .inr ((switch_left i (s i)).symm.trans (congrFun t _))

theorem options (_n : i ≠ j) {u : I → I}
    (h : ∀ k, u k = k ∨ u k = switch i j k) :
    u = id ∨ u = send i j ∨ u = send j i ∨ u = switch i j := by
  have a := h i
  have b := h j
  rw [switch_left] at a
  rw [switch_comm,switch_left] at b
  have f (k) (x : k ≠ i) (y : k ≠ j) : u k = k := by
    have t := h k
    rw [switch_out x y] at t
    exact t.elim id id
  rcases a with a|a <;> rcases b with b|b
  · left
    funext k
    by_cases x : k = i
    · exact x.symm ▸ a
    by_cases y : k = j
    · exact y.symm ▸ b
    exact f k x y
  · right; right; left
    funext k
    by_cases x : k = j
    · rw [x,sends,b]
    rw [unchanged x]
    by_cases y : k = i
    · rw [y,a]
    exact f k y x
  · right; left
    funext k
    by_cases x : k = i
    · rw [x,sends,a]
    rw [unchanged x]
    by_cases y : k = j
    · rw [y,b]
    exact f k x y
  right; right; right
  funext k
  by_cases x : k = i
  · rw [x,switch_left,a]
  by_cases y : k = j
  · rw [y,switch_comm,switch_left,b]
  rw [switch_out x y,f k x y]

theorem DistinctCuts.force (l : DistinctCuts r) (k : Faithful (family r))
    (m : NoCopies r) (d : Interprets r p s) (t : point p ≠ point id)
    (n : i₁ ≠ i₂) (b : support (point p) ⊆ disagree r i₁ i₂) :
    s = switch i₁ i₂ := by
  rcases options n (l.constrain d n b) with e|e|e|e
  · exact (point_ne.mp t ((d.id_iff k).mpr e)).elim
  · exact (m _ _ n (possible.mpr ⟨p,e ▸ d⟩)).elim
  · exact (m _ _ n.symm (possible.mpr ⟨p,e ▸ d⟩)).elim
  exact e

#print axioms changes_one_label
#print axioms DistinctCuts.constrain
#print axioms options
#print axioms DistinctCuts.force

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
