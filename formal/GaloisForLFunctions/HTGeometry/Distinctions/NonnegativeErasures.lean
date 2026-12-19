import GaloisForLFunctions.HTGeometry.Distinctions.SendDefault

/-!
# Positivity forces actual default records

Even a nonlinear operation defined only on nonnegative inputs
forces a common possible exterior. Choose any occupied output
on a point input. Its exterior must recur on every other point
input while the retained readings are forced by positivity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R} {o : Set I}

def PositiveErase (C : Set (Set I)) (A : Set I) (p : (Set I → R) → Set I → R) :=
  (∀ w, Supported C w → Positive w →
    Supported C (p w) ∧ Positive (p w) ∧ Agree (p w) w A) ∧
  ∀ B w v, Supported C w → Supported C v → Positive w → Positive v →
    Agree w v (A ∩ B) → Agree (p w) (p v) B

omit [IsOrderedAddMonoid R] in
theorem Erases.positive (h : Erases C A p)
    (t : ∀ w, Supported C w → Positive w → Positive (p w)) :
    PositiveErase C A p :=
  ⟨fun _ s v => ⟨h.1 _ s,t _ s v,h.2.1 _ s⟩,fun B w v s u _ _ => h.2.2 B w v s u⟩

theorem Allowed.positive (a : Allowed C A o) :
    PositiveErase C A (send (R := R) (patch A o)) :=
  a.sends.positive (fun _ _ v => v.send _)

theorem PositiveErase.default (a : PositiveErase C A p) (s : S ∈ C)
    (r' : 0 ≤ r) (k : p (pointMass S r) o ≠ 0) : Allowed C A o := by
  intro T t
  have g := a.1 _ (point_supported s r) (point_positive S r')
  obtain ⟨u,b,h⟩ := a.1 _ (point_supported t r) (point_positive T r')
  have e : Agree (pointMass S r) (pointMass T r) (A ∩ Aᶜ) :=
    point_agree r (fun _ j => (j.2 j.1).elim)
  have c := a.2 Aᶜ _ _ (point_supported s r) (point_supported t r)
    (point_positive S r') (point_positive T r') e
  obtain ⟨V,n,w⟩ := g.2.1.partner c k
  have l : V ∈ C := by_contra fun f => n (u V f)
  exact patch_eq (b.concentrated h n) w ▸ l

def PositiveAt (C : Set (Set I)) (A : Set I) (R : Type*) [AddCommGroup R] [LinearOrder R] :=
  ∃ p : (Set I → R) → Set I → R, PositiveErase C A p

variable [Nontrivial R]

theorem positive_at : PositiveAt C A R ↔ ∃ o, Allowed C A o := by
  constructor
  · rintro ⟨p,t⟩
    by_cases g : C.Nonempty
    · obtain ⟨S,s⟩ := g
      obtain ⟨r,m⟩ := exists_gt (0 : R)
      have a := (t.1 _ (point_supported s r) (point_positive S m.le)).2.2
      obtain ⟨o,q⟩ := mass_ne_zero (show moment (p (pointMass S r)) ∅ ≠ 0 by
        rw [a.sample (Set.empty_subset _),point_empty]; exact m.ne')
      exact ⟨o,t.default s m.le q⟩
    exact ⟨∅,fun _ s => (g ⟨_,s⟩).elim⟩
  exact fun ⟨_,a⟩ => ⟨_,a.positive⟩

theorem positive_single : (∀ i, PositiveAt C ({i} : Set I)ᶜ R) ↔ ∃ o, Center C o := by
  simp only [positive_at,single_choices]

theorem positive_all : (∀ A, PositiveAt C A R) ↔ ∃ o, Center C o :=
  ⟨fun h => (positive_single (R := R)).mp fun _ => h _,fun ⟨_,a⟩ _ => ⟨_,(a _).positive⟩⟩

theorem coherent_positive :
    (∃ F : Set I → (Set I → R) → Set I → R, Stable C F ∧
      ∀ A w, Supported C w → Positive w → Positive (F A w)) ↔ ∃ o, Center C o :=
  ⟨fun ⟨_,p,t⟩ => (positive_all (R := R)).mp (fun A => ⟨_,(p.1 A).positive (t A)⟩),
    fun ⟨_,a⟩ => ⟨_,a.stable,fun _ _ _ h => h.send _⟩⟩

#print axioms PositiveErase.default
#print axioms positive_at
#print axioms positive_single
#print axioms positive_all
#print axioms coherent_positive

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
