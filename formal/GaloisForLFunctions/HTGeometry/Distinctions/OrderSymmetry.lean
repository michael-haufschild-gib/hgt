import GaloisForLFunctions.HTGeometry.Distinctions.OrderMapsClassification

/-!
# Every reversible order transformation comes from places

For sources with at least three places, even a surjective map
preserving simultaneous observation and the first level is an
ordinary restriction. For isomorphisms the inducing map is a unique
bijection. This holds independently of the sizes of the sources.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y Z : Type*} {F : Setoid Y → Setoid X} {f g : X → Y}

theorem wide_bot [Nontrivial X] (t : Third X) : ¬Narrow (⊥ : Setoid X) := by
  obtain ⟨a,b,n⟩ := exists_pair_ne X
  obtain ⟨c,p,q⟩ := t a b
  exact fun k => p.symm (((k a b c).resolve_left n).resolve_left q.symm)

theorem onto_points (h : Lawful F) (k : ¬Narrow (⊥ : Setoid X))
    (s : Function.Surjective F) : FromPoints F := by
  obtain ⟨r,e⟩ := s ⊥
  have m : F ⊥ = ⊥ := le_bot_iff.mp ((h.1.monotone (bot_le : ⊥ ≤ r)).trans_eq e)
  rcases high h (by rw [m]; exact k) with i|⟨v,j,rfl⟩
  · exact i
  exact (j.not_surjective s).elim

theorem reflects (f : X → Y) : Setoid.comap f ⊥ = ⊥ ↔ Function.Injective f :=
  (exact_iff_bot).trans ⟨fun h _ _ => h _ _,fun h _ _ i => h i⟩

theorem detects [Nonempty X] (f : X → Y) :
    Function.Injective (Setoid.comap f) ↔ Function.Surjective f := by
  constructor
  · intro k y
    by_contra n
    have a (x : X) : f x ≠ y := fun l => n ⟨x,l⟩
    have t : questionOf {y} = ⊤ := k (Setoid.ext fun x z => iff_of_true
      ((asks _ _ _).mpr (iff_of_false (a x) (a z))) trivial)
    obtain ⟨x⟩ := ‹Nonempty X›
    exact a x (((asks _ _ _).mp (silent_iff_top.mp t y (f x))).mp rfl)
  intro g r s e
  apply Setoid.ext
  intro a b
  obtain ⟨x,rfl⟩ := g a
  obtain ⟨y,rfl⟩ := g b
  exact (show Setoid.comap f r x y ↔ Setoid.comap f s x y from by rw [e])

theorem pin {o x : X} (i : f o ≠ f x) (t : Setoid.comap f = Setoid.comap g) :
    g o = f o ∨ g o = f x := by
  have u : g o ≠ g x := by
    change ¬Setoid.comap g ⊥ o x
    rw [← t]; exact i
  have k : g o ∈ delta (Setoid.comap g) o x := by
    rw [delta_comap,singleton_sum u]; exact .inl rfl
  rw [← t,delta_comap,singleton_sum i] at k
  exact k

theorem points_unique (h : ¬Narrow (Setoid.comap f ⊥))
    (t : Setoid.comap f = Setoid.comap g) : f = g := by
  funext o
  have m : ∃ x, f o ≠ f x := by
    by_contra n
    have a (x) : f o = f x := by_contra fun p => n ⟨x,p⟩
    exact h fun x y _ => .inl ((a x).symm.trans (a y))
  obtain ⟨x,i⟩ := m
  obtain ⟨y,j,k⟩ := three_classes h (x := o) (y := x) i
  apply Eq.symm
  exact by_contra fun z => k (((pin i t).resolve_left z).symm.trans ((pin j t).resolve_left z))

theorem onto_unique (h : Lawful F) (k : ¬Narrow (⊥ : Setoid X)) (s : Function.Surjective F) :
    ∃! f : X → Y, Function.Injective f ∧ F = Setoid.comap f := by
  obtain ⟨r,e⟩ := s ⊥
  have m : F ⊥ = ⊥ := le_bot_iff.mp ((h.1.monotone (bot_le : ⊥ ≤ r)).trans_eq e)
  obtain ⟨f,j⟩ := onto_points h k s
  rw [j] at m
  exact ⟨f,⟨(reflects f).mp m,j⟩,fun g p =>
    (points_unique (f := f) (by rw [m]; exact k) (j.symm.trans p.2)).symm⟩

/-- Reindex observations along an equivalence of places. -/
def reindex (e : X ≃ Y) : Setoid Y ≃o Setoid X where
  toFun := Setoid.comap e
  invFun := Setoid.comap e.symm
  left_inv r := Setoid.ext fun x y => by
    change r (e (e.symm x)) (e (e.symm y)) ↔ r x y
    rw [e.apply_symm_apply,e.apply_symm_apply]
  right_inv r := Setoid.ext fun x y => by
    change r (e.symm (e x)) (e.symm (e y)) ↔ r x y
    rw [e.symm_apply_apply,e.symm_apply_apply]
  map_rel_iff' := by
    intro r s
    refine ⟨fun h => Setoid.le_def.mpr ?_,fun h => (pullback _).1.monotone h⟩
    intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact fun t => h (show Setoid.comap e r a b from t)

theorem reindex_apply (e : X ≃ Y) (r : Setoid Y) (x y : X) :
    reindex e r x y ↔ r (e x) (e y) := Iff.rfl

theorem reindex_id : reindex (Equiv.refl X) = OrderIso.refl _ := OrderIso.ext
  (funext fun _ => Setoid.ext fun _ _ => Iff.rfl)

theorem reindex_trans (e : X ≃ Y) (d : Y ≃ Z) :
    reindex (e.trans d) = (reindex d).trans (reindex e) := OrderIso.ext
  (funext fun _ => Setoid.ext fun _ _ => Iff.rfl)

theorem rigid [Nontrivial X] (t : Third X) :
    Function.Bijective (reindex (X := X) (Y := Y)) := by
  constructor
  · intro e d i
    have h : Setoid.comap e = Setoid.comap d := congrArg DFunLike.coe i
    exact Equiv.ext fun x => congrFun (points_unique
      (by rw [(reflects e).mpr e.injective]; exact wide_bot t) h) x
  intro u
  obtain ⟨f,⟨i,j⟩,_⟩ := onto_unique (iso u) (wide_bot t) u.surjective
  have s := (detects f).mp (by rw [← j]; exact u.injective)
  exact ⟨Equiv.ofBijective f ⟨i,s⟩,OrderIso.ext j.symm⟩

def symmetry [Nontrivial X] (t : Third X) (Y : Type*) :
    (X ≃ Y) ≃ (Setoid Y ≃o Setoid X) := Equiv.ofBijective _ (rigid t)

#print axioms onto_points
#print axioms reflects
#print axioms detects
#print axioms points_unique
#print axioms onto_unique
#print axioms reindex_trans
#print axioms rigid
#print axioms symmetry

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
