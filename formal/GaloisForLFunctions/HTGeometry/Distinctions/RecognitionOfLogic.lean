import GaloisForLFunctions.HTGeometry.Distinctions.LogicFromSeparation

/-!
# The test is exact

The absence of common nonnull parts recovers classical
negation whenever it exists. Conversely every comparison
relation passing the test carries the constructed logic.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

def comparison (a : BooleanAlgebra X) : X → X → Prop :=
  letI := a
  (· ≤ ·)

theorem separate_iff [BooleanAlgebra X] :
    Separate (· ≤ ·) x y ↔ Disjoint x y := by
  constructor
  · intro t
    exact disjoint_iff_inf_le.mpr (t _ inf_le_left inf_le_right _)
  intro d z k l w
  exact ((le_inf k l).trans d.le_bot).trans bot_le

theorem classical_test (X : Type*) [BooleanAlgebra X] : Test (fun x y : X => x ≤ y) where
  inhabited := ⟨⊤⟩
  refl _ := le_rfl
  trans := fun a b => a.trans b
  common x y := ⟨x ⊓ y,fun _ => le_inf_iff⟩
  principal x := ⟨xᶜ,fun _ => le_compl_iff_disjoint_right.trans separate_iff.symm⟩
  separates x y k := by
    have t (z : X) : z ≤ xᶜ ↔ z ≤ yᶜ := by
      rw [le_compl_iff_disjoint_right,le_compl_iff_disjoint_right,← separate_iff,← separate_iff,k]
    exact compl_inj_iff.mp (le_antisymm ((t _).mp le_rfl) ((t _).mpr le_rfl))

theorem recognition : Test R ↔ ∃ a : BooleanAlgebra X, comparison a = R := by
  refine ⟨fun h => ⟨h.logic,rfl⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact @classical_test X a

theorem operations [BooleanAlgebra X] [BooleanAlgebra Y]
    (e : X ≃ Y) (p : ∀ x y, x ≤ y ↔ e x ≤ e y) :
    e ⊤ = ⊤ ∧ e ⊥ = ⊥ ∧ (∀ x, e xᶜ = (e x)ᶜ) ∧
    (∀ x y, e (x \ y) = e x \ e y) ∧ (∀ x y, e (x ⇨ y) = e x ⇨ e y) := by
  let f : X ≃o Y := ⟨e,fun {x y} => (p x y).symm⟩
  have m (x : X) : f xᶜ = (f x)ᶜ := by
    symm
    exact compl_unique (by rw [← f.map_inf,inf_compl_eq_bot,f.map_bot])
      (by rw [← f.map_sup,sup_compl_eq_top,f.map_top])
  refine ⟨f.map_top,f.map_bot,m,?_,?_⟩
  · intro x y
    change f (x \ y) = f x \ f y
    rw [sdiff_eq,sdiff_eq,f.map_inf,m]
  intro x y
  change f (x ⇨ y) = f x ⇨ f y
  rw [himp_eq,himp_eq,f.map_sup,m]

theorem unique_logic {a b : BooleanAlgebra X} (e : comparison a = comparison b) : a = b := by
  have p := @operations X X a b (Equiv.refl X) (fun x y =>
    eq_iff_iff.mp (congrFun (congrFun e x) y))
  have t : a.toTop = b.toTop := Top.ext p.1
  have u : a.toBot = b.toBot := Bot.ext p.2.1
  have c : a.toCompl = b.toCompl := congrArg Compl.mk (funext p.2.2.1)
  have d : a.toSDiff = b.toSDiff := congrArg SDiff.mk (funext fun x => funext (p.2.2.2.1 x))
  have i : a.toHImp = b.toHImp := congrArg HImp.mk (funext fun x => funext (p.2.2.2.2 x))
  have l : a.toDistribLattice.toLattice = b.toDistribLattice.toLattice :=
    Lattice.ext fun x y => eq_iff_iff.mp (congrFun (congrFun e x) y)
  have g : a.toDistribLattice = b.toDistribLattice := by
    generalize a.toDistribLattice = r at l ⊢
    generalize b.toDistribLattice = s at l ⊢
    cases r; cases s; cases l; rfl
  cases a; cases b
  cases t; cases u; cases c; cases d; cases i; cases g
  rfl

theorem unique : Test R ↔ ∃! a : BooleanAlgebra X, comparison a = R := by
  rw [recognition]
  exact ⟨fun ⟨a,p⟩ => ⟨a,p,fun _ k => unique_logic (k.trans p.symm)⟩,fun k => k.exists⟩

#print axioms classical_test
#print axioms recognition
#print axioms operations
#print axioms unique_logic
#print axioms unique

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
