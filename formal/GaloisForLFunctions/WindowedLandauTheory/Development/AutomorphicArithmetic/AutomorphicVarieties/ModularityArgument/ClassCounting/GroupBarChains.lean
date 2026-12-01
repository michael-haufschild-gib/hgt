import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The inhomogeneous bar chains, boundary, and conjugation prism used for the class-counting argument. -/

noncomputable section

namespace UpperTheory.V.ZK

section Chains

variable (A : Type) [CommRing A] {G H : Type} [Group G] [Group H]

abbrev Ch (A : Type) [CommRing A] (G : Type) (m : ℕ) : Type := (Fin m → G) →₀ A

def bd (G : Type) [Group G] (m : ℕ) : Ch A G (m + 1) →ₗ[A] Ch A G m :=
  Finsupp.linearCombination A fun g =>
    Finsupp.single (fun i => g i.succ) 1 +
      ∑ j : Fin (m + 1), ((-1 : A) ^ ((j : ℕ) + 1)) • Finsupp.single (Fin.contractNth j (· * ·) g) 1

def cm (f : G →* H) (m : ℕ) : Ch A G m →ₗ[A] Ch A H m := Finsupp.lmapDomain A A fun g i => f (g i)

def prism (k : G) (m : ℕ) : Ch A G m →ₗ[A] Ch A G (m + 1) :=
  Finsupp.linearCombination A fun g =>
    ∑ i : Fin (m + 1), ((-1 : A) ^ (i : ℕ)) •
      Finsupp.single (Fin.insertNth (α := fun _ => G) i k fun j => if (j : ℕ) < i then g j else k⁻¹ * g j * k) 1

variable {A}

def Cyc {m : ℕ} (z : Ch A G (m + 1)) : Prop := bd A G m z = 0

def Bd {m : ℕ} (z : Ch A G m) : Prop := z ∈ LinearMap.range (bd A G m)

end Chains

def SChain : Prop :=
  ∀ (A : Type) [CommRing A],
    (∀ (G : Type) [Group G] (m : ℕ) (z : Ch A G (m + 2)), bd A G m (bd A G (m + 1) z) = 0) ∧
    (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (m : ℕ) (z : Ch A G (m + 1)),
      bd A H m (cm A f (m + 1) z) = cm A f m (bd A G m z)) ∧
    (∀ (G H K : Type) [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (m : ℕ) (z : Ch A G m),
      cm A (g.comp f) m z = cm A g m (cm A f m z)) ∧
    (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (k : G) (m : ℕ) (z : Ch A G m),
      cm A f (m + 1) (prism A k m z) = prism A (f k) m (cm A f m z)) ∧
    ∀ (G : Type) [Group G] [Subsingleton G] (m : ℕ) (z : Ch A G (m + 1)), Cyc z → Bd z

def SPrism : Prop :=
  ∀ (A : Type) [CommRing A] (G : Type) [Group G] (k : G) (m : ℕ) (z : Ch A G (m + 1)),
    bd A G (m + 1) (prism A k (m + 1) z) + prism A k m (bd A G m z) =
      cm A (MulAut.conj k⁻¹).toMonoidHom (m + 1) z - z

def SPrismMul : Prop :=
  ∀ (A : Type) [CommRing A] (G : Type) [Group G] (k k' : G) (m : ℕ) (z : Ch A G (m + 1)), Cyc z →
    Bd (prism A (k * k') (m + 1) z - prism A k (m + 1) z -
      prism A k' (m + 1) (cm A (MulAut.conj k⁻¹).toMonoidHom (m + 1) z))

end UpperTheory.V.ZK
