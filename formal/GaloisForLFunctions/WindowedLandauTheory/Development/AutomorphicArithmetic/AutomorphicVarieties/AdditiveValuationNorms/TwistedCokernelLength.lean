import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Length

/-! The length of a twisted cyclotomic cokernel is monotone in the
layer. Divisibility of the powers minus one gives the quotient map. -/

noncomputable section

namespace UpperTheory.V.PropA

abbrev jZero (l R : ℕ) : ℕ := Nat.log l R + 3

variable (l : ℕ) [Fact l.Prime]

abbrev vl (x : ℤ_[l]) : ℕ∞ := IsDiscreteValuationRing.addVal ℤ_[l] x

def IsLevel (u : ℤ_[l]) (c : ℕ) : Prop := vl l (u - 1) = c ∧ 1 ≤ c ∧ (l = 2 → 2 ≤ c)

variable {l} {X : Type} [AddCommGroup X] [Module ℤ_[l] X]

def cokLen (f : Module.End ℤ_[l] X) : ℕ∞ := Module.length ℤ_[l] (X ⧸ LinearMap.range f)

def InPow (k : ℕ) (f : Module.End ℤ_[l] X) : Prop :=
  ∀ x : X, ∃ y : X, f x = (l : ℤ_[l]) ^ k • y

def Unip (γ : Module.End ℤ_[l] X) : Prop := ∃ N : ℕ, InPow 1 ((γ - 1) ^ N)

def twLen (γ : Module.End ℤ_[l] X) (u : ℤ_[l]) (e m : ℕ) : ℕ∞ :=
  cokLen ((u ^ e • γ) ^ l ^ m - 1)

theorem cokLen_le_of_range_le {f g : Module.End ℤ_[l] X} (h : LinearMap.range g ≤ LinearMap.range f) :
    cokLen f ≤ cokLen g :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

theorem cokLen_pow_sub_one_le (f : Module.End ℤ_[l] X) {m n : ℕ} (h : m ∣ n) :
    cokLen (f ^ m - 1) ≤ cokLen (f ^ n - 1) := by
  obtain ⟨g, hg⟩ := dvd_pow_sub_one_of_dvd (r := f) h
  apply cokLen_le_of_range_le
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, by rw [hg, Module.End.mul_apply]⟩

theorem twLen_mono (γ : Module.End ℤ_[l] X) (u : ℤ_[l]) (e : ℕ) :
    Monotone (twLen γ u e) :=
  fun _ _ h => cokLen_pow_sub_one_le (u ^ e • γ) (pow_dvd_pow l h)

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.twLen_mono
