import GaloisForLFunctions.HilbertMetric.Kernels.ThermalMetric

/-!
# Directed distance between families of readings

Write the target first. The distance is the least nonnegative power
by which every source signal may be multiplied to enter the target.
On objects of bounded depth it is finite, satisfies the directed
triangle inequality and vanishes exactly for inclusion. A finite list
therefore determines both a thermal multiplication law and spectra.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

variable {L H U : Family ι} {m n : ℕ}

def Absorbs (L H : Family ι) (m : ℕ) := ∀ x ∈ H, (X:ℝ[X])^m • x ∈ L

def lag (L H : Family ι) := sInf {m : ℕ | Absorbs L H m}

theorem absorbs_zero (L H : Family ι) : Absorbs L H 0 ↔ H ≤ L := by
  simp only [Absorbs,pow_zero,one_smul]
  exact ⟨fun h _ => h _,fun h _ => @h _⟩

theorem Absorbs.trans (a : Absorbs L H m) (b : Absorbs H U n) : Absorbs L U (m+n) := by
  intro x hx
  rw [pow_add,mul_smul]
  exact a _ (b _ hx)

theorem Absorbs.mono (a : Absorbs L H m) (h : Depth N L) (e : m ≤ n) : Absorbs L H n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le e
  intro x hx
  rw [add_comm,pow_add,mul_smul]
  exact h.1 _ _ (a _ hx)

theorem lag_le (a : Absorbs L H m) : lag L H ≤ m :=
  Nat.sInf_le (s := {n | Absorbs L H n}) a

theorem absorbs_lag (h : Depth N L) (H : Family ι) : Absorbs L H (lag L H) :=
  Nat.sInf_mem (s := {n | Absorbs L H n}) ⟨N,fun x _ => h.2 x⟩

theorem lag_le_iff (h : Depth N L) (H : Family ι) (m : ℕ) :
    lag L H ≤ m ↔ Absorbs L H m :=
  ⟨(absorbs_lag h H).mono h,lag_le⟩

theorem lag_bound (h : Depth N L) (H : Family ι) : lag L H ≤ N :=
  lag_le (fun x _ => h.2 x)

theorem lag_zero (h : Depth N L) (H : Family ι) : lag L H = 0 ↔ H ≤ L := by
  rw [← Nat.le_zero,lag_le_iff h,absorbs_zero]

theorem lag_triangle (h : Depth N L) (k : Depth n H) (U : Family ι) :
    lag L U ≤ lag L H + lag H U :=
  lag_le ((absorbs_lag h H).trans (absorbs_lag k U))

def lags (A : κ → Family ι) (i j : κ) := lag (A i) (A j)

theorem directed_lags {A : κ → Family ι} (h : ∀ i, Depth N (A i)) :
    Directed (lags A) :=
  ⟨fun i => (lag_zero (h i) _).mpr le_rfl,fun i j _ => lag_triangle (h i) (h j) _⟩

theorem lags_thermal [Fintype κ] [DecidableEq κ] {A : κ → Family ι}
    (h : ∀ i, Depth N (A i)) :
    Thermal.Compatible (Thermal.path (lags A)) ∧ ∃ r : κ → κ → ℕ, Presents r (lags A) := by
  have ht := (Thermal.directed _).mpr (directed_lags h)
  exact ⟨ht,(Thermal.spectra _).mp ht⟩

end
end HilbertMetric.PolynomialFrame
