import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ScaleMixer

/-!
# One bounded adjustment selects an entire tower of joint laws

At each resolution, prescribe just the pair images and the height.
Exactly one algebra there realizes the scale experiment with bounded
inputs. Read its normalized successive increments independently at
each resolution. All such readings agree on their common coefficients
and determine one sequence, with no consistency assumption.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

open HilbertMetric.PolynomialFrame Contacts

open HilbertMetric.PolynomialFrame.Deletion

abbrev System := Subalgebra ℝ[X] (Fin 3 → ℝ[X])

abbrev underlying (A : System) : Family (Fin 3) := A.toSubmodule.restrictScalars ℝ

/-- All the proper observations and the number of remaining joint constraints. -/
def Stratum (N h : ℕ) (A : System) :=
  Pairs (X^N) (X^0) A ∧ height (underlying A) = h

def Selected (a b : ℝ) (N h : ℕ) (A : System) :=
  Stratum N h A ∧ FitsControl a b 0 (N+0+N) (underlying A)

theorem stratum (A : System) :
    Stratum N h A ↔ h ≤ N ∧ ∃ s, ∃ g : good N 0 (power h) s, A = law g := by
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨k,hk,s,g,rfl⟩ := forms.mp p
    change height (family g) = h at e
    rw [tree_height] at e
    subst k
    exact ⟨hk,s,g,rfl⟩
  rintro ⟨_,s,g,rfl⟩
  exact ⟨law_pairs g,tree_height g⟩

/-- Send 0 and X^N to the first two sites and query the third. -/
def Reads (N : ℕ) (A : System) (p : ℝ[X]) :=
  triple (X^N) (X^0) 0 1 p ∈ A

def Reports (A : ℕ → System) (f : ℕ → ℝ) :=
  ∀ N, 0 < N → Reads N (A N) (jet N f)

def Passes (a b : ℝ) (A : ℕ → System) :=
  ∀ N, 0 < N → Selected a b N N (A N)

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem identifies (hn : 0 < N) (hh : h ≤ N) (A : System) :
    Selected a b N h A ↔ A = law (chosen ha hu hb hv hn hh) := by
  have f (s : ℝ[X]) (g : good N 0 (power h) s) :
      FitsControl a b 0 (N+0+N) (family g) ↔
        law g = law (chosen ha hu hb hv hn hh) := by
    rw [calibration ha hu hb hv g (depth g),Nat.sub_zero,law_eq,
      and_iff_right rfl,power,Ideal.mem_span_singleton,agrees_iff _ _ hh]
  constructor
  · rintro ⟨e,hf⟩
    obtain ⟨_,s,g,rfl⟩ := (stratum A).mp e
    exact (f s g).mp hf
  rintro rfl
  exact ⟨⟨law_pairs _,tree_height _⟩,(f _ _).mpr rfl⟩

theorem unique (hn : 0 < N) (hh : h ≤ N) :
    ∃! A, Selected a b N h A :=
  ⟨_,(identifies ha hu hb hv hn hh _).mpr rfl,fun A => (identifies ha hu hb hv hn hh A).mp⟩

theorem test {A : System} (hn : 0 < N) (hh : h ≤ N)
    (e : Selected a b N h A) (p : ℝ[X]) :
    Reads N A p ↔ ∀ j < h, p.coeff j = geometricKallenLehmannMoment a b j := by
  rw [Reads,(identifies ha hu hb hv hn hh _).mp e,law_triple,mul_one,
    power,Ideal.mem_span_singleton,agrees_iff _ _ hh]

theorem simultaneous : ∃ A, Passes a b A := by
  classical
  refine ⟨fun n => if h : 0 < n then law (chosen ha hu hb hv h le_rfl) else ⊤,?_⟩
  intro n hn
  exact (identifies ha hu hb hv hn le_rfl _).mpr (dif_pos hn)

theorem coherent {A : ℕ → System} (e : Passes a b A)
    {p q : ℝ[X]} (hn : 0 < N) (hm : 0 < m)
    (hp : Reads N (A N) p) (hq : Reads m (A m) q) : X^(min N m) ∣ p-q := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub,(test ha hu hb hv hn le_rfl (e N hn) p).mp hp j (lt_of_lt_of_le hj (min_le_left _ _)),
    (test ha hu hb hv hm le_rfl (e m hm) q).mp hq j (lt_of_lt_of_le hj (min_le_right _ _)),sub_self]

theorem all_readings {A : ℕ → System} (e : Passes a b A) (f : ℕ → ℝ) :
    Reports A f ↔ f = geometricKallenLehmannMoment a b := by
  constructor
  · intro g
    funext j
    have hj : j < j+1 := Nat.lt_succ_self _
    exact (jet_coeff f hj).symm.trans
      ((test ha hu hb hv (Nat.succ_pos j) le_rfl (e _ (Nat.succ_pos j)) _).mp
        (g _ (Nat.succ_pos j)) j hj)
  rintro rfl N hn
  exact (test ha hu hb hv hn le_rfl (e _ hn) _).mpr (fun _ hj => jet_coeff _ hj)

theorem measured {A B : System} (hn : 0 < N) (hx : Stratum N h A)
    (hy : Selected a b N h B) (m : ℕ) :
    FitsControl a b m (N+0+N) (underlying A) ↔
      loss (underlying A) ≤ loss (underlying A ⊔ underlying B) + m := by
  obtain ⟨hh,s,g,rfl⟩ := (stratum A).mp hx
  rw [(identifies ha hu hb hv hn hh B).mp hy]
  let k := chosen ha hu hb hv hn hh
  change FitsControl a b m _ (family g) ↔ loss (family g) ≤ loss (family g ⊔ family k) + m
  rw [Spectral.distance ha hu hb hv hn hh g (depth g)]
  have he := Deletion.distance (depth g) (depth k) (fixed g k 0)
  change lag (family g) (family k) ≤ m ↔ _
  omega

theorem support {A : ℕ → System} {f : ℕ → ℝ} (e : Passes a b A) (v : Reports A f) :
    (∀ j, f j = ∑' i : ℕ, geometricKallenLehmannWeight a i * geometricKallenLehmannNode b i ^ j) ∧
    (∀ n, 0 < (momentHankelMatrix f n).det) ∧
    (∀ d, ¬ FixedSpectralWidthLocalClosure d f) := by
  rw [(all_readings ha hu hb hv e f).mp v]
  exact ⟨geometricKallenLehmannMoment_eq_tsum ha.le hu hb.le hv.le,
    det_momentHankelMatrix_geometricKallenLehmannMoment_pos ha hu hb hv,
    geometricKallenLehmannMoment_not_fixedSpectralWidthLocalClosure ha hu hb hv⟩

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
