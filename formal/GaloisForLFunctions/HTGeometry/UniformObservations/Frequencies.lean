import GaloisForLFunctions.HTGeometry.UniformObservations.Flags
import GaloisForLFunctions.HTGeometry.UniformObservations.Clock
import GaloisForLFunctions.Core

/-!
# Frequencies from minimal losses of distinction

Each step of a maximal flag contributes the logarithm of one atomic width.
The atomic rates are independent over the rationals. Every point sees
every atomic rate, and its entire set of observed rates has the same span.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

/-- Minimal proper coarsenings of the fully distinguishing observation. -/
abbrev MinimalLoss (X : Type*) := {q : Shape X // q.Atom}

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

def atomicRate (p : MinimalLoss X) : ℝ := Real.log p.val.width

def rates (X : Type*) [Fintype X] [Nonempty X] : Submodule ℚ ℝ :=
  Submodule.span ℚ (Set.range (atomicRate (X := X)))

theorem atomic_independent (X : Type*) [Fintype X] [Nonempty X] :
    LinearIndependent ℚ (atomicRate (X := X)) := by
  let f : MinimalLoss X → Nat.Primes := fun p =>
    ⟨p.val.width, p.val.atom_iff.mp p.property⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Shape.width_injective (congrArg Subtype.val e))
  exact linearIndependent_log_primes.comp f inj

theorem atom_count (X : Type*) [Fintype X] [Nonempty X] :
    Fintype.card (MinimalLoss X) = (Fintype.card X).primeFactors.card := by
  let f : MinimalLoss X → (Fintype.card X).primeFactors := fun q =>
    ⟨q.val.width, Nat.mem_primeFactors.mpr
      ⟨q.val.atom_iff.mp q.property, q.val.uniform.dvd_card, Fintype.card_ne_zero⟩⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Shape.width_injective (congrArg Subtype.val e))
  have surj : Function.Surjective f := by
    intro p
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
    obtain ⟨q, hq⟩ := Shape.cut_exists hd
    exact ⟨⟨q, q.atom_iff.mpr (hq.symm ▸ hp)⟩, Subtype.ext hq⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)).trans (Fintype.card_coe _)

theorem rates_rank (X : Type*) [Fintype X] [Nonempty X] :
    Module.finrank ℚ (rates X) = Fintype.card (MinimalLoss X) :=
  finrank_span_eq_card (atomic_independent X)

/-- Follow a flag, adding one atomic rate at each step. -/
theorem rate_mem (r : Shape X) : Real.log r.width ∈ rates X := by
  obtain ⟨q, hq⟩ := Shape.cut_exists (one_dvd (Fintype.card X))
  obtain ⟨l, path⟩ := Shape.flag_exists (q := q) (r := r)
    ((q.le_iff r).mpr (by rw [hq]; exact one_dvd _))
  have base : Real.log q.width ∈ rates X := by
    rw [hq, Nat.cast_one, Real.log_one]
    exact (rates X).zero_mem
  clear hq
  induction l generalizing q with
  | nil =>
    have eq : q = r := path
    exact eq ▸ base
  | cons a l ih =>
    obtain ⟨s, edge, rest⟩ := path
    obtain ⟨p, ha⟩ := Shape.jump_iff.mp edge
    have d : a ∣ s.width := by rw [← ha]; exact Nat.dvd_mul_left _ _
    obtain ⟨u, hu⟩ := Shape.cut_exists (dvd_trans d s.uniform.dvd_card)
    have hu' : u.Atom := u.atom_iff.mpr (hu.symm ▸ p)
    have mem : Real.log (a : ℝ) ∈ rates X :=
      Submodule.subset_span ⟨⟨u, hu'⟩, by rw [atomicRate, hu]⟩
    apply ih s rest
    rw [← ha, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr q.uniform.pos.ne')
      (Nat.cast_ne_zero.mpr p.ne_zero)]
    exact (rates X).add_mem base mem

/-- Energy list indexed by points. Its diagonal phase average is the return amplitude. -/
def packet (T : Table X) (x y : X) : ℝ := Real.log (loss T x y)

theorem Optimal.packet_zero (h : Optimal T) (x : X) : packet T x x = 0 := by
  rw [packet, (h.loss_one_iff _ _).mpr rfl, Nat.cast_one, Real.log_one]

theorem Optimal.packet_range (h : Optimal T) (x : X) :
    Set.range (packet T x) = Set.range (fun q : Shape X => Real.log q.width) := by
  ext t
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨q, e⟩ := Shape.cut_exists (h.loss_dvd x y)
    exact ⟨q, congrArg (fun k : ℕ => Real.log k) e⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨y, hy⟩ := (h.support x q.width q.outcomes).mpr q.size
    exact ⟨y, by rw [packet, ((h.report_iff _ _ _ _).mp hy).1]⟩

theorem Optimal.packet_span (h : Optimal T) (x : X) :
    Submodule.span ℚ (Set.range (packet T x)) = rates X := by
  rw [h.packet_range]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    exact rate_mem q
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p.val, rfl⟩

theorem Optimal.packet_rank (h : Optimal T) (x : X) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (packet T x))) =
      Fintype.card (MinimalLoss X) := by rw [h.packet_span, rates_rank]

#print axioms atom_count
#print axioms atomic_independent
#print axioms rate_mem
#print axioms Optimal.packet_span
#print axioms Optimal.packet_rank

end GaloisForLFunctions.HTGeometry.UniformObservations
