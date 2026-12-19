import GaloisForLFunctions.HTGeometry.UniformObservations.BooleanIncidence
import GaloisForLFunctions.HTGeometry.UniformObservations.JordanReconstruction

/-!
# A purely combinatorial criterion for the Jordan triple law

The pair and triple conditions mention only incidences. Together they
force a unique symmetric extension, which automatically satisfies the
Jordan identity. In the converse direction, test an arbitrary extension
at the constant and punctured inputs. Its fundamental identity imposes
the same conditions, without assuming its values on complex inputs.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Activation Mixture

variable {E : Type*} [Fintype E] {N : Set (Set E)} {T : TripleOn E}

namespace FitsTable

theorem at_ones (f : FitsTable N T) (w : E → ℂ) : diagonalOf T 1 w = Q N 1 w := by
  have one : indicator (Set.univ : Set E) = 1 := by funext i; simp [indicator]
  simpa only [one] using f.on_mask Set.univ w

theorem at_constant (f : FitsTable N T) (a : ℂ) (o : E) :
    diagonalOf T (a • 1) (indicator {o}) o = a * a := by
  have u : diagonalOf T (a • 1) (indicator {o}) = a • a • diagonalOf T 1 (indicator {o}) := by
    rw [diagonalOf,f.scaleL,f.swap 1,f.scaleL,diagonalOf]
  rw [u,f.at_ones,one_column,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pi.one_apply,mul_one]

/-- Every nested expression in these tests reduces to the values supplied
by the record and scaling on the constant line. -/
theorem checks (f : FitsTable N T) (h : Fundamental (diagonalOf T)) (o : E) :
    Checks N o := by
  constructor
  · intro s _
    have e : Q N 1 (indicator (s : Set E)) = (s.card : ℂ) • (1 : E → ℂ) := by
      funext i
      rw [mask_sum,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    have v := congrFun (h 1 (indicator (s : Set E)) (indicator {o})) o
    simp only [f.at_ones,f.on_mask] at v
    rw [e,f.at_constant] at v
    rw [diagonal,mask_sum]
    exact v
  intro j
  have v := h (indicator {o}ᶜ) (indicator {o}) (indicator {j})
  simp only [f.on_mask] at v
  have off : Q N (indicator {o}ᶜ) (indicator {o}) = indicator {x | ¬ Touch N o x} := by
    funext x
    by_cases t : Touch N o x <;> simp [far,indicator,t]
  rw [off,f.on_mask,← off] at v
  exact v

theorem full (f : FitsTable N T) (h : Fundamental (diagonalOf T)) :
    Fundamental (Q N) := by
  by_cases e : Nonempty E
  · obtain ⟨o⟩ := e
    exact (check_iff N o).mp (f.checks h o)
  intro x y z
  funext i
  exact (e ⟨i⟩).elim

end FitsTable

theorem realizes (h : Fundamental (Q N)) : FitsTable N (polarize (Q N)) := by
  obtain ⟨j,d⟩ := system h
  refine ⟨j.swap,j.addL,j.addM,j.scaleL,j.scaleM,fun s i k => ?_⟩
  change diagonalOf (polarize (Q N)) (indicator s) (indicator {k}) i = _
  rw [d,column,signal_mask]
  rfl

/-- The identity for the diagonal already forces the full Jordan identity. -/
theorem FitsTable.jordan_iff (f : FitsTable N T) :
    Jordan T ↔ Fundamental (diagonalOf T) := by
  refine ⟨Jordan.fundamental,fun h => ?_⟩
  have u := f.full h
  rw [f.unique (realizes u)]
  exact (system u).1

theorem FitsTable.forced (f : FitsTable N T) (p : Pairs N) (t : Triples N) :
    T = polarize (Q N) :=
  f.unique (realizes ((fundamental_iff _).mpr (sufficient p t)))

theorem FitsTable.formula (f : FitsTable N T) (j : Jordan T) :
    diagonalOf T = Q N := by
  have d := f.full j.fundamental
  rw [f.unique (realizes d)]
  exact (system d).2

/-- The only extension in the superposition class is a Jordan triple system.
The left side quantifies only over sites and their exclusion relation. -/
theorem extension_iff (N : Set (Set E)) :
    Pairs N ∧ Triples N ↔ (∃! T, FitsTable N T) ∧ ∀ T, FitsTable N T → Jordan T := by
  rw [activation_iff,← fundamental_iff]
  constructor
  · intro h
    have r := realizes h
    exact ⟨⟨_,r,fun _ f => f.unique r⟩,fun _ f => by rw [f.unique r]; exact (system h).1⟩
  rintro ⟨⟨T,f,_⟩,j⟩
  exact f.full (j T f).fundamental

theorem realization_iff (N : Set (Set E)) :
    (∃! T, FitsTable N T ∧ Jordan T) ↔ Mixes (accepted (returned N)) := by
  rw [geometry_iff]
  refine ⟨?_,fun h => ⟨_,⟨realizes h,(system h).1⟩,fun _ p => p.1.unique (realizes h)⟩⟩
  rintro ⟨T,⟨f,j⟩,_⟩
  exact f.full j.fundamental

/-- Each compatible pair has precisely two common blockers which are
themselves compatible. Neither a direction nor a pairing is supplied. -/
def TwoBlockers (N : Set (Set E)) : Prop :=
  ∀ ⦃x y⦄, ¬ Touch N x y → ∃ a b, ¬ Touch N a b ∧ Opposite N x y a b

omit [Fintype E] in
theorem blockers_iff (N : Set (Set E)) : TwoBlockers N ↔ Pairs N := by
  constructor
  · intro h
    apply pairs_of_partners
    intro x y n
    obtain ⟨a,b,k,p⟩ := h n
    obtain ⟨c,d,_,q⟩ := h k
    have l := (q.2 x).mp ⟨p.left.1.flip,p.right.1⟩
    have r := (q.2 y).mp ⟨p.left.2,p.right.2.flip⟩
    refine ⟨a,b,k,fun z => ?_⟩
    rw [q.2]
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · exact (n (.inl rfl)).elim
    · exact Iff.rfl
    · exact or_comm
    exact (n (.inl rfl)).elim
  intro h x y n
  obtain ⟨a,b,p⟩ := h.partner n
  exact ⟨a,b,p.1,h.reciprocal n p⟩

/-- A criterion in the original language of pairwise coexistence. -/
theorem exclusion_iff (N : Set (Set E)) :
    TwoBlockers N ∧ NoClaw N ↔ (∃! T, FitsTable N T) ∧ ∀ T, FitsTable N T → Jordan T := by
  rw [← extension_iff,blockers_iff]
  refine ⟨fun ⟨p,c⟩ => ?_,fun ⟨p,t⟩ => ⟨p,p.noClaw t⟩⟩
  exact (activation_iff _).mpr ((Binary.exists_iff _).mpr
    ⟨p.connected,c,p.noDiamond,p.squares⟩)

#print axioms FitsTable.checks
#print axioms FitsTable.full
#print axioms realizes
#print axioms FitsTable.jordan_iff
#print axioms FitsTable.forced
#print axioms FitsTable.formula
#print axioms extension_iff
#print axioms realization_iff
#print axioms blockers_iff
#print axioms exclusion_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
