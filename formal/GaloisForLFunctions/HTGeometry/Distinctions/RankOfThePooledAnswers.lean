import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicParitySpectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The modes form a basis for the pooled answers

The matrix indexed by two samples returns one bit on their union. Its binary rank counts the nonzero modes. Their span is intrinsic to the matrix.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

/-- Rows of the matrix whose entries are the pooled answers. -/
def rows (M : Set (Set X)) :=
  Submodule.span (ZMod 2) (Set.range fun S => bit (profile M S))

/-- Used with finite row span, or with a spectrum certifying finiteness. -/
def cost (M : Set (Set X)) := Module.finrank (ZMod 2) (rows M)

theorem finite_span : Module.Finite (ZMod 2) (rows M) ↔ Few M := by
  constructor
  · intro k
    haveI : Finite (rows M) := Module.finite_of_finite (ZMod 2)
    let r : States M → rows M := fun s =>
      ⟨bit s.val,Submodule.subset_span ⟨representative s,congrArg bit (represents_state s)⟩⟩
    exact Finite.of_injective r fun _ _ e => Subtype.ext (bit_injective (congrArg Subtype.val e))
  intro k
  apply Module.Finite.span_of_finite
  exact (Set.Finite.image bit k).subset fun _ ⟨S,e⟩ => ⟨_,Set.mem_range_self S,e⟩

theorem independent (h : Proper P) :
    LinearIndependent (ZMod 2) (fun A : ↥P => bit A.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w b i
  apply coefficient_uniqueness (w := w) (v := fun _ => 0)
    (f := fun A : ↥P => A.val) (R := univ) (fun A _ => h _ A.property)
    (fun _ _ _ _ e => Subtype.ext e) _ i (mem_univ i)
  intro S
  have a := congrFun b S
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at a
  simpa only [combination,zero_mul,Finset.sum_const_zero] using a

theorem Spectrum.expand (h : Spectrum M P) (S : Set X) :
    bit (profile M S) = ∑ A ∈ P, bit A S • bit A := by
  funext T
  rw [Finset.sum_apply]
  change bit M (S ∪ T) = _
  simpa only [combination,Pi.smul_apply,smul_eq_mul,id_eq] using h.pool S T

/-- Isolate a mode by a test that retains only its supersets. The
strict supersets already belong to the span by descending induction. -/
theorem Spectrum.contains (h : Spectrum M P) (a : A ∈ P) : bit A ∈ rows M := by
  by_contra n
  let D := {B ∈ (P : Set (Set (Set X))) | bit B ∉ rows M}
  have d : D.Finite := P.finite_toSet.subset fun _ b => b.1
  obtain ⟨B,⟨b,q⟩,m⟩ := d.exists_maximal ⟨A,a,n⟩
  obtain ⟨S,s,t⟩ := (h.1 B b).witness P id h.1
  have u : (∑ C ∈ P.erase B, bit C S • bit C) ∈ rows M := by
    apply Submodule.sum_mem
    intro C p
    obtain ⟨r,l⟩ := mem_erase.mp p
    by_cases e : S ∈ C
    · apply Submodule.smul_mem
      by_contra f
      have y := (t C l).mp e
      exact r (Set.Subset.antisymm (m ⟨l,f⟩ y) y)
    rw [bit,if_neg e,zero_smul]
    exact Submodule.zero_mem _
  have v : bit (profile M S) ∈ rows M := Submodule.subset_span (Set.mem_range_self S)
  rw [h.expand,← Finset.sum_erase_add P (fun C => bit C S • bit C) b,
    show bit B S = 1 by rw [bit,if_pos s],one_smul] at v
  exact q (by simpa only [add_sub_cancel_left] using (rows M).sub_mem v u)

theorem Spectrum.rowSpace (h : Spectrum M P) :
    rows M = Submodule.span (ZMod 2) (Set.range fun A : ↥P => bit A.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,rfl⟩
    change bit (profile M S) ∈ Submodule.span (ZMod 2) (Set.range fun A : ↥P => bit A.val)
    rw [h.expand]
    apply Submodule.sum_mem
    exact fun A a => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨A,a⟩,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨A,rfl⟩
  exact h.contains A.property

theorem Spectrum.rank (h : Spectrum M P) : cost M = P.card := by
  rw [cost,h.rowSpace,finrank_span_eq_card (independent h.1),Fintype.card_coe]

theorem exact_rank {n : ℕ} :
    (∃ P, Spectrum M P ∧ P.card = n) ↔ Module.Finite (ZMod 2) (rows M) ∧ cost M = n := by
  refine ⟨fun ⟨_,h,e⟩ => ⟨finite_span.mpr h.few,h.rank.trans e⟩,fun ⟨k,e⟩ => ?_⟩
  obtain ⟨P,h,_⟩ := spectrum_iff.mpr (finite_span.mp k)
  exact ⟨P,h,h.rank.symm.trans e⟩

#print axioms finite_span
#print axioms independent
#print axioms Spectrum.expand
#print axioms Spectrum.contains
#print axioms Spectrum.rowSpace
#print axioms Spectrum.rank
#print axioms exact_rank

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
