import GaloisForLFunctions.HTGeometry.Distinctions.DisplacedRegions

/-!
# Least extensions for bounded families

A binary upper bound exists for every family below one
reversal. Its excess over all competing answers lies in a
displaced region. Subtracting the union of these excesses
produces the least answer, whenever that union exists.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

theorem gap_displaced (a : w.Binary) (x : B) : Displaced (w.may x ⊓ xᶜ) := by
  have h : Disjoint (w.may x ⊓ xᶜ) x := Disjoint.mono inf_le_right le_rfl disjoint_compl_left
  exact ⟨_,a,Disjoint.mono le_rfl (transferred a inf_le_left h) h⟩

def gaps (S : Set (Loss B)) (x y : B) :=
  (fun z => y ⊓ zᶜ) '' (upperBounds (reports S x))

theorem gaps_bound (S : Set (Loss B)) (x y : B) :
    y ⊓ xᶜ ∈ upperBounds (gaps S x y) := by
  rintro _ ⟨z,a,rfl⟩
  have h : x ≤ z := a (.inl rfl)
  exact inf_le_inf_left y (compl_le_compl h)

theorem upper_answer (b : w ∈ upperBounds S) (x : B) :
    w.may x ∈ upperBounds (reports S x) := by
  rintro _ (rfl|⟨u,t,rfl⟩)
  · exact w.above _
  exact order.mp (b t) _

theorem from_gaps (h : y ∈ upperBounds (reports S x)) (t : IsLUB (gaps S x y) z) :
    IsLUB (reports S x) (y ⊓ zᶜ) := by
  constructor
  · intro r a
    refine le_inf (h a) ?_
    rw [le_compl_iff_disjoint_right,← le_compl_iff_disjoint_left]
    apply t.2
    rintro _ ⟨p,m,rfl⟩
    exact inf_le_right.trans (compl_le_compl (m a))
  intro r a
  apply without.mpr
  rw [inf_right_comm]
  exact without.mp (t.1 ⟨r,a,rfl⟩)

theorem bounded_iff :
    BoundedJoins B ↔ ∀ r : B, Displaced r → CompleteInside r := by
  refine ⟨fun h _ => h.interior,fun a S w b l => exists_iff.mpr
    ⟨coherent_below b l,hull_iff.mpr ?_⟩⟩
  intro x
  obtain ⟨_,k⟩ := a _ (gap_displaced b x) _ (gaps_bound S x (w.may x))
  exact ⟨_,from_gaps (upper_answer l x) k⟩

theorem Joins.extension (k : Joins B) : Extendible B := by
  intro S a
  obtain ⟨_,p⟩ := k S a
  exact ⟨_,p.1,p.2.1⟩

theorem criterion : Joins B ↔ Extendible B ∧ ∀ r : B, Displaced r → CompleteInside r := by
  refine ⟨fun a => ⟨a.extension,fun _ => a.interior⟩,fun ⟨e,k⟩ S a => ?_⟩
  obtain ⟨w,b,l⟩ := e _ a
  exact bounded_iff.mpr k S w b l

#print axioms gap_displaced
#print axioms gaps_bound
#print axioms upper_answer
#print axioms from_gaps
#print axioms bounded_iff
#print axioms criterion

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
