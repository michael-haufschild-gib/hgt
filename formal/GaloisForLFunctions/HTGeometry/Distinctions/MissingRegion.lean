import GaloisForLFunctions.HTGeometry.Distinctions.SignedTests

/-!
# A first obstruction to joint realization

Give one unit to each singleton of a region and take one unit
away at the empty record. Every view missing even one place
has a positive explanation. If every two places are seen
together, no positive explanation works on all views.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def peaks (S : Set I) (r : R) (T : Set I) : R := if ∃ i ∈ S, T = {i} then r else 0

omit [IsOrderedAddMonoid R] in
theorem peaks_positive (S : Set I) (p : 0 ≤ r) : Positive (peaks S r) := by
  intro T
  unfold peaks
  split
  · exact p
  exact le_rfl

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem peaks_sparse (S : Set I) (r : R) :
    Supported (sparseOn S) (peaks S r - pointMass ∅ r) := by
  apply Supported.sub
  · intro T n
    apply if_neg
    rintro ⟨i,_,rfl⟩
    exact n (fun _ a _ b => (show _ = i from a.2).trans (show _ = i from b.2).symm)
  exact point_supported (show (∅ : Set I) ∈ sparseOn S from fun _ a => a.2.elim) _

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem peaks_moment (S : Set I) (r : R) : moment (peaks S r - pointMass ∅ r) S = -r := by
  have z : moment (peaks S r) S = 0 := by
    apply Finset.sum_eq_zero
    intro T _
    split
    · next k =>
        apply if_neg
        rintro ⟨i,a,e⟩
        exact (match_iff.mp k _ a).mp (show i ∈ T from by rw [e]; exact rfl)
    rfl
  rw [moment_sub,z,moment,point_total,
    if_pos (show (∅ : Set I) ∈ block entry S ∅ from fun _ _ => (entry _).refl _),zero_sub]

theorem peaks_local (n : S ∉ observed H) (p : 0 ≤ r) :
    LocallyPositive H (peaks S r - pointMass ∅ r) := by
  intro A a
  have t : ∃ i ∈ S, i ∉ A := by_contra fun l => n ⟨A,a,fun _ s => by_contra fun q => l ⟨_,s,q⟩⟩
  obtain ⟨i,s,q⟩ := t
  have e : r ≤ peaks S r {i} := by
    rw [peaks,if_pos (show ∃ j ∈ S, ({i} : Set I) = {j} from ⟨i,s,rfl⟩)]
  have b : (∅ : Set I) ∈ block entry A {i} := by
    refine match_iff.mpr fun j u => iff_of_false (fun h => h) ?_
    exact fun k => q ((show j = i from k) ▸ u)
  exact ⟨_,(peaks_positive S p).remove e,(Agree.refl _ _).sub (point_agree _ b)⟩

theorem PositiveGlue.conformal [Nontrivial R] (g : PositiveGlue Set.univ H R)
    (h : H.Nonempty) : Conformal H := by
  intro S k
  by_contra n
  obtain ⟨r,p⟩ := exists_gt (0 : R)
  obtain ⟨u,t,q⟩ := repair_iff.mp g _ (peaks_local n p.le)
  have e := (sparse_agreement t (peaks_sparse S r) h k q).sample Set.Subset.rfl
  rw [peaks_moment] at e
  exact (neg_lt_zero.mpr p).not_ge (e ▸ (t.interval S).1)

#print axioms peaks_sparse
#print axioms peaks_moment
#print axioms peaks_local
#print axioms PositiveGlue.conformal

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
