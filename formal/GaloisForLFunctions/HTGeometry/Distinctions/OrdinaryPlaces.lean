import GaloisForLFunctions.HTGeometry.Distinctions.GeneralizedPlaces

/-!
# Ordinary places inside the space of generalized places

Every question has a canonical extension to ultrafilters. Finite unions
preserve every comparison between these places. Arbitrary unions
preserve a nonconstant comparison exactly when both places are ordinary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

namespace Boundary

open Maps
variable {Y : Type*} {p q : Ultrafilter Y}

def cl (S : Set Y) := {p : Ultrafilter Y | S ∈ p}

theorem mem_cl {S : Set Y} : p ∈ cl S ↔ S ∈ p := Iff.rfl

theorem cl_compl (S : Set Y) : cl Sᶜ = (cl S)ᶜ :=
  Set.ext fun _ => Ultrafilter.compl_mem_iff_notMem

theorem cl_toggle (S T : Set Y) : cl (toggle S T) = toggle (cl S) (cl T) := by
  have h : toggle S T = (S ∪ T) ∩ (S ∩ T)ᶜ := by
    ext a
    rw [mem_toggle,Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff,Set.mem_inter_iff]
    tauto
  ext u
  rw [h,mem_toggle,mem_cl,intersection_mem,Ultrafilter.union_mem_iff,
    Ultrafilter.compl_mem_iff_notMem,intersection_mem,mem_cl,mem_cl]
  tauto

def prolong (b : Bit Y) := cut (cl b.covers.choose)

theorem prolong_cut (S : Set Y) : prolong (cut S) = cut (cl S) := by
  unfold prolong
  rcases (cut_eq _ _).mp (cut S).covers.choose_spec with h|h
  · rw [h]
  rw [h,cl_compl]
  exact (cut_eq _ _).mpr (.inr rfl)

def lift : Bit Y →+ Bit (Ultrafilter Y) where
  toFun := prolong
  map_zero' := by
    rw [← zero_cut,prolong_cut,show cl (∅ : Set Y) = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ => Ultrafilter.empty_notMem,zero_cut]
  map_add' p q := by
    obtain ⟨S,rfl⟩ := p.covers
    obtain ⟨T,rfl⟩ := q.covers
    rw [add_cut,prolong_cut,prolong_cut,prolong_cut,cl_toggle,add_cut]

theorem lift_cut (S : Set Y) : lift (cut S) = cut (cl S) := prolong_cut _

theorem retract (b : Bit Y) : restrict (pure : Y → Ultrafilter Y) (lift b) = b := by
  obtain ⟨S,rfl⟩ := b.covers
  rw [lift_cut,restrict_cut]
  rfl

theorem injective : Function.Injective (lift : Bit Y →+ _) :=
  Function.LeftInverse.injective retract

theorem accepts_lift (p q : Ultrafilter Y) : accepts lift p q = agreement p q := by
  ext S
  change (lift (cut S)).obs p q ↔ _
  rw [lift_cut]
  exact asks _ _ _

theorem agreement_ordinary (a b : Y) (n : a ≠ b) :
    agreement (pure a) (pure b) = coarser (collapse (duo n)) := by
  ext S
  change (S ∈ (pure a : Ultrafilter Y) ↔ S ∈ (pure b : Ultrafilter Y)) ↔
    collapse (duo n) ≤ questionOf S
  rw [collapse_le,asks,Ultrafilter.mem_pure,Ultrafilter.mem_pure]

theorem principal_iff (n : p ≠ q) :
    Joins (agreement p q) ↔ ∃ a b : Y, p = pure a ∧ q = pure b := by
  let K := agreement p q
  have c : Character (agreement p q) := accepts_lift p q ▸ accepts_character lift p q
  have m : Set.univ ∈ agreement p q := accepts_lift p q ▸ accepts_all lift p q
  constructor
  · intro j
    have e : K = coarser (observed K) := (complete_iff c.linear m).mp j
    have h : Character (coarser (observed K)) := e ▸ c
    rcases coarser_character.mp h with r|r
    · have g (S : Set Y) : S ∈ K := by
        rw [e,r]
        exact (show (⊥ : Setoid Y) ≤ questionOf S from bot_le)
      exact (n (Ultrafilter.ext g)).elim
    obtain ⟨d,w⟩ := atom_iff.mp r
    obtain ⟨a,b,l,i⟩ := Set.ncard_eq_two.mp d.property
    rw [← w,show d = duo l from Subtype.ext i,← agreement_ordinary a b l] at e
    rcases uniqueness n e with h|h
    · exact ⟨_,_,h⟩
    exact ⟨_,_,h⟩
  rintro ⟨a,b,rfl,rfl⟩
  rw [agreement_ordinary a b (fun h => n (congrArg pure h))]
  exact join_coarser _

def FiniteTest {X : Type*} (T : Bit Y →+ Bit X) :=
  ∀ x y, FiniteJoins (accepts T x y)

theorem lift_finite : FiniteTest (lift : Bit Y →+ _) := by
  intro p q
  rw [accepts_lift]
  exact agreement_finite _ _

theorem lift_infinite [Infinite Y] : ¬Geometric (lift : Bit Y →+ _) := by
  intro g
  obtain ⟨a⟩ := (inferInstance : Nonempty Y)
  have k (b : Y) : Filter.hyperfilter Y ≠ pure b := fun e =>
    Filter.notMem_hyperfilter_of_finite (Set.finite_singleton b)
      (e.symm ▸ (Ultrafilter.mem_pure.mpr (Set.mem_singleton b)))
  have j := geometric_iff.mp g (Filter.hyperfilter Y) (pure a)
  rw [accepts_lift,principal_iff (k a)] at j
  obtain ⟨b,_,i,_⟩ := j
  exact k b i

#print axioms cl_toggle
#print axioms lift_cut
#print axioms injective
#print axioms principal_iff
#print axioms lift_finite
#print axioms lift_infinite

end Boundary

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
