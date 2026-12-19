import GaloisForLFunctions.HTGeometry.Distinctions.QuestionExtension

/-!
# Extending the algebra by a union test

For one output comparison take all subsets whose question hides
that comparison. Additivity makes this family the kernel of a
character. Closure under arbitrary unions forces it to be the
algebra of saturated sets of a partition. Only the trivial partition
test and an atomic loss can have such a kernel.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

open Maps
variable {X Y : Type*} {K : Set (Set Y)} {T : Bit Y →+ Bit X} {x y : X}

/-- Accept all experiments that do not distinguish the two output places. -/
def accepts (T : Bit Y →+ Bit X) (x y : X) := {S | (T (cut S)).obs x y}

def Joins (K : Set (Set Y)) := ∀ U ⊆ K, ⋃₀ U ∈ K

def Closed (T : Bit Y →+ Bit X) := ∀ x y, Joins (accepts T x y)

theorem accepts_character (T : Bit Y →+ Bit X) (x y : X) : Character (accepts T x y) := by
  intro S U
  change (T (cut (toggle S U))).obs x y ↔ _
  rw [← add_cut,map_add,add_at]; exact Iff.rfl

theorem accepts_all (T : Bit Y →+ Bit X) (x y : X) : Set.univ ∈ accepts T x y := by
  change (T (cut Set.univ)).obs x y
  rw [(cut_eq _ ∅).mpr (.inr (by rw [Set.compl_empty])),zero_cut,map_zero]
  exact zero_at _ _

theorem join_coarser (r : Setoid Y) : Joins (coarser r) := by
  intro U i
  apply Setoid.le_def.mpr
  intro a b k
  rw [asks,Set.mem_sUnion,Set.mem_sUnion]
  apply exists_congr
  intro S
  exact and_congr_right fun l => (asks S a b).mp ((show r ≤ questionOf S from i l) k)

abbrev observed (K : Set (Set Y)) := sInf (questionOf '' K)

theorem observed_iff {a b : Y} :
    observed K a b ↔ ∀ S ∈ K, a ∈ S ↔ b ∈ S := by
  rw [observed,Setoid.sInf_iff]
  exact ⟨fun t S i => (asks _ _ _).mp (t _ ⟨_,i,rfl⟩),
    by rintro w _ ⟨S,i,rfl⟩; exact (asks _ _ _).mpr (w _ i)⟩

theorem unmarked (l : Linear K) (m : Set.univ ∈ K) (S : Set Y) :
    Sᶜ ∈ K ↔ S ∈ K := by
  have w : toggle Set.univ S = Sᶜ := by ext; simp [mem_toggle]
  rw [← w,l.shift m]

theorem saturated (l : Linear K) (m : Set.univ ∈ K) (j : Joins K) (a : Y) :
    {b | observed K a b} ∈ K := by
  let U := {S ∈ K | a ∉ S}
  have e : {b | observed K a b} = (⋃₀ U)ᶜ := by
    ext b
    rw [Set.mem_setOf_eq,observed_iff,Set.mem_compl_iff,Set.mem_sUnion]
    refine ⟨fun i ⟨S,k,v⟩ => k.2 ((i S k.1).mpr v),?_⟩
    intro t S i
    exact ⟨fun u => by_contra fun v => t ⟨Sᶜ,⟨(unmarked l m S).mpr i,fun z => z u⟩,v⟩,
      fun u => by_contra fun v => t ⟨S,⟨i,v⟩,u⟩⟩
  rw [e,unmarked l m]
  exact j _ (fun _ i => i.1)

theorem complete_iff (l : Linear K) (m : Set.univ ∈ K) :
    Joins K ↔ K = coarser (observed K) := by
  refine ⟨fun j => Set.Subset.antisymm
    (fun S i => sInf_le (show questionOf S ∈ questionOf '' K from ⟨S,i,rfl⟩)) ?_,
    fun e => by rw [e]; exact join_coarser _⟩
  intro S i
  let U := (fun a => {b | observed K a b}) '' S
  have w : ⋃₀ U = S := by
    ext b
    rw [Set.mem_sUnion]
    refine ⟨?_,fun k => ⟨_,⟨b,k,rfl⟩,(observed K).refl _⟩⟩
    rintro ⟨_,⟨a,k,rfl⟩,g⟩
    exact ((asks S a b).mp ((show observed K ≤ questionOf S from i) g)).mp k
  exact w ▸ j U (by rintro _ ⟨a,_,rfl⟩; exact saturated l m j a)

theorem geometric_iff :
    Geometric T ↔ Closed T := by
  constructor
  · intro h a b
    rcases h a b with t|⟨u,v,w⟩
    · exact fun _ _ => t _
    intro U i
    change (T _).obs a b
    rw [w]
    change questionOf _ u v
    rw [asks,Set.mem_sUnion,Set.mem_sUnion]
    exact exists_congr fun S => and_congr_right fun k => (asks S _ _).mp ((w (cut S)).mp (i k))
  intro h a b
  let K := accepts T a b
  have c : Character K := accepts_character _ _ _
  have e : K = coarser (observed K) := (complete_iff c.linear (accepts_all _ _ _)).mp (h a b)
  have t (p : Bit Y) : (T p).obs a b ↔ observed K ≤ p.obs := by
    obtain ⟨S,rfl⟩ := p.covers
    exact Set.ext_iff.mp e S
  have g : Character (coarser (observed K)) := e ▸ c
  rcases coarser_character.mp g with z|z
  · exact .inl fun p => (t p).mpr (by rw [z]; exact bot_le)
  obtain ⟨d,i⟩ := atom_iff.mp z
  obtain ⟨u,v,n,k⟩ := Set.ncard_eq_two.mp d.property
  rw [show d = duo n from Subtype.ext k] at i
  exact .inr ⟨u,v,fun p => by rw [t,← i,collapse_le]⟩

theorem closed_iff : Closed T ↔ ∃! F, Extends T F :=
  geometric_iff.symm.trans extension_iff.symm

#print axioms accepts_character
#print axioms accepts_all
#print axioms saturated
#print axioms complete_iff
#print axioms geometric_iff
#print axioms closed_iff

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
