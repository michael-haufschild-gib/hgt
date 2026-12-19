import GaloisForLFunctions.HTGeometry.Distinctions.ConcurrentProducts
import GaloisForLFunctions.HTGeometry.Distinctions.ProductsOfFactors

/-!
# The simultaneous reversal of a family

An upper-answer product is precisely a loss whose reversal
changes the union of the regions changed by the individual
reversals. This equality characterizes the whole product.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

variable {S T : Set (Loss B)} {F : B → B}

open scoped symmDiff

theorem product_doubt :
    Hull S u.may ↔ ∀ x y, u.doubt x ≤ y ↔ ∀ v ∈ S, v.doubt x ≤ y := by
  constructor
  · intro h x y
    refine ⟨fun l _ m => (doubt_mono ((product_is_join h).1 m) _).trans l,fun k => ?_⟩
    have p : u.may x ≤ x ⊔ y :=
      (h _ _).mpr ⟨le_sup_left,fun v m => by rw [v.range]; exact sup_le_sup le_rfl (k v m)⟩
    have q : u.may xᶜ ≤ xᶜ ⊔ y := (h _ _).mpr
      ⟨le_sup_left,fun v m => by rw [v.range,v.doubt_neg]; exact sup_le_sup le_rfl (k v m)⟩
    exact (inf_le_inf p q).trans (by rw [← sup_inf_right,inf_compl_eq_bot,bot_sup_eq])
  intro k x y
  rw [u.range,sup_le_iff,k x y]
  refine ⟨fun l => ⟨l.1,fun v m => ?_⟩,fun l => ⟨l.1,fun v m => inf_le_left.trans (l.2 v m)⟩⟩
  rw [v.range]
  exact sup_le l.1 (l.2 v m)

theorem product_turn :
    Hull S u.may ↔ ∀ x, IsLUB ((fun v : Loss B => v.turn x ∆ x) '' S) (u.turn x ∆ x) := by
  simp only [product_doubt,turn_difference]
  constructor
  · intro h x
    refine ⟨?_,fun y l => (h x y).mpr fun v m => l (Set.mem_image_of_mem _ m)⟩
    rintro _ ⟨v,m,rfl⟩
    exact (h _ _).mp le_rfl v m
  intro l x y
  refine ⟨fun k v m => ((l x).1 (Set.mem_image_of_mem _ m)).trans k,
    fun m => (l x).2 ?_⟩
  rintro _ ⟨v,t,rfl⟩
  exact m v t

theorem product_apart (p : Hull S u.may) (q : Hull T v.may) :
    u.Apart v ↔ ∀ a ∈ S, ∀ b ∈ T, a.Apart b := by
  refine ⟨fun h _ m _ n => ((h.down ((product_is_join p).1 m)).symm.down
    ((product_is_join q).1 n)).symm,fun l x y => ?_⟩
  rw [← le_compl_iff_disjoint_right,product_doubt.mp p]
  intro a m
  rw [le_compl_iff_le_compl,product_doubt.mp q]
  exact fun b n => (l _ m _ n x y).le_compl_left

theorem product_below (h : Hull S u.may) (k : Hull T v.may) (l : S ⊆ T) : u ≤ v :=
  (product_is_join h).2 fun _ m => (product_is_join k).1 (l m)

#print axioms product_doubt
#print axioms product_turn
#print axioms product_apart
#print axioms product_below

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
