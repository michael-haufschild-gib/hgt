import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Ordered triples meeting every circle

Relabelling by conjugation puts each ordered triple of distinct positions
on equally many circles. An incidence count gives the sharp covering bound.
At the bound each circle meets the cover exactly once.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {K : Set I}

/-- Ordered triple of distinct members of K. -/
abbrev Triple (K : Set I) := Fin 3 ↪ K

/-- Triples inherited from three consecutive entries of a circle. -/
def around (t : Triple K) : Set (Equiv.Perm I) :=
  {σ | σ.IsCycleOn K ∧ σ (t 0) = (t 1).val ∧ σ (t 1) = (t 2).val}

def circles (K : Set I) := {σ : Equiv.Perm I | σ.IsCycleOn K}

def Covers (D : Set (Triple K)) :=
  ∀ σ ∈ circles K, ∃ t ∈ D, σ ∈ around t

def triple (x i y : K) (a : x ≠ i) (b : x ≠ y) (c : i ≠ y) : Triple K :=
  ⟨![x,i,y],by
    intro p q e
    fin_cases p <;> fin_cases q <;> first
      | rfl
      | exact (a e).elim
      | exact (b e).elim
      | exact (c e).elim
      | exact (a e.symm).elim
      | exact (b e.symm).elim
      | exact (c e.symm).elim⟩

variable [Finite I]

/-- Use a permutation of K, extended by the identity off K. -/
private theorem around_le (e f : Triple K) : (around e).ncard ≤ (around f).ncard := by
  obtain ⟨ρ,m⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  let g : Equiv.Perm I := Equiv.Perm.ofSubtype ρ
  have act (i : K) : g i = (ρ i).val := Equiv.Perm.ofSubtype_apply_coe _ _
  have im : g '' K = K := by
    refine Set.ext fun x => ⟨?_,fun p => ?_⟩
    · rintro ⟨y,q,rfl⟩
      exact (act ⟨y,q⟩).symm ▸ (ρ ⟨y,q⟩).property
    refine ⟨_,(ρ.symm ⟨x,p⟩).property,?_⟩
    rw [act,ρ.apply_symm_apply]
  have pos (i : Fin 3) : g (e i) = (f i).val := by rw [act,m]
  refine Set.ncard_le_ncard_of_injOn (fun σ => g * σ * g⁻¹) ?_ ?_
  · rintro σ ⟨h,a,b⟩
    have k := h.conj (g := g)
    rw [im] at k
    refine ⟨k,?_,?_⟩
    · rw [← pos,← pos,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,g.symm_apply_apply,
        Equiv.Perm.mul_apply,a]
    rw [← pos,← pos,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,g.symm_apply_apply,
      Equiv.Perm.mul_apply,b]
  exact fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)

theorem uniform_triples (e f : Triple K) : (around e).ncard = (around f).ncard :=
  Nat.le_antisymm (around_le e f) (around_le f e)

/-- Counting incidences over a chosen collection of triples. -/
private theorem incidences {J : Type*} [Finite J] (f : J → Triple K) (e : Triple K) :
    Nat.card ((j : J) × around (f j)) = Nat.card J * (around e).ncard := by
  letI := Fintype.ofFinite J
  rw [Nat.card_sigma]
  calc
    _ = ∑ _ : J, (around e).ncard := Finset.sum_congr rfl fun j _ =>
      (Nat.card_coe_set_eq _).trans (uniform_triples (f j) e)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem triples_count (K : Set I) :
    Nat.card (Triple K) = (K.ncard - 1) * (K.ncard - 2) * K.ncard := by
  letI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.sub_zero,mul_one,← Nat.mul_assoc,Nat.mul_comm (K.ncard - 2)]

/-- A circle and one marked position determine at most one triple. -/
private theorem capacity (e : Triple K) :
    (K.ncard - 1) * (K.ncard - 2) * (around e).ncard ≤ (circles K).ncard := by
  let mark : ((t : Triple K) × around t) → circles K × K :=
    fun a => (⟨a.2.val,a.2.property.1⟩,a.1 0)
  have inj : Function.Injective mark := by
    rintro ⟨f,⟨σ,h,a,b⟩⟩ ⟨g,⟨τ,k,c,d⟩⟩ q
    have r : σ = τ := congrArg (fun z => z.1.val) q
    subst τ
    have z : f 0 = g 0 := congrArg Prod.snd q
    have u : f 1 = g 1 := Subtype.ext (by rw [← a,← c,z])
    have v : f 2 = g 2 := Subtype.ext (by rw [← b,← d,u])
    have w : f = g := Function.Embedding.ext fun j => by
      fin_cases j
      · exact z
      · exact u
      exact v
    subst g
    rfl
  have a := Nat.card_le_card_of_injective mark inj
  have r := incidences (fun t : Triple K => t) e
  rw [r,triples_count,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    Nat.mul_assoc,Nat.mul_comm K.ncard,← Nat.mul_assoc] at a
  exact Nat.le_of_mul_le_mul_right a ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,(e 0).property⟩)

/-- Double counting a cover. At the lower bound any choice of one covering
triple per circle must exhaust all incidences. -/
theorem cover_bound {D : Set (Triple K)} (h : Covers D) :
    (K.ncard - 1) * (K.ncard - 2) ≤ D.ncard ∧
    (D.ncard = (K.ncard - 1) * (K.ncard - 2) →
      ∀ σ, ∀ s ∈ D, ∀ t ∈ D, σ ∈ around s → σ ∈ around t → s = t) := by
  obtain ⟨σ,u,_⟩ := (Set.toFinite K).countable.exists_cycleOn
  obtain ⟨e,_,v⟩ := h σ u
  have p : 0 < (around e).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ,v⟩
  choose f b c using h
  let selected : circles K → ((t : D) × around t.val) :=
    fun a => ⟨⟨_,b _ a.property⟩,⟨_,c _ a.property⟩⟩
  have inj : Function.Injective selected :=
    fun _ _ w => Subtype.ext (congrArg (fun a => a.2.val) w)
  have v₁ := Nat.card_le_card_of_injective selected inj
  have v₂ := incidences (fun t : D => t.val) e
  rw [Nat.card_coe_set_eq D] at v₂
  rw [Nat.card_coe_set_eq,v₂] at v₁
  have v₃ := capacity e
  refine ⟨Nat.le_of_mul_le_mul_right (v₃.trans v₁) p,?_⟩
  intro eq τ s a t d l m
  have card : Nat.card (circles K) = Nat.card ((j : D) × around j.val) := by
    rw [v₂,Nat.card_coe_set_eq]
    exact Nat.le_antisymm v₁ (by rw [eq]; exact v₃)
  have sur := ((Nat.bijective_iff_injective_and_card selected).mpr ⟨inj,card⟩).2
  obtain ⟨i,x⟩ := sur ⟨⟨s,a⟩,⟨τ,l⟩⟩
  obtain ⟨j,y⟩ := sur ⟨⟨t,d⟩,⟨τ,m⟩⟩
  have l₁ : i.val = τ := congrArg (fun z => z.2.val) x
  have l₂ : j.val = τ := congrArg (fun z => z.2.val) y
  have k : i = j := Subtype.ext (l₁.trans l₂.symm)
  subst j
  exact congrArg (fun z => z.1.val) (x.symm.trans y)

#print axioms uniform_triples
#print axioms triples_count
#print axioms cover_bound

end GaloisForLFunctions.HTGeometry.Distinctions.Families
