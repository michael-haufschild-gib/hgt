import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SubcubeStates
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SinglePreparation
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarResponse

/-!
# Scalar resolution at a single order without hereditary closure

A smallest differing face supplies a strict one-sided comparison on its
subcube, even if neither model contains the other on the whole system.
Thus the scalar moments on uniform subcubes, or one universal positive
preparation, recover exactly the resolved order-m record.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
  {K L : Finset (Finset V)} {c d : Finset V → ℝ} {s : Finset V} {m : ℕ}

/-- Either family can expose a term of the other. -/
def Discrepancy (K L : Finset (Finset V)) (m : ℕ) (s : Finset V) :=
  (s ∈ L ∧ Exposes K m s) ∨ (s ∈ K ∧ Exposes L m s)

private theorem one_direction (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d) :
    (∀ z, ResolvedReplicaDetects (energy K c) m z → ResolvedReplicaDetects (energy L d) m z) ↔
      ∀ t ∈ L, ¬Exposes K m t := by
  constructor
  · rintro sub t a ⟨z,r,b,n⟩
    have e := sub z ⟨r,(resonance_iff id z K hc).mpr b⟩
    exact n ((resonance_iff id z L hd).mp e.2 t a)
  intro h z a
  refine ⟨a.1,(resonance_iff id z L hd).mpr ?_⟩
  intro t b
  exact by_contra fun n => h t b ⟨z,a.1,(resonance_iff id z K hc).mp a.2,n⟩

theorem records_iff (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d) :
    ResolvedReplicaDetects (energy K c) m = ResolvedReplicaDetects (energy L d) m ↔
      ∀ s, ¬Discrepancy K L m s := by
  constructor
  · intro eq s a
    rcases a with ⟨b,e⟩ | ⟨b,e⟩
    · exact (one_direction (K := K) (L := L) (m := m) hc hd).mp (fun _ h => eq ▸ h) s b e
    exact (one_direction (K := L) (L := K) (m := m) hd hc).mp (fun _ h => eq.symm ▸ h) s b e
  intro n
  funext z
  apply propext
  exact ⟨(one_direction hc hd).mpr (fun t a b => n t (.inl ⟨a,b⟩)) z,
    (one_direction hd hc).mpr (fun t a b => n t (.inr ⟨a,b⟩)) z⟩

private theorem restricted_inclusion (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (small : ∀ t ∈ K, t ⊆ s → ¬Exposes L m t) (z : Rows s → ℤ)
    (hit : ResolvedReplicaDetects (energy L d ∘ row s) m z) :
    ResolvedReplicaDetects (energy K c ∘ row s) m z := by
  have silent : Silent L (send (row s) z) := by
    intro t a
    rw [send_tally]
    exact (resonance_iff _ _ _ hd).mp hit.2 t a
  refine ⟨hit.1,(resonance_iff _ _ _ hc).mpr ?_⟩
  intro t a
  by_cases sub : t ⊆ s
  · by_contra n
    refine small t a sub ⟨_,send_realizes _ hit.1,silent,?_⟩
    rw [send_tally]
    exact n
  apply sum_eq_zero
  intro x _
  exact if_neg (fun q => sub (q.trans (row_subset s x)))

private theorem restricted_difference (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (a : s ∈ L) (b : Exposes K m s) :
    ResolvedReplicaDetects (energy L d ∘ row s) m ≠
      ResolvedReplicaDetects (energy K c ∘ row s) m := by
  obtain ⟨z,r,h,n⟩ := b
  let y := send (project s) z
  have e (t : Finset V) : tally (row s) y t = if t ⊆ s then tally id z t else 0 := by
    have p := projected_tally s t z
    rw [send_tally] at p
    rw [show y = send (project s) z from rfl,send_tally]
    exact p
  have q : ResolvedReplicaDetects (energy K c ∘ row s) m y := by
    refine ⟨send_realizes _ r,(resonance_iff _ _ _ hc).mpr ?_⟩
    intro t d
    rw [e,h t d,ite_self]
  intro eq
  rw [← eq] at q
  have p := (resonance_iff _ _ _ hd).mp q.2 s a
  rw [e,if_pos (Subset.refl _)] at p
  exact n p

/-- On the first distinguishing subcube there can be losses but no gains. -/
theorem smallest_drop (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d)
    (a : s ∈ L) (b : Exposes K m s)
    (small : ∀ t ∈ K, t ⊂ s → ¬Exposes L m t) :
    fidelityReplicaCollisionMass (population s) (energy L d) m <
      fidelityReplicaCollisionMass (population s) (energy K c) m := by
  have n : s ∉ K := by
    obtain ⟨z,_,h,e⟩ := b
    exact fun k => e (h s k)
  have r := restricted_inclusion (K := K) (L := L) (m := m) (s := s) hc hd
    (fun t e p => small t e ⟨p,fun q => n ((Subset.antisymm p q) ▸ e)⟩)
  have w : ∀ _ : Rows s, 0 < share s := fun _ => inv_pos.mpr (pow_pos (by norm_num) _)
  have t := scalar_comparison (w := fun _ : Rows s => share s) w r
  rw [subcube_collision,subcube_collision]
  exact lt_of_le_of_ne t.1 fun e => restricted_difference hc hd a b (t.2.mp e)

/-- A differing resolved record always yields some distinguishing
uniform subcube at the same order, even for sparse interactions. -/
theorem subcube_records (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d) :
    (∀ s, SameLimit (energy K c) (energy L d) (population s) m) ↔
      ResolvedReplicaDetects (energy K c) m = ResolvedReplicaDetects (energy L d) m := by
  constructor
  · intro eq
    rw [records_iff hc hd]
    intro s p
    classical
    let D := univ.filter (Discrepancy K L m)
    obtain ⟨u,h,least⟩ := exists_min_image D card ⟨s,mem_filter.mpr ⟨mem_univ _,p⟩⟩
    have small (t : Finset V) (l : t ⊂ u) : ¬Discrepancy K L m t := fun a =>
      (card_lt_card l).not_ge (least t (mem_filter.mpr ⟨mem_univ _,a⟩))
    have e := (same_limit_iff _).mp (eq u)
    rcases (mem_filter.mp h).2 with ⟨a,b⟩|⟨a,b⟩
    · exact (smallest_drop hc hd a b (fun t k l q => small t l (.inr ⟨k,q⟩))).ne e.symm
    exact (smallest_drop hd hc a b (fun t k l q => small t l (.inl ⟨k,q⟩))).ne e
  intro eq s
  have p : ∀ w, Preparation w → SameLimit (energy K c) (energy L d) w m := by
    intro w hw
    apply (same_limit_iff _).mpr
    have sub : ∀ z, ResolvedReplicaDetects (energy K c) m z →
        ResolvedReplicaDetects (energy L d) m z := fun _ b => eq ▸ b
    exact (scalar_comparison hw.1 sub).2.mpr eq
  exact (same_limit_eval _).mpr (congrArg (MvPolynomial.eval _) (populations_iff.mp p))

/-- The spectrum is unknown, as are the independent coefficients
and both interaction families. -/
def ReadsFamilies (w : Finset V → ℝ) (m : ℕ) :=
  ∀ (K L : Finset (Finset V)) (c d : Finset V → ℝ),
    LinearIndependent ℚ c → LinearIndependent ℚ d →
      (SameLimit (energy K c) (energy L d) w m ↔
        ResolvedReplicaDetects (energy K c) m = ResolvedReplicaDetects (energy L d) m)

theorem reads_families {w : Finset V → ℝ} (p : Preparation w) (a : UniversalAt w m) :
    ReadsFamilies w m := by
  intro K L c d hc hd
  constructor
  · intro eq
    have e := populations_iff.mp ((a _ _).mp eq)
    apply (subcube_records hc hd).mp
    intro s
    exact (same_limit_eval _).mpr (congrArg (MvPolynomial.eval _) e)
  intro eq
  apply (same_limit_iff _).mpr
  have sub : ∀ z, ResolvedReplicaDetects (energy K c) m z →
      ResolvedReplicaDetects (energy L d) m z := fun _ b => eq ▸ b
  exact (scalar_comparison p.1 sub).2.mpr eq

/-- At every fixed finite order bound, one population with integer
ratios is equivalent to the resolved detector at each order. -/
theorem one_scalar (V : Type*) [Fintype V] [DecidableEq V] (N : ℕ) :
    ∃ w : Finset V → ℕ, (∀ x, 0 < w x) ∧ Preparation (normalize (fun i => (w i : ℝ))) ∧
      ∀ m ≤ N, ReadsFamilies (normalize (fun i => (w i : ℝ))) m := by
  obtain ⟨w,a,p,s⟩ := integer_ratios (Finset V) N
  exact ⟨w,a,p,fun m b => reads_families p (s m b)⟩

theorem one_scalar_each_order (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ w : Finset V → ℝ, Preparation w ∧ ∀ m, ReadsFamilies w m := by
  obtain ⟨w,_,p,s⟩ := universal_box (fun _ : Finset V => 0) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => zero_lt_one)
  exact ⟨normalize w,p,fun m => reads_families p (s m)⟩

#print axioms records_iff
#print axioms smallest_drop
#print axioms subcube_records
#print axioms reads_families
#print axioms one_scalar
#print axioms one_scalar_each_order

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
