import GaloisForLFunctions.HTGeometry.Distinctions.Physics.LargeAliases
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.WeakChanges
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SinglePreparation

/-!
# One fixed completed response behind arbitrarily large, nearly invisible changes

Fix an independent Hamiltonian once. On every finite schedule, a single
missing term of arbitrarily large strength can escape detection at any
positive tolerance for every normalized population. Its completed moments
are nevertheless exactly those of one fixed enlarged model. There is no
genericity condition on the dates or any variable spectral input.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Sampling Real Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Finset (Finset V)}
  {s : Finset V} {c : Finset V → ℝ}

private theorem multiplier (T : Finset ℝ) (B : ℝ) (Q : ℕ) {a : ℝ} (p : 1 < a) :
    ∃ n : ℕ, 0 < n ∧ B < n*a ∧
      ∀ t ∈ T, |sin (t * (n*a) / 2)| ≤ π / (Q+1 : ℝ) := by
  obtain ⟨M,h⟩ := exists_nat_gt |B|
  have b : 0 < (M : ℝ) := (abs_nonneg _).trans_lt h
  obtain ⟨n,g,_,d⟩ := approximate_coupling T (M*a) Q
  refine ⟨n*M,mul_pos g (Nat.cast_pos.mp b),?_⟩
  rw [Nat.cast_mul,mul_assoc]
  refine ⟨?_,d⟩
  exact ((le_abs_self B).trans_lt h).trans_le
    ((le_mul_of_one_le_right b.le p.le).trans
      (le_mul_of_one_le_left (mul_nonneg b.le (zero_le_one.trans p.le)) (Nat.one_le_cast.mpr g)))

omit [Fintype V] in
private theorem independent_addition (hc : LinearIndependent ℚ c) (n : ℕ)
    (p : 0 < n) (q : s ∉ K) :
    ∃ d, LinearIndependent ℚ d ∧ addTerm (energy K c) s (n*c s) = energy (insert s K) d := by
  obtain ⟨d,h,old,new⟩ := scale_missing K hc (Nat.cast_pos.mpr p : (0 : ℚ) < n)
  have val : d s = (n : ℝ)*c s := by rw [new s q,Rat.cast_natCast]
  refine ⟨d,h,?_⟩
  funext x
  have e : energy K c x = energy K d x := by
    apply sum_congr rfl
    intro u m
    rw [old u m]
  rw [addTerm,perturb,e]
  unfold energy
  rw [sum_insert q,val,add_comm]

/-- All interaction families on the given sites share this one
independent coefficient table. The reference spectrum after addition
is fixed before the schedule and the requested accuracy are chosen. -/
theorem fixed_completion (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ c : Finset V → ℝ, LinearIndependent ℚ c ∧ (∀ s, 1 < c s) ∧
      ∀ K : Finset (Finset V), ∀ s ∉ K, ∀ (T : Finset ℝ) (B : ℝ) (Q : ℕ),
      ∃ r : ℝ, B < r ∧ 0 < r ∧
        (∀ t ∈ T, ∀ w, Probability w →
          |snapshot w (addTerm (energy K c) s r) t - snapshot w (energy K c) t| ≤
            π / (Q+1 : ℝ)) ∧
        (∀ m, ResolvedReplicaDetects (addTerm (energy K c) s r) m =
          ResolvedReplicaDetects (energy (insert s K) c) m) ∧
        ∀ w, Preparation w → ∀ m,
          SameLimit (addTerm (energy K c) s r) (energy (insert s K) c) w m ∧
          (fidelityReplicaCollisionMass w (addTerm (energy K c) s r) m <
            fidelityReplicaCollisionMass w (energy K c) m ↔ Exposes K m s) := by
  obtain ⟨c,hc,b⟩ := independent_near (fun _ : Finset V => 2) zero_lt_one
  have large (s) : 1 < c s := by
    have e := b s
    rw [Real.dist_eq] at e
    linarith only [(abs_lt.mp e).1]
  refine ⟨c,hc,large,fun K s q T B Q => ?_⟩
  obtain ⟨n,p,l,h⟩ := multiplier T B Q (large s)
  obtain ⟨d,hd,full⟩ := independent_addition hc n p q
  have record (m) : ResolvedReplicaDetects (addTerm (energy K c) s (n*c s)) m =
      ResolvedReplicaDetects (energy (insert s K) c) m := by
    rw [full]
    funext z
    exact propext ⟨detector_subset (Subset.refl _) hc hd m z,
      detector_subset (Subset.refl _) hd hc m z⟩
  refine ⟨n*c s,l,mul_pos (Nat.cast_pos.mpr p) (zero_lt_one.trans (large s)),
    ?_,record,fun w hw m => ?_⟩
  · intro t a w hw
    rw [snapshot_eq,snapshot_eq]
    exact (shift_bound hw _ (fun i => s ⊆ i) _ _).trans (h t a)
  have mass := (scalar_comparison hw.1 (E := energy (insert s K) c)
    (F := addTerm (energy K c) s (n*c s)) (m := m)
    (fun _ k => record m ▸ k)).2.mpr (record m)
  refine ⟨(same_limit_iff _).mpr mass,?_⟩
  rw [mass,moment_drop (subset_insert s K) hc hc hw.1]
  constructor
  · rintro ⟨u,a,b⟩
    rcases mem_insert.mp a with e|a
    · exact e ▸ b
    obtain ⟨_,_,f,nz⟩ := b
    exact (nz (f _ a)).elim
  exact fun e => ⟨s,mem_insert_self _ _,e⟩

/-- A fully specified number of sites, one fixed population with
positive integer ratios, and no spectral input. Every finite set of
dates can be made arbitrarily misleading even though the same fixed
old spectrum has excess moments starting at precisely order 2^k
and every new spectrum attains every permutation floor. -/
theorem completion_gap (k : ℕ) :
    ∃ (c : Finset (Fin (k+1)) → ℝ) (v : Finset (Fin (k+1)) → ℕ),
      LinearIndependent ℚ c ∧ (∀ i, 0 < v i) ∧
      let w := normalize (fun i => (v i : ℝ))
      let E := energy (through (Fin (k+1)) k) c
      Preparation w ∧
      (∀ m, Tendsto (finiteSpectralSurvivalFidelityMean w E m)
        atTop (𝓝 (fidelityReplicaPermutationFloor w m : ℂ)) ↔ m < 2^k) ∧
      ∀ (T : Finset ℝ) (B : ℝ) (Q : ℕ), ∃ r : ℝ, B < r ∧ 0 < r ∧
        (∀ t ∈ T, ∀ u, Probability u →
          |snapshot u (addTerm E univ r) t - snapshot u E t| ≤ π / (Q+1 : ℝ)) ∧
        ∀ m, Tendsto (finiteSpectralSurvivalFidelityMean w (addTerm E univ r) m)
          atTop (𝓝 (fidelityReplicaPermutationFloor w m : ℂ)) := by
  let V := Fin (k+1)
  let K := through V k
  have cardV : Fintype.card V = k + 1 := Fintype.card_fin _
  have less : k < Fintype.card V := by omega
  have n : (univ : Finset V) ∉ K := by simpa [K] using less
  have all : insert (univ : Finset V) K = univ := by
    ext u
    simp only [mem_insert,mem_through,mem_univ,iff_true,K]
    by_cases p : u.card ≤ k
    · exact .inr p
    exact .inl (eq_univ_of_card u (by have := card_le_univ u; omega))
  obtain ⟨c,hc,_,h⟩ := fixed_completion V
  obtain ⟨v,p,w,_⟩ := integer_ratios (Finset V) (2^k)
  refine ⟨c,v,hc,p,w,survival_floor_iff less hc w.1,fun T B Q => ?_⟩
  obtain ⟨r,b,a,e,_,d⟩ := h K _ n T B Q
  refine ⟨r,b,a,e,fun m => ?_⟩
  have mass := (same_limit_iff _).mp (d _ w m).1
  rw [all,(floor_iff (hereditary_full V) hc w.1 m).mpr (fun s _ => mem_univ s)] at mass
  rw [← mass]
  exact finiteSpectralSurvivalFidelityMean_tendsto_collisionMass _ _ _

#print axioms fixed_completion
#print axioms completion_gap

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
