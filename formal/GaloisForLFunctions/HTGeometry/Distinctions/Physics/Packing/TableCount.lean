import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.SmallRows

/-!
# A single table separating every nonzero multiple

For a prime modulus, scaling the table by any nonzero residue permutes
the possible tables. Counting the tables with too many small entries
therefore rules out their entire union of dilates.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset

variable {p N m d : ℕ} [NeZero p]

/-- Tables small at every specified position. -/
private def box (p : ℕ) [NeZero p] (S : Finset (Edge N)) :=
  Fintype.piFinset fun i : Edge N => if i ∈ S then small N p else univ

private theorem card_box (p : ℕ) [NeZero p] {S : Finset (Edge N)}
    (h : S.card = m) (l : N*N = 2*m) :
    (box p S).card = (small N p).card^m*p^m := by
  rw [box,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_univ,ZMod.card]
  rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,univ_inter,h,
    filter_notMem_eq_sdiff,card_sdiff,inter_univ,h,card_univ,Fintype.card_prod,
    Fintype.card_fin,l,show 2*m-m = m by omega]

private def crowded (N p m : ℕ) [NeZero p] :=
  (univ.powersetCard m).biUnion (box (N := N) p)

private theorem crowded_of_no_middle (l : N*N = 2*m) (v : Edge N → ZMod p)
    (h : ∀ i, ∀ S : Finset (Fin N), ¬Middle (∑ j ∈ S, v (i,j))) :
    v ∈ crowded N p m := by
  have u := many_small v h
  rw [l] at u
  obtain ⟨S,b,c⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left u (by decide))
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,c⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases a : i ∈ S
  · rw [if_pos a]
    exact (mem_filter.mp (b a)).2
  rw [if_neg a]
  exact mem_univ _

private theorem crowded_card (l : N*N = 2*m) :
    (crowded N p m).card ≤ 2^(2*m) * ((small N p).card^m*p^m) := by
  let P := (univ : Finset (Edge N)).powersetCard m
  have a : P ⊆ (univ : Finset (Edge N)).powerset :=
    fun S _ => mem_powerset.mpr (subset_univ S)
  have c := card_le_card a
  rw [card_powerset,card_univ,Fintype.card_prod,Fintype.card_fin,l] at c
  calc
    _ ≤ ∑ S ∈ P, (box p S).card := card_biUnion_le
    _ = ∑ _S ∈ P, (small N p).card^m*p^m :=
      sum_congr rfl fun _ g => card_box p (mem_powersetCard.mp g).2 l
    _ = P.card*((small N p).card^m*p^m) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ c

/-- Fewer than one table per d^(2m) can fail, up to rounding. -/
theorem table_count (h : 0 < N) (l : N*N = 2*m) (e : N = 16*d^2) (a : N ≤ p) :
    d^(2*m)*(crowded N p m).card ≤ p^(2*m) := by
  have r : d^2*4*(small N p).card ≤ p := by
    have u := small_card h a
    rw [e] at u ⊢
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    exact (by ring : 4*(d^2*4*(small (16*d^2) p).card) =
      (small (16*d^2) p).card*(16*d^2)).trans_le u
  calc
    _ ≤ d^(2*m)*(2^(2*m)*((small N p).card^m*p^m)) :=
      Nat.mul_le_mul_left _ (crowded_card l)
    _ = (d^2*4*(small N p).card*p)^m := by rw [pow_mul,pow_mul]; simp only [mul_pow]; ring
    _ ≤ (p*p)^m := Nat.pow_le_pow_left (Nat.mul_le_mul_right p r) m
    _ = _ := by rw [pow_mul,sq]

omit [NeZero p] in
/-- Each nonzero residue admits a star whose sum falls in the
middle half, with all stars read from one fixed table. -/
theorem exists_table [Fact p.Prime] (h : 0 < N) (l : N*N = 2*m)
    (e : N = 16*d^2) (a : N ≤ p) (b : p < d^(2*m)) :
    ∃ v : Edge N → ZMod p, ∀ k : ZMod p, k ≠ 0 →
      ∃ i, ∃ S : Finset (Fin N), Middle (∑ j ∈ S, k * v (i,j)) := by
  classical
  let B := crowded N p m
  let C (k : ZMod p) := B.image (fun v e => k⁻¹ * v e)
  have r : p*B.card < p^(2*m) := by
    by_cases c : B.card = 0
    · rw [c,mul_zero]
      exact pow_pos (NeZero.pos p) _
    exact (Nat.mul_lt_mul_of_pos_right b (Nat.pos_of_ne_zero c)).trans_le (table_count h l e a)
  have t : (univ.biUnion C).card < (univ : Finset (Edge N → ZMod p)).card := by
    calc
      _ ≤ ∑ k, (C k).card := card_biUnion_le
      _ ≤ ∑ _k : ZMod p, B.card := sum_le_sum fun _ _ => card_image_le
      _ = p*B.card := by rw [sum_const,smul_eq_mul,card_univ,ZMod.card]
      _ < p^(2*m) := r
      _ = _ := by rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_prod,Fintype.card_fin,l]
  obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card t
  refine ⟨v,fun k hk => ?_⟩
  by_contra! no
  apply out
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr
    ⟨fun i => k*v i,crowded_of_no_middle l _ no,funext fun i => inv_mul_cancel_left₀ hk _⟩⟩

#print axioms table_count
#print axioms exists_table

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
