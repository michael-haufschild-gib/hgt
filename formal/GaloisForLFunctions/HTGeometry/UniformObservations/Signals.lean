import GaloisForLFunctions.HTGeometry.UniformObservations.ReversiblePairs
import GaloisForLFunctions.HTGeometry.UniformObservations.ExclusionResponse

/-!
# A lossless amplitude kernel

For a touching pair read the product of the two input amplitudes.
For a compatible pair read the product of all common blocker amplitudes.
No bound on the degree is imposed. The two-input activation test alone
makes this a reindexing of the products of two amplitudes. Conversely,
conservation of the squared length on one- and two-point masks already
forces that activation test and hence conservation on every complex input.
-/

open Finset Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {a b x y : E}

/-- The coefficient of the conjugate amplitude in the unordered return. -/
def signal (N : Set (Set E)) (z : E → ℂ) : Matrix E E ℂ := Matrix.of fun a b =>
  if Touch N a b then z a * z b else ∏ p ∈ neighbours N a b, z p

theorem signal_echo (N : Set (Set E)) (z : E → ℂ) (a : E) :
    echo N z a = ∑ b, signal N z a b * conj (z b) := rfl

theorem Activation.Opposite.neighbours_eq (p : Opposite N a b x y) :
    neighbours N a b = {x,y} := by
  ext w
  simp only [neighbours,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,p.2 w]

theorem Activation.Opposite.signal_eq (p : Opposite N a b x y) (n : ¬ Touch N x y)
    (z : E → ℂ) : signal N z a b = z x * z y := by
  have ne : x ≠ y := fun e => n (.inl e)
  rw [signal,of_apply,if_neg p.1,p.neighbours_eq,prod_insert (notMem_singleton.mpr ne),
    prod_singleton]

theorem Activation.Pairs.signal_perm (h : Pairs N) (z : E → ℂ) (p : E × E) :
    signal N z p.1 p.2 = z (h.perm p).1 * z (h.perm p).2 := by
  have t : Related N (h.perm p) p := h.reverse (h.turns p)
  rcases t with ⟨u,e⟩|⟨u,g,_⟩
  · rw [e] at u
    rw [signal,of_apply,if_pos u,e]
  exact g.signal_eq u z

/-- A response gives a coherent choice of ordering for those two factors. -/
theorem Binary.Responds.signal_eq {m : E → E → E} (h : Binary.Responds N m)
    (z : E → ℂ) (x y : E) : signal N z x y = z (m x y) * z (m y x) := by
  by_cases e : Touch N x y
  · rw [signal,of_apply,if_pos e]
    rcases h.1 _ _ e with a|a
    · have b : m y x = y := h.reversed.symm (x := y) (y := x) a
      rw [a,b]
    rw [h.symm a,a,mul_comm]
  have p : Opposite N x y (m x y) (m y x) := by
    refine ⟨e,fun a => ?_⟩
    rw [← h.unordered,Binary.Answer,or_iff_right (fun q => e q.1),and_iff_right e]
  exact p.signal_eq (h.changes e) z

def mass (z : E → ℂ) : ℝ := ∑ a, normSq (z a)

def power (N : Set (Set E)) (z : E → ℂ) : ℝ :=
  ∑ p : E × E, normSq (signal N z p.1 p.2)

theorem square_mass (z : E → ℂ) :
    ∑ p : E × E, normSq (z p.1 * z p.2) = (mass z)^2 := by
  simp only [Fintype.sum_prod_type,Complex.normSq_mul,mass,pow_two,
    Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

def Lossless (N : Set (Set E)) : Prop := ∀ z, power N z = (mass z)^2

theorem Activation.Pairs.lossless (h : Pairs N) : Lossless N := by
  intro z
  rw [power,← square_mass]
  exact Fintype.sum_equiv h.perm _ _ (fun p => congrArg normSq (h.signal_perm z p))

/-- On indicator functions, read the exact activation relation. -/
def indicator (S : Set E) (a : E) : ℂ := if a ∈ S then 1 else 0

theorem signal_mask (N : Set (Set E)) (S : Set E) :
    signal N (indicator S) = Passage.mask (Gate N S) := by
  apply Matrix.ext
  intro a b
  rw [signal,of_apply,Passage.mask,of_apply]
  by_cases t : Touch N a b
  · rw [if_pos t,Gate,or_iff_left (fun p => p.1 t),and_iff_right t]
    by_cases x : a ∈ S <;> by_cases y : b ∈ S <;>
      simp only [indicator,x,y,if_true,if_false,one_mul,zero_mul,true_and,false_and]
  rw [if_neg t,Gate,or_iff_right (fun p => t p.1),Lit,and_iff_right t]
  split
  · next u =>
    apply prod_eq_one
    intro z hz
    obtain ⟨l,r⟩ := (mem_filter.mp hz).2
    exact if_pos (u _ l r)
  · next u =>
    by_contra n
    apply u
    intro z l r
    by_contra miss
    exact (prod_ne_zero_iff.mp n z (mem_filter.mpr ⟨mem_univ _,l,r⟩)) (if_neg miss)

def active (N : Set (Set E)) (S : Set E) :=
  univ.filter fun p : E × E => Gate N S p.1 p.2

theorem mask_mass (S : Finset E) : mass (indicator (S : Set E)) = (S.card : ℝ) := by
  unfold mass
  have e (x) : normSq (indicator (S : Set E) x) = if x ∈ S then (1 : ℝ) else 0 := by
    by_cases h : x ∈ S <;> simp only [indicator,mem_coe,h,if_true,if_false,map_one,map_zero]
  simp only [e,sum_boole]
  congr 2
  ext
  simp only [mem_filter,mem_univ,true_and]

theorem mask_power (N : Set (Set E)) (S : Set E) :
    power N (indicator S) = ((active N S).card : ℝ) := by
  rw [power,signal_mask]
  simp only [Passage.mask,of_apply,apply_ite normSq,map_one,map_zero,sum_boole,active]

/-- Only the two smallest nonempty cardinalities need testing. -/
def Counts (N : Set (Set E)) : Prop :=
  (∀ x, (active N {x}).card = 1) ∧
  (∀ x y, ¬ Touch N x y → (active N {x,y}).card = 4)

theorem Lossless.card (h : Lossless N) (S : Finset E) :
    (active N (S : Set E)).card = S.card^2 := by
  have e := h (indicator (S : Set E))
  rw [mask_power,mask_mass] at e
  exact_mod_cast e

theorem Lossless.counts (h : Lossless N) : Counts N := by
  constructor
  · intro x
    have e := h.card {x}
    rwa [coe_singleton,card_singleton,one_pow] at e
  · intro x y n
    have e := h.card {x,y}
    rw [coe_insert,coe_singleton,card_pair (fun p => n (.inl p))] at e
    exact e

theorem Counts.pairs (h : Counts N) : Pairs N := by
  have unique (x a b) (e : Gate N {x} a b) : a = b := by
    have s : (active N {x}).card ≤ 1 := (h.1 x).le
    have f : Gate N {x} x x := .inl ⟨.inl rfl,rfl,rfl⟩
    have eq : (a,b) = (x,x) := card_le_one.mp s _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      _ (mem_filter.mpr ⟨mem_univ _,f⟩)
    exact (Prod.mk.inj eq).1.trans (Prod.mk.inj eq).2.symm
  intro x y n
  have exists_lit : ∃ a b, Lit N {x,y} a b := by
    by_contra p
    have sub : active N {x,y} ⊆ {(x,x),(y,y)} := by
      intro t ht
      rcases (mem_filter.mp ht).2 with ⟨u,l,r⟩|e
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at l r
        rw [mem_insert,mem_singleton]
        rcases l with l|l <;> rcases r with r|r
        · exact .inl (Prod.ext l r)
        · exact (n (l ▸ r ▸ u)).elim
        · exact (n (l ▸ r ▸ u.flip)).elim
        · exact .inr (Prod.ext l r)
      · exact (p ⟨_,_,e⟩).elim
    have le := card_le_card sub
    have ne : (x,x) ≠ (y,y) := fun e => n (.inl (Prod.mk.inj e).1)
    rw [h.2 _ _ n,card_pair ne] at le
    exact (by decide : ¬ (4 : ℕ) ≤ 2) le
  obtain ⟨a,b,g⟩ := exists_lit
  exact ⟨a,b,g,fun e => g.1 (.inl (unique x a b (.inr e))),
    fun e => g.1 (.inl (unique y a b (.inr e)))⟩

theorem lossless_iff (N : Set (Set E)) : Lossless N ↔ Pairs N :=
  ⟨fun h => h.counts.pairs,Pairs.lossless⟩

theorem counts_iff (N : Set (Set E)) : Counts N ↔ Lossless N :=
  ⟨fun h => h.pairs.lossless,Lossless.counts⟩

#print axioms Activation.Pairs.signal_perm
#print axioms Binary.Responds.signal_eq
#print axioms signal_mask
#print axioms Lossless.card
#print axioms lossless_iff
#print axioms counts_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
