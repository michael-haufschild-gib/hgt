import GaloisForLFunctions.HTGeometry.Thermofield.CornerLimits

/-!
# Labelled Gibbs data as finite probes of energy rows

Ground is fixed at energy zero. The signed multiplicities of the other
letters in two words give an integral linear functional on each spectrum.
The leading observations measure its positive maximum and all labels
attaining it. A strictly exposed row can be recovered entry by entry
with an explicit bound on the number of copies.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tomography
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {p q : σ → ι → ℕ}

/-- The entire labelled limiting chart and its normalization. -/
def Same (p q : σ → ι → ℕ) (n : ℕ) :=
  let r := together (ground ∘ p) n
  let s := together (ground ∘ q) n
  distance r = distance s ∧
    chart r (distance r) 0 = chart s (distance s) 0

def score (w : ι → ℤ) (x : ι → ℕ) : ℤ := ∑ i, w i * (x i : ℤ)

def copies (w : ι → ℤ) := ∑ i, (w i).natAbs

def Leads (p : σ → ι → ℕ) (w : ι → ℤ) (a : σ) :=
  0 ≤ score w (p a) ∧ ∀ b, score w (p b) ≤ score w (p a)

omit [Fintype σ] in
/-- Compare a positive letter with ground once per unit of coefficient.
Reverse the comparison for negative coefficients. -/
theorem words (w : ι → ℤ) :
    ∃ (u v : Fin (copies w) → Option ι), ∀ x : ι → ℕ,
      (∑ j, (ground x (u j) : ℤ)) - ∑ j, (ground x (v j) : ℤ) = score w x := by
  let J := Σ i, Fin (w i).natAbs
  have h : Fintype.card J = copies w := by simp [J,Fintype.card_sigma,copies]
  let e := (Fintype.equivFinOfCardEq h).symm
  let u (j : J) := if 0 ≤ w j.1 then some j.1 else none
  let v (j : J) := if 0 ≤ w j.1 then none else some j.1
  refine ⟨u ∘ e,v ∘ e,fun x => ?_⟩
  rw [← Finset.sum_sub_distrib]
  change (∑ j, ((ground x (u (e j)) : ℤ) - ground x (v (e j)))) = _
  rw [Equiv.sum_comp e (fun j => ((ground x (u j) : ℤ) - ground x (v j))),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ w i
  · simp only [u,v,hi,if_true,ground,Nat.cast_zero,sub_zero,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Int.natAbs_of_nonneg hi]
  · simp only [u,v,hi,if_false,ground,Nat.cast_zero,zero_sub,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hi),neg_mul_neg]

omit [Fintype ι] in
theorem attained {r : σ → ι → ℕ} {u v : ι} {a : σ}
    (hp : 0 ≤ (r a u : ℤ) - r a v)
    (hm : ∀ b, (r b u : ℤ) - r b v ≤ (r a u : ℤ) - r a v) :
    (r a u : ℤ) - r a v = distance r u v := by
  have hb := (presents_distance r u v).1 a
  rcases (presents_distance r u v).2 with hz|⟨b,hb'⟩
  · omega
  · have := hm b
    omega

omit [Fintype ι] in
theorem transfer {r s : σ → ι → ℕ} {u v : ι} {a : σ}
    (hc : chart r (distance r) 0 = chart s (distance s) 0)
    (h : (r a u : ℤ) - r a v = distance r u v) :
    (s a u : ℤ) - s a v = distance s u v := by
  have hr := ((presents_distance r).exposed (some a) u v).mpr h
  apply ((presents_distance s).exposed (some a) u v).mp
  by_contra hh
  have := congrArg (fun f => f (fun _ _ => (1:ℂ)) (some a) u v) hc
  simp only [chart,hr,pow_zero,Complex.ofReal_zero,zero_pow hh,zero_mul,one_mul] at this
  exact one_ne_zero this

/-- A maximizing row has exactly the same value in the other system. -/
theorem Same.value {w : ι → ℤ} (h : Same p q (copies w)) {a : σ}
    (ha : Leads p w a) : score w (p a) = score w (q a) := by
  obtain ⟨u,v,hw⟩ := words w
  let r := together (ground ∘ p) (copies w)
  let s := together (ground ∘ q) (copies w)
  have get (f : σ → ι → ℕ) (b : σ) :
      (together (ground ∘ f) (copies w) b u : ℤ) -
        together (ground ∘ f) (copies w) b v = score w (f b) := by
    simpa only [together,Function.comp_apply,Nat.cast_sum] using hw (f b)
  have ha' := attained (r := r) (u := u) (v := v) (a := a)
    (by unfold r;rw [get];exact ha.1)
    (by intro b;unfold r;rw [get,get];exact ha.2 b)
  have hb' := transfer h.2 ha'
  rw [← get p a,← get q a,ha',hb',h.1]

omit [Fintype σ] in
theorem score_combination (u v : ι → ℤ) (a b : ℤ) (x : ι → ℕ) :
    score (fun i => a * u i + b * v i) x = a * score u x + b * score v x := by
  simp only [score,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

omit [Fintype σ] in
theorem score_neg (u : ι → ℤ) (x : ι → ℕ) :
    score (-u) x = -score u x := by
  simp [score,Finset.sum_neg_distrib]

section
variable [DecidableEq ι]

def perturbed (w : ι → ℤ) (L : ℕ) (i : ι) (j : ι) : ℤ :=
  L * w j + if j = i then 1 else 0

omit [Fintype σ] in
theorem perturbed_score (w : ι → ℤ) (L : ℕ) (i : ι) (x : ι → ℕ) :
    score (perturbed w L i) x = L * score w x + x i := by
  simp only [score,perturbed,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true]

omit [Fintype σ] in
theorem perturbed_copies (w : ι → ℤ) (L : ℕ) (i : ι) :
    copies (perturbed w L i) ≤ L * copies w + 1 := by
  unfold copies perturbed
  refine (Finset.sum_le_sum (fun j _ => Int.natAbs_add_le ((L:ℤ) * w j)
      (if j = i then 1 else 0))).trans ?_
  simp [Int.natAbs_mul,Finset.sum_add_distrib,Finset.mul_sum,apply_ite Int.natAbs]

omit [DecidableEq ι] in
/-- A strict maximum is reconstructed using one extra letter on top of
L repetitions. Ties after this perturbation are harmless. -/
theorem exposed {w : ι → ℤ} {L : ℕ} {a : σ} (hl : ∀ b i, p b i ≤ L)
    (hs : ∀ n, n ≤ L * copies w + 1 → Same p q n)
    (hp : 0 < score w (p a)) (hm : ∀ b, b ≠ a → score w (p b) < score w (p a)) :
    p a = q a := by
  classical
  have hL : 0 < L := by
    by_contra h
    have he (i : ι) : p a i = 0 := Nat.eq_zero_of_le_zero ((hl a i).trans (not_lt.mp h))
    simp [score,he] at hp
  have le : copies w ≤ L * copies w + 1 :=
    le_trans (Nat.le_mul_of_pos_left _ hL) (Nat.le_succ _)
  have hw : Leads p w a := by
    refine ⟨hp.le,fun b => ?_⟩
    by_cases h : b = a
    · rw [h]
    · exact (hm b h).le
  have he := (hs _ le).value hw
  funext i
  have hi : Leads p (perturbed w L i) a := by
    constructor
    · rw [perturbed_score]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) hp.le) (Int.natCast_nonneg _)
    · intro b
      by_cases h : b = a
      · rw [h]
      rw [perturbed_score,perturbed_score]
      have h' := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr (hm b h))
        (Int.natCast_nonneg L)
      rw [mul_add,mul_one] at h'
      have := hl b i
      omega
  have := (hs _ (perturbed_copies w L i)).value hi
  rw [perturbed_score,perturbed_score,he] at this
  omega
end

omit [Fintype ι] in
theorem Same.symm {n : ℕ} (h : Same p q n) : Same q p n := ⟨h.1.symm,h.2.symm⟩

/-- A bound on all the energies always exists for finite systems. -/
theorem finite_height (p : σ → ι → ℕ) : ∃ L, ∀ a i, p a i ≤ L := by
  refine ⟨Finset.univ.sup (fun ai : σ × ι => p ai.1 ai.2),fun a i => ?_⟩
  exact Finset.le_sup (f := fun ai : σ × ι => p ai.1 ai.2) (Finset.mem_univ (a,i))

/-- Equality at all orders fixes every uniquely exposed nonzero row. -/
theorem unique {w : ι → ℤ} {a : σ} (hs : ∀ n, Same p q n)
    (hp : 0 < score w (p a)) (hm : ∀ b, b ≠ a → score w (p b) < score w (p a)) :
    p a = q a := by
  obtain ⟨L,hl⟩ := finite_height p
  exact exposed hl (fun n _ => hs n) hp hm

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tomography
