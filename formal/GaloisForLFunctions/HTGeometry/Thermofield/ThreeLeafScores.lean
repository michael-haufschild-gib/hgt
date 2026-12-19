import GaloisForLFunctions.HTGeometry.Thermofield.LeadingLabels

/-!
# The gains for a three-leaf tree

Two leaves are separated by one unit and the third is at distance
L from both. The three gains depend only on the signed numbers of
occurrences of the letters.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

def fork (L : ℕ) (i j : Fin 3) :=
  if i = j then 0 else if i = 2 ∨ j = 2 then L else 1

theorem fork_ultra {L : ℕ} (hl : 1 ≤ L) : Ultra (fork L) := by
  refine ⟨fun i => by simp [fork],?_,?_⟩
  · intro i j
    simp only [fork,eq_comm,or_comm]
  intro i j k
  by_cases hij : i = j
  · subst j;exact le_max_right _ _
  by_cases hjk : j = k
  · subst k;exact le_max_left _ _
  unfold fork
  rw [if_neg hij,if_neg hjk]
  split_ifs <;> omega

theorem fork_bound {L : ℕ} (hl : 1 ≤ L) (i j : Fin 3) : fork L i j ≤ L := by
  unfold fork
  split_ifs <;> omega

theorem fork_different {L M : ℕ} (h : L ≠ M) : ¬ Proportional (fork L) (fork M) := by
  rintro ⟨a,b,ha,_,e⟩
  have he : a = b := by simpa [fork] using e 0 1
  subst b
  exact h (mul_left_cancel₀ ha.ne' (show a*L = a*M by simpa [fork] using e 0 2))

def tally (u : Fin n → Fin 3) (i : Fin 3) : ℕ := ∑ j, if u j = i then 1 else 0

def signed (u v : Fin n → Fin 3) (i : Fin 3) : ℤ := tally u i - (tally v i : ℤ)

theorem tally_sum (u : Fin n → Fin 3) : tally u 0 + tally u 1 + tally u 2 = n := by
  simp only [tally,← Finset.sum_add_distrib]
  have e (i : Fin 3) : (if i = 0 then 1 else 0) +
      (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) = 1 := by
    fin_cases i <;> decide
  simp [e]

theorem signed_sum (u v : Fin n → Fin 3) :
    signed u v 0 + signed u v 1 + signed u v 2 = 0 := by
  have := tally_sum u
  have := tally_sum v
  unfold signed
  omega

theorem fork_totals (L : ℕ) (u : Fin n → Fin 3) :
    total (fork L) u 0 = tally u 1 + L*tally u 2 ∧
    total (fork L) u 1 = tally u 0 + L*tally u 2 ∧
    total (fork L) u 2 = L*(tally u 0 + tally u 1) := by
  simp only [total,tally,Finset.mul_sum,← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩ <;>
    intro i _ <;> generalize u i = x <;> fin_cases x <;> simp [fork]

theorem fork_gains (L : ℕ) (u v : Fin n → Fin 3) :
    gain (fork L) u v (.some 0) = signed u v 1 + L * signed u v 2 ∧
    gain (fork L) u v (.some 1) = signed u v 0 + L * signed u v 2 ∧
    gain (fork L) u v (.some 2) = -(L * signed u v 2) := by
  obtain ⟨a,b,c⟩ := fork_totals L u
  obtain ⟨x,y,z⟩ := fork_totals L v
  have hs := signed_sum u v
  have he : signed u v 0 + signed u v 1 = -signed u v 2 := by omega
  simp only [gain,a,b,c,x,y,z]
  refine ⟨?_,?_,?_⟩
  · unfold signed
    push_cast
    ring
  · unfold signed
    push_cast
    ring
  rw [← mul_neg,← he]
  unfold signed
  push_cast
  ring

theorem winner (d : Fin 3 → Fin 3 → ℕ) (u v : Fin n → Fin 3) (a : Option (Fin 3)) :
    Wins d u v a ↔ 0 ≤ gain d u v a ∧ gain d u v (.some 0) ≤ gain d u v a ∧
      gain d u v (.some 1) ≤ gain d u v a ∧ gain d u v (.some 2) ≤ gain d u v a := by
  refine ⟨fun h => ⟨h none,h _,h _,h _⟩,fun h b => ?_⟩
  cases b with
  | none => exact h.1
  | some b =>
    fin_cases b
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
