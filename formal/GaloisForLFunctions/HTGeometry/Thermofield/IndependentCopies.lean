import GaloisForLFunctions.HTGeometry.Thermofield.TreeProducts

/-!
# Resetting the source at every site

If the energy column is allowed to vary from one copy to the next,
all normalized limits of an ultrametric family at all powers depend
only on its zero classes. The same holds for the products in word
coordinates. Sharing the choice of spectrum permits strictly more
information even when only the product is retained.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

/-- Sum of the separately chosen orders. -/
def separate (d : ι → ι → ℕ) (n : ℕ) (u v : Fin n → ι) := ∑ l, d (u l) (v l)

theorem independent (h : Directed d) (n : ℕ) : Directed (separate d n) := by
  refine ⟨fun u => by simp only [separate,h.1,Finset.sum_const_zero],fun u v w => ?_⟩
  unfold separate
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => h.2 (u l) (v l) (w l)

theorem independent_present (hd : Directed d) (n : ℕ) :
    Presents (row (separate d n)) (separate d n) := (independent hd n).columns

theorem between_letters (hd : Ultra d) (i j k : ι) :
    d i j + d j k = d i k ↔ d i j = 0 ∨ d j k = 0 := by
  have h := hd.2.2 i j k
  have h₁ := hd.2.2 j i k
  have h₂ := hd.2.2 i k j
  rw [hd.2.1 j i] at h₁
  rw [hd.2.1 k j] at h₂
  omega

theorem separate_between (hd : Ultra d) (u v w : Fin n → ι) :
    separate d n u v + separate d n v w = separate d n u w ↔
      ∀ l, d (u l) (v l) = 0 ∨ d (v l) (w l) = 0 := by
  unfold separate
  rw [← Finset.sum_add_distrib,eq_comm,Finset.sum_eq_sum_iff_of_le
    (fun l _ => hd.directed.2 (u l) (v l) (w l))]
  simp only [Finset.mem_univ,forall_const]
  exact forall_congr' fun l => eq_comm.trans (between_letters hd (u l) (v l) (w l))

def freeOutput (d : ι → ι → ℕ) (n : ℕ) :=
  chart (row (separate d n)) (separate d n) 0

theorem free_zeros (hd : Ultra d) (u v : Fin n → ι) (a : Option (Fin n → ι)) :
    weight (row (separate d n)) (separate d n) a u v = 0 ↔
      ∀ l, d (u l) (v l) = 0 ∨ a.elim False (fun w => d (v l) (w l) = 0) := by
  cases a with
  | none => simp [weight,separate,Finset.sum_eq_zero_iff]
  | some w =>
    have ht := (independent hd.directed n).2 u v w
    rw [weight,row,row,Nat.sub_eq_zero_iff_le]
    change _ ↔ ∀ l, d (u l) (v l) = 0 ∨ d (v l) (w l) = 0
    rw [← separate_between hd u v w]
    omega

theorem free_blind (hd : Ultra d) (he : Ultra e) (h : ∀ i j, d i j = 0 ↔ e i j = 0)
    (n : ℕ) : freeOutput d n = freeOutput e n := by
  funext X a
  apply Matrix.ext
  intro u v
  have hw : weight (row (separate d n)) (separate d n) a u v = 0 ↔
      weight (row (separate e n)) (separate e n) a u v = 0 := by
    rw [free_zeros hd,free_zeros he]
    cases a <;> simp only [Option.elim_none,Option.elim_some,h]
  unfold freeOutput chart
  by_cases hz : weight (row (separate d n)) (separate d n) a u v = 0
  · rw [hz,hw.mp hz]
  rw [Complex.ofReal_zero,zero_pow hz,zero_pow (mt hw.mpr hz)]

theorem free_products [Fintype ι] (hd : Ultra d) (he : Ultra e)
    (h : ∀ i j, d i j = 0 ↔ e i j = 0) (n : ℕ) :
    compose (separate d n) 0 = compose (separate e n) 0 := by
  funext X Y
  apply Matrix.ext
  intro u v
  rw [(independent hd.directed n).geodesic,(independent he.directed n).geodesic]
  simp only [separate_between hd,separate_between he,h]

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
