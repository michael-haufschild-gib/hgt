import GaloisForLFunctions.HTGeometry.Thermofield.TreeTomography

/-!
# Recovering channels from the product

For any directed distance, products ending at a constant word say
which distance columns attained the maximum on the first leg.
The direct channel need not be queried. For an ultrametric at one
copy the answer detects only which labels have distance zero.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

theorem Ultra.directed (h : Ultra d) : Directed d :=
  ⟨h.1,fun i j k => (h.2.2 i j k).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))⟩

variable [Fintype ι]

theorem terminal (h : Directed d) (u : Fin n → ι) (j : ι) :
    orders d n u (fun _ => j) = total d u j := by
  have ht : total d (fun _ : Fin n => j) j = 0 := by simp [total,h.1]
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    apply Nat.sub_le_iff_le_add.mpr
    unfold together row total
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => h.2 (u l) j a
  have he := gain_le d u (fun _ => j) (.some j)
  rw [gain,ht] at he
  omega

theorem via_terminal (hd : Directed d) (u v : Fin n → ι) (j : ι) :
    Wins d u v (.some j) ↔ orders d n u v + orders d n v (fun _ => j) =
      orders d n u (fun _ => j) := by
  rw [winning,(presents_distance (together (row d) n)).exposed,← word_gain,
    gain,terminal hd,terminal hd,orders]
  omega

abbrev product (d : ι → ι → ℕ) (n : ℕ) := compose (orders d n) 0

theorem product_of_output (he : output d n = output e n) : product d n = product e n := by
  have hd := presents_distance (together (row d) n)
  have hf := presents_distance (together (row e) n)
  funext X Y
  apply hd.injective 0
  change output d n (product d n X Y) = output d n (product e n X Y)
  have aux (c : ι → ι → ℕ) :
      output c n (product c n X Y) = fun a => output c n X a * output c n Y a :=
    funext ((presents_distance (together (row c) n)).chart_mul 0 X Y)
  rw [aux d,he,aux e]

/-- Read the structure constant with middle index v. -/
theorem product_test (d : ι → ι → ℕ) (u v w : Fin n → ι) [DecidableEq ι] :
    product d n (fun _ b => if b = v then 1 else 0) (fun _ _ => 1) u w = 1 ↔
      orders d n u v + orders d n v w = orders d n u w := by
  have hd : Directed (orders d n) := (presents_distance _).directed
  unfold product
  rw [hd.geodesic,Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [hb]
  simp

theorem from_product (hd : Directed d) (he : Directed e) (h : product d n = product e n)
    (u v : Fin n → ι) (j : ι) : Wins d u v (.some j) ↔ Wins e u v (.some j) := by
  classical
  rw [via_terminal hd,via_terminal he,← product_test,← product_test,h]

theorem one_order (hd : Directed d) (u v : Fin 1 → ι) :
    orders d 1 u v = d (u 0) (v 0) := by
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  conv => lhs;rw [hv,terminal hd]
  simp [total]

theorem one_winner (hd : Ultra d) (u v : Fin 1 → ι) (j : Option ι) :
    Wins d u v j ↔ d (u 0) (v 0) = 0 ∨ j.elim False (fun a => d (v 0) a = 0) := by
  cases j with
  | none =>
    rw [winning,weight,one_order hd.directed]
    simp
  | some a =>
    rw [via_terminal hd.directed,one_order hd.directed,one_order hd.directed,
      one_order hd.directed]
    change d (u 0) (v 0) + d (v 0) a = d (u 0) a ↔
      d (u 0) (v 0) = 0 ∨ d (v 0) a = 0
    constructor
    · have := hd.2.2 (u 0) (v 0) a
      omega
    rintro (hz|hz)
    · rw [hz,zero_add,hd.collapse hz a]
    rw [hz,add_zero,hd.2.1 (u 0) (v 0),hd.collapse hz (u 0),hd.2.1]

theorem one_iff (hd : Ultra d) (he : Ultra e) :
    output d 1 = output e 1 ↔ ∀ i j, d i j = 0 ↔ e i j = 0 := by
  rw [output_iff]
  constructor
  · intro f i j
    simpa only [one_winner hd,one_winner he,Option.elim_none,or_false]
      using f (fun _ => i) (fun _ => j) none
  intro h u v a
  cases a <;> simp only [one_winner hd,one_winner he,Option.elim_none,Option.elim_some,h]

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
