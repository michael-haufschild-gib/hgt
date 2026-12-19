import GaloisForLFunctions.HTGeometry.Thermofield.ShortComparisons

/-!
# Comparing all distances without any normalization

Thresholds from two blocks determine the ratio of every two
distances sharing an endpoint. Symmetry propagates this information
to every pair. A zero edge can be contracted in either table.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

def Proportional (d e : ι → ι → ℕ) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ i j, a * d i j = b * e i j

theorem Ultra.collapse (hd : Ultra d) (hz : d i j = 0) (k : ι) : d i k = d j k := by
  have h := hd.2.2 i j k
  have f := hd.2.2 j i k
  rw [hd.2.1 j i] at f
  omega

variable (hd : Ultra d) (he : Ultra e) (h : Tests (2*N-2) d e) (hn : 2 ≤ N)
  (bd : ∀ i j, d i j ≤ N) (be : ∀ i j, e i j ≤ N)

include hd he h hn in
theorem Tests.zero (i j : ι) : d i j = 0 ↔ e i j = 0 := by
  have e₀ := h.compare hd he hn i j i
  rw [hd.1,he.1] at e₀
  omega

include hd he h hn bd be in
theorem Tests.local_ratio (k i j : ι) : d k i * e k j = e k i * d k j := by
  have f (x y : ι) (hx : d k x < d k y) : d k x * e k y = e k x * d k y := by
    have hy : e k x < e k y := lt_of_not_ge
      (fun v => hx.not_ge ((h.compare hd he hn k y x).mpr v))
    exact (h.cuts hd he hn hx).ratio hx hy (bd k y) (be k y)
  rcases lt_trichotomy (d k i) (d k j) with hx|hx|hx
  · exact f i j hx
  · have hy := le_antisymm ((h.compare hd he hn k i j).mp hx.le)
      ((h.compare hd he hn k j i).mp hx.ge)
    rw [hx,hy,mul_comm]
  rw [mul_comm,mul_comm (e k i)]
  exact (f j i hx).symm

include hd he h hn bd be in
theorem Tests.global_ratio (i j k l : ι) : d i j * e k l = e i j * d k l := by
  by_cases hz : d i k = 0
  · have hz' := (h.zero hd he hn i k).mp hz
    rw [← hd.collapse hz,← he.collapse hz']
    exact h.local_ratio hd he hn bd be _ _ _
  have ha := h.local_ratio hd he hn bd be i j k
  have hb := h.local_ratio hd he hn bd be k i l
  rw [hd.2.1 k i,he.2.1 k i] at hb
  apply mul_left_cancel₀ hz
  calc
    _ = d i j * (d i k * e k l) := by ring
    _ = d i j * (e i k * d k l) := by rw [hb]
    _ = e i j * d i k * d k l := by rw [← mul_assoc,ha]
    _ = _ := by ring

include hd he h hn bd be in
theorem Tests.reconstruct : Proportional d e := by
  by_cases hz : ∀ i j, d i j = 0
  · refine ⟨1,1,one_pos,one_pos,fun i j => ?_⟩
    rw [hz,(h.zero hd he hn i j).mp (hz i j)]
  obtain ⟨k,hk⟩ := not_forall.mp hz
  obtain ⟨l,hk⟩ := not_forall.mp hk
  have hp : e k l ≠ 0 := mt (h.zero hd he hn k l).mpr hk
  refine ⟨e k l,d k l,Nat.pos_of_ne_zero hp,Nat.pos_of_ne_zero hk,fun i j => ?_⟩
  rw [mul_comm,mul_comm (d k l)]
  exact h.global_ratio hd he hn bd be i j k l

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
