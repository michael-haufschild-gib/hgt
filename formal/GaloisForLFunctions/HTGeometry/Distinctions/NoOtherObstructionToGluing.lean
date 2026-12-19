import GaloisForLFunctions.HTGeometry.Distinctions.PathsOfPartialRecords

/-!
# The exact obstruction to a joint record

Arbitrary partial minimum observations extend simultaneously precisely when every loop forgets the labels. A choice of reference in each component constructs all necessary coordinates.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {req : I → I → Set (Set (Set (Bool × X)))} {k : I}

theorem Fits.trace [Finite X] (h : Fits M req K) (i j : I) :
    Minimum M (pair K i j) := by
  obtain ⟨E,t,_⟩ := h.1.coordinates (finite_complete M) i
  rw [t.from_origin h.1 h.2.1]
  exact link_minimum _ (t.1 _)

theorem Fits.round [Finite X] (h : Fits M req K) (i : I) :
    pair K i i = eraseIndex M := by
  obtain ⟨E,t,_⟩ := h.1.coordinates (finite_complete M) i
  rw [t.from_origin h.1 h.2.1,t.origin h.1.1,link_id]

theorem Fits.step [Finite X] (h : Fits M req K) (i j k : I) :
    Then M (pair K i j) (pair K j k) (pair K i k) := by
  obtain ⟨E,t,_⟩ := h.1.coordinates (finite_complete M) j
  have a := h.1
  have d := h.2.1
  rw [t.two a d i j,t.from_origin a d k,t.two a d i k,t.origin a.1]
  exact (then_link _ (t.1 i).inverse (t.1 k)).mpr rfl

theorem Fits.obeys [Finite X] (h : Fits M req K) (p : Path M req i j B) :
    pair K i j = B := by
  induction p with
  | stay => exact h.round _
  | given b => exact h.2.2 _ _ _ b
  | @back i j B _ ih =>
    have t := h.step i j i
    rw [h.round,ih] at t
    exact ((reversal _ _ _).mp t).2
  | @follow i j k B C D _ _ w p q =>
    have t := h.step i j k
    rw [p,q] at t
    exact t.unique w

theorem Fits.flat [Finite X] (h : Fits M req K) : Flat M req :=
  ⟨fun i j _ b => (h.2.2 _ _ _ b) ▸ h.trace i j,
    fun i _ p => (h.obeys p).symm.trans (h.round i)⟩

theorem Flat.charts [Finite X] (a : Flat M req) :
    ∃ E, Family M E ∧ ∀ i j B, Path M req i j B →
      link (finite_complete M) ((E j).trans (E i).symm) = B := by
  obtain ⟨r,t,b⟩ := a.1.representatives
  have label (i : I) : ∃ e, Symmetry M e ∧ Path M req (r i) i (link (finite_complete M) e) := by
    obtain ⟨U,p⟩ := t i
    obtain ⟨e,⟨l,w⟩,_⟩ := (two_finite _ _).mp (p.valid a.1)
    exact ⟨e,l,w ▸ p⟩
  choose E h s using label
  refine ⟨E,h,fun i j B p => ?_⟩
  have w := s j
  rw [← b i j ⟨B,p⟩] at w
  have u := (s i).back
  rw [reverse_link _ (h i)] at u
  exact a.unique (u.follow w ((then_link _ (h i).inverse (h j)).mpr rfl)) p

/-- No compatibility among paths other than the loop test is required.
The family of requested records may have arbitrary cardinality. -/
theorem exists_fit [Finite X] (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X))))
    (i : I) : (∃ K, Fits M req K) ↔ Flat M req := by
  refine ⟨by rintro ⟨_,p⟩; exact p.flat,fun a => ?_⟩
  obtain ⟨E,t,l⟩ := a.charts
  let g := finite_complete M
  exact ⟨_,t.exhaustive g,t.stable g i,fun j k B b =>
    (t.two g j k).trans (l j k _ (.given b))⟩

theorem fits_finite [Finite I] [Finite X] (i : I) :
    Fits M req K ↔ Minimum M K ∧ ∀ j k B, B ∈ req j k → pair K j k = B := by
  rw [minimum_iff i]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,finite_complete _,h.2⟩⟩

#print axioms Fits.trace
#print axioms Fits.round
#print axioms Fits.step
#print axioms Fits.obeys
#print axioms Fits.flat
#print axioms Flat.charts
#print axioms exists_fit
#print axioms fits_finite

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
