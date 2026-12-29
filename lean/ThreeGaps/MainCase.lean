import ThreeGaps.Columns

/-!
# Blocks and the main case (Sections 3 and 4 of `PROOF.md`)

The number `a + i (p + q) + j p` is written `f a (i, j)`. Everything is said about sets `Q` of
places `(i, j)` on which `f a` is injective.
-/

set_option linter.unusedSectionVars false

namespace ThreeGaps

variable {r : ℕ} [NeZero r]

def f (p q : ℤ) (a : ZMod r) (x : ℕ × ℕ) : ZMod r := a + x.1 * ((p : ZMod r) + (q : ZMod r)) + x.2 * p

/-- If the places in `Q` have different remainders, their columns can be tiled. -/
def GoodAt (p q : ℤ) (a : ZMod r) (Q : Set (ℕ × ℕ)) : Prop :=
  Set.InjOn (f p q a) Q → Good p q (f p q a '' Q)

theorem GoodAt.union {p q : ℤ} {a : ZMod r} {Q Q' : Set (ℕ × ℕ)} (h : GoodAt p q a Q)
    (h' : GoodAt p q a Q') (hd : ∀ x ∈ Q, x ∉ Q') : GoodAt p q a (Q ∪ Q') := by
  intro hi
  rw [Set.image_union]
  apply (h (hi.mono Set.subset_union_left)).union (h' (hi.mono Set.subset_union_right))
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact hd x hx (hi (Or.inr hy) (Or.inl hx) e ▸ hy)

theorem goodAt3 {p q : ℤ} {a : ZMod r} (u v w : ℕ × ℕ) (hv : f p q a v = f p q a u + p)
    (hw : f p q a w = f p q a v + q) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    GoodAt p q a {u, v, w} := by
  intro hi
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  exact chain3 _ _ _ hv hw (hi.ne (by simp) (by simp) h1) (hi.ne (by simp) (by simp) h2)
    (hi.ne (by simp) (by simp) h3)

theorem goodAt3' {p q : ℤ} {a : ZMod r} (u v w : ℕ × ℕ) (hv : f p q a v = f p q a u + q)
    (hw : f p q a w = f p q a v + p) (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    GoodAt p q a {u, v, w} := by
  intro hi
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  exact (chain3 _ _ _ hv hw (hi.ne (by simp) (by simp) h1) (hi.ne (by simp) (by simp) h2)
    (hi.ne (by simp) (by simp) h3)).swap

/-- A block: `m` places wide, `h` places high. -/
def rect (i m j h : ℕ) : Set (ℕ × ℕ) := {x | i ≤ x.1 ∧ x.1 < i + m ∧ j ≤ x.2 ∧ x.2 < j + h}

section
variable (p q : ℤ) (a : ZMod r) (i j : ℕ)

theorem rect22 : GoodAt p q a (rect i 2 j 2) := by
  have : rect i 2 j 2 = {(i, j), (i, j + 1), (i + 1, j), (i + 1, j + 1)} := by
    ext ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]; omega
  rw [this]
  intro hi
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  refine chain4 _ _ _ _ ?_ ?_ ?_ (hi.ne ?_ ?_ ?_) (hi.ne ?_ ?_ ?_) (hi.ne ?_ ?_ ?_)
    (hi.ne ?_ ?_ ?_) (hi.ne ?_ ?_ ?_) (hi.ne ?_ ?_ ?_)
  all_goals first | (simp; done) | (simp only [f]; push_cast; ring)

theorem rect32 : GoodAt p q a (rect i 3 j 2) := by
  have : rect i 3 j 2 = {(i, j), (i, j + 1), (i + 1, j)} ∪
      {(i + 1, j + 1), (i + 2, j), (i + 2, j + 1)} := by
    ext ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Set.mem_union]; omega
  rw [this]
  refine (goodAt3 _ _ _ ?_ ?_ ?_ ?_ ?_).union (goodAt3' _ _ _ ?_ ?_ ?_ ?_ ?_) ?_
  all_goals first
    | (simp; done)
    | (simp only [f]; push_cast; ring)
    | (rintro ⟨x, y⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega)

theorem rect23 : GoodAt p q a (rect i 2 j 3) := by
  have : rect i 2 j 3 = {(i, j), (i, j + 1), (i + 1, j)} ∪
      {(i, j + 2), (i + 1, j + 1), (i + 1, j + 2)} := by
    ext ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Set.mem_union]; omega
  rw [this]
  refine (goodAt3 _ _ _ ?_ ?_ ?_ ?_ ?_).union (goodAt3' _ _ _ ?_ ?_ ?_ ?_ ?_) ?_
  all_goals first
    | (simp; done)
    | (simp only [f]; push_cast; ring)
    | (rintro ⟨x, y⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega)

/-- The places of the triangle. -/
def tri : Fin 6 → ℕ × ℕ := ![(i, j), (i, j + 1), (i, j + 2), (i + 1, j), (i + 1, j + 1), (i + 2, j)]

theorem tri_inj : Function.Injective (tri i j) := by
  intro c c' h
  fin_cases c <;> fin_cases c' <;> first | rfl | (simp [tri] at h)

theorem goodAt_tri : GoodAt p q a (Set.range (tri i j)) := by
  intro hi
  rw [← Set.range_comp]
  refine triangle _ (fun c c' h => tri_inj i j (hi ⟨c, rfl⟩ ⟨c', rfl⟩ h)) ?_ ?_ ?_ ?_ ?_
  all_goals simp [tri, f]; ring

theorem rect33 : GoodAt p q a (rect i 3 j 3) := by
  have : rect i 3 j 3 = Set.range (tri i j) ∪
      {(i + 1, j + 2), (i + 2, j + 1), (i + 2, j + 2)} := by
    ext ⟨x, y⟩
    simp only [rect, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Set.mem_union, Set.mem_range, Fin.exists_fin_succ, tri]
    simp
    omega
  rw [this]
  refine (goodAt_tri p q a i j).union (goodAt3' _ _ _ ?_ ?_ ?_ ?_ ?_) ?_
  all_goals first
    | (simp; done)
    | (simp only [f]; push_cast; ring)
    | (rintro ⟨x, y⟩
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_range,
         Fin.exists_fin_succ, tri]
       simp
       omega)
end

theorem rect_add_width {p q : ℤ} {a : ZMod r} {i m n j h : ℕ} (h1 : GoodAt p q a (rect i m j h))
    (h2 : GoodAt p q a (rect (i + m) n j h)) : GoodAt p q a (rect i (m + n) j h) := by
  have : rect i (m + n) j h = rect i m j h ∪ rect (i + m) n j h := by
    ext ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_union]; omega
  rw [this]
  refine h1.union h2 ?_
  rintro ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq]; omega

theorem rect_add_height {p q : ℤ} {a : ZMod r} {i m j h k : ℕ} (h1 : GoodAt p q a (rect i m j h))
    (h2 : GoodAt p q a (rect i m (j + h) k)) : GoodAt p q a (rect i m j (h + k)) := by
  have : rect i m j (h + k) = rect i m j h ∪ rect i m (j + h) k := by
    ext ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_union]; omega
  rw [this]
  refine h1.union h2 ?_
  rintro ⟨x, y⟩; simp only [rect, Set.mem_ofPred_eq]; omega

/-- Lemma 2: every block of width and height at least 2 can be cut into pieces. -/
theorem block (p q : ℤ) (a : ZMod r) (m h : ℕ) (hm : 2 ≤ m) (hh : 2 ≤ h) (i j : ℕ) :
    GoodAt p q a (rect i m j h) := by
  have low : ∀ m, 2 ≤ m → ∀ i j, GoodAt p q a (rect i m j 2) ∧ GoodAt p q a (rect i m j 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm i j
      obtain rfl | rfl | h : m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
      · exact ⟨rect22 p q a i j, rect23 p q a i j⟩
      · exact ⟨rect32 p q a i j, rect33 p q a i j⟩
      · obtain ⟨n, rfl⟩ : ∃ n, m = 2 + n := ⟨m - 2, by omega⟩
        have := ih n (by omega) (by omega) (i + 2) j
        exact ⟨rect_add_width (rect22 p q a i j) this.1, rect_add_width (rect23 p q a i j) this.2⟩
  induction h using Nat.strong_induction_on generalizing j with
  | _ h ih =>
    obtain rfl | rfl | h' : h = 2 ∨ h = 3 ∨ 4 ≤ h := by omega
    · exact (low m hm i j).1
    · exact (low m hm i j).2
    · obtain ⟨n, rfl⟩ : ∃ n, h = 2 + n := ⟨h - 2, by omega⟩
      exact rect_add_height (low m hm i j).1 (ih n (by omega) (by omega) _)

/-! ### Case `d = gcd(p + q, r) > 1` -/

theorem good_common {p q : ℤ} {n d : ℕ} (hr : r = n * d) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hs : Int.gcd (p + q) r = d) (hp : IsCoprime p (d : ℤ)) :
    Good p q (Set.univ : Set (ZMod r)) := by
  have sur : f p q (0 : ZMod r) '' (rect 0 n 0 d) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    have d0 : (d : ℤ) ≠ 0 := by omega
    have n0 : (n : ℤ) ≠ 0 := by omega
    obtain ⟨A, B, hAB⟩ := hp
    -- the row
    set j := x * A % d with hj
    have hj0 : 0 ≤ j := Int.emod_nonneg _ d0
    have hj1 : j < d := Int.emod_lt_of_pos _ (by omega)
    have h1 : x - j * p = d * (x * B + p * (x * A / d)) := by
      have := Int.emod_add_mul_ediv (x * A) d
      rw [← hj] at this
      linear_combination (-x) * hAB - p * this
    -- the place in the row
    have h2 : (d : ℤ) = (p + q) * Int.gcdA (p + q) r + r * Int.gcdB (p + q) r := by
      rw [← hs]; exact Int.gcd_eq_gcd_ab _ _
    set K := x * B + p * (x * A / d) with hK
    set l := K * Int.gcdA (p + q) r with hl
    set i := l % n with hi
    have hi0 : 0 ≤ i := Int.emod_nonneg _ n0
    have hi1 : i < n := Int.emod_lt_of_pos _ (by omega)
    have h3 := Int.emod_add_mul_ediv l n
    rw [← hi] at h3
    have h4 : (d : ℤ) ∣ p + q := by rw [← hs]; exact Int.gcd_dvd_left _ _
    obtain ⟨e, he⟩ := h4
    have hr' : (r : ℤ) = n * d := by exact_mod_cast hr
    have h5 : x = i * (p + q) + j * p + r * (e * (l / (n : ℤ)) + K * Int.gcdB (p + q) r) := by
      have h6 : (p + q) * l + r * (K * Int.gcdB (p + q) r) = d * K := by
        rw [hl]; linear_combination (-K) * h2
      have h7 : (r : ℤ) * (e * (l / (n : ℤ))) = (p + q) * (n * (l / (n : ℤ))) := by rw [he, hr']; ring
      linear_combination h1 - h6 - h7 + (p + q) * (-h3)
    refine ⟨(i.toNat, j.toNat), ⟨Nat.zero_le _, ?_, Nat.zero_le _, ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · have hi2 : ((i.toNat : ℕ) : ZMod r) = (i : ZMod r) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hi0]
      have hj2 : ((j.toNat : ℕ) : ZMod r) = (j : ZMod r) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0]
      simp only [f, hi2, hj2]
      have := congrArg (Int.cast : ℤ → ZMod r) h5
      rw [this]
      push_cast
      rw [ZMod.natCast_self]
      ring
  have inj : Set.InjOn (f p q (0 : ZMod r)) (rect 0 n 0 d) := by
    have e : rect 0 n 0 d = ((Finset.range n ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set _) := by
      ext ⟨x, y⟩; simp [rect]
    rw [e] at sur ⊢
    apply Finset.injOn_of_card_image_eq
    have : Finset.image (f p q (0 : ZMod r)) (Finset.range n ×ˢ Finset.range d) = Finset.univ := by
      apply Finset.coe_injective
      rw [Finset.coe_image, sur, Finset.coe_univ]
    rw [this, Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range,
      Finset.card_range, hr]
  rw [← sur]
  exact block p q 0 n d hn hd 0 0 inj

/-! ### Case `d = 1` -/

/-- `c` full rows of length `u` and one more row of length `t`. -/
def rows (u c t : ℕ) : Set (ℕ × ℕ) := {x | x.1 < u ∧ (x.2 < c ∨ (x.2 = c ∧ x.1 < t))}

theorem rows_bij {u c t : ℕ} (htu : t ≤ u) :
    Set.BijOn (fun x : ℕ × ℕ => x.1 + x.2 * u) (rows u c t) {k | k < c * u + t} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨h1, h2 | ⟨h2, h3⟩⟩
    · simp only [Set.mem_ofPred_eq] at *
      have := Nat.mul_le_mul_right u (show j + 1 ≤ c from h2)
      rw [Nat.succ_mul] at this
      omega
    · simp only [Set.mem_ofPred_eq] at *
      subst h2; omega
  · rintro ⟨i, j⟩ ⟨h1, -⟩ ⟨i', j'⟩ ⟨h1', -⟩ h
    simp only at *
    have e1 := congrArg (· % u) h
    have e2 := congrArg (· / u) h
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at e1
    simp only [Nat.add_mul_div_right _ _ (show 0 < u by omega), Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt h1', Nat.zero_add] at e2
    rw [e1, e2]
  · intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · omega
      · exact h
    have e := Nat.mod_add_div' k u
    have lt := Nat.mod_lt k hu
    refine ⟨(k % u, k / u), ⟨lt, ?_⟩, e⟩
    simp only
    by_cases h : k / u < c
    · exact Or.inl h
    · right
      have h1 := Nat.mul_le_mul_right u (show c ≤ k / u by omega)
      have h2 : k / u = c := by
        by_contra h3
        have := Nat.mul_le_mul_right u (show c + 1 ≤ k / u by omega)
        rw [Nat.succ_mul] at this
        omega
      rw [h2] at e
      exact ⟨h2, by omega⟩

/-- If `f a` on `Q` is `g` followed by multiplication with a unit, and `g` is a bijection from `Q`
to `0, …, r-1`, then a tiling for `Q` is a tiling for everything. -/
theorem good_of_bij {p q : ℤ} {a w : ZMod r} (hw : IsUnit w) {Q : Set (ℕ × ℕ)} (g : ℕ × ℕ → ℕ)
    (hg : Set.BijOn g Q {k | k < r}) (hf : ∀ x ∈ Q, f p q a x = g x * w) (h : GoodAt p q a Q) :
    Good p q (Set.univ : Set (ZMod r)) := by
  have inj : Set.InjOn (f p q a) Q := by
    intro x hx y hy e
    rw [hf x hx, hf y hy] at e
    exact hg.injOn hx hy (mul_inj hw (hg.mapsTo hx) (hg.mapsTo hy) e)
  have sur : f p q a '' Q = Set.univ := by
    rw [← run_univ hw]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g y, Nat.zero_le _, by simpa using hg.mapsTo hy, hf y hy⟩
    · rintro ⟨k, -, hk, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hg.surjOn (show k ∈ {k | k < r} by simpa using hk)
      exact ⟨y, hy, hf y hy⟩
  rw [← sur]
  exact h inj

/-- Rows moved by `u`. -/
theorem good_rows {p q : ℤ} (hs : IsUnit ((p : ZMod r) + (q : ZMod r))) {u c t : ℕ}
    (hp : (p : ZMod r) = u * ((p : ZMod r) + (q : ZMod r))) (hr : r = c * u + t) (htu : t ≤ u)
    (h : GoodAt p q (0 : ZMod r) (rows u c t)) : Good p q (Set.univ : Set (ZMod r)) := by
  refine good_of_bij hs _ (hr ▸ rows_bij htu) ?_ h
  rintro ⟨i, j⟩ -
  simp only [f]; push_cast
  linear_combination (j : ZMod r) * hp

/-- The rows read from the last one: row 0 has length `t`, rows `1, …, c` have length `v`. -/
def rows' (v c t : ℕ) : Set (ℕ × ℕ) := {x | x.1 < v ∧ x.2 ≤ c ∧ (0 < x.2 ∨ x.1 < t)}

theorem good_rows' {p q : ℤ} (hs : IsUnit ((p : ZMod r) + (q : ZMod r))) {v c t : ℕ}
    (hq : (q : ZMod r) = -(v * ((p : ZMod r) + (q : ZMod r)))) (hr : r = c * v + t) (htv : t ≤ v)
    (h : ∀ a : ZMod r, GoodAt q p a (rows' v c t)) : Good p q (Set.univ : Set (ZMod r)) := by
  have flip : Set.BijOn (fun x : ℕ × ℕ => (x.1, c - x.2)) (rows' v c t) (rows v c t) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ h
      simp only [rows, rows', Set.mem_ofPred_eq] at *; omega
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' e
      simp only [rows', Set.mem_ofPred_eq, Prod.mk.injEq] at *; omega
    · rintro ⟨i, j⟩ h
      simp only [rows, rows', Set.mem_ofPred_eq] at *
      exact ⟨(i, c - j), ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩,
        by simp only [Prod.mk.injEq, true_and]; omega⟩
  refine (good_of_bij (r := r) (a := (c : ZMod r) * v * ((p : ZMod r) + (q : ZMod r))) hs _ (hr ▸ (rows_bij htv).comp flip) ?_
    (h _)).swap
  rintro ⟨i, j⟩ hx
  simp only [rows', Set.mem_ofPred_eq] at hx
  simp only [f, Function.comp]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx.2.1]
  linear_combination (j : ZMod r) * hq

/-- The case `u = 3`: intervals of 4, 6 and 9 numbers. -/
theorem good_three {p q : ℤ} (hs : IsUnit ((p : ZMod r) + (q : ZMod r)))
    (hp : (p : ZMod r) = 3 * ((p : ZMod r) + (q : ZMod r))) (h6 : 6 ≤ r) (h7 : r ≠ 7) (h11 : r ≠ 11) :
    Good p q (Set.univ : Set (ZMod r)) := by
  have hq : (q : ZMod r) = -2 * ((p : ZMod r) + (q : ZMod r)) := by linear_combination -hp
  have ne : ∀ {k l : ℕ}, k < r → l < r → k ≠ l →
    (k : ZMod r) * ((p : ZMod r) + (q : ZMod r)) ≠ l * ((p : ZMod r) + (q : ZMod r)) := fun hk hl h => mul_ne hs hk hl h
  -- 3-chains `z, z+3, z+1` and `z, z-2, z+1`
  have c1 : ∀ z, z + 4 ≤ r → Good p q ({((z : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
      ((z + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((z + 1 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} : Set (ZMod r)) := by
    intro z hz
    refine chain3 _ _ _ ?_ ?_ (ne ?_ ?_ ?_) (ne ?_ ?_ ?_) (ne ?_ ?_ ?_)
    any_goals omega
    · push_cast; linear_combination -hp
    · push_cast; linear_combination -hq
  have c2 : ∀ z, z + 4 ≤ r → Good p q ({((z + 2 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
      ((z : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((z + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} : Set (ZMod r)) := by
    intro z hz
    refine (chain3 _ _ _ ?_ ?_ (ne ?_ ?_ ?_) (ne ?_ ?_ ?_) (ne ?_ ?_ ?_)).swap
    any_goals omega
    · push_cast; linear_combination -hq
    · push_cast; linear_combination -hp
  have i4 : ∀ z, z + 4 ≤ r → Good p q (run ((p : ZMod r) + (q : ZMod r)) z 4) := by
    intro z hz
    have e : run ((p : ZMod r) + (q : ZMod r)) z 4 = {((z + 2 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
        ((z : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((z + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
        ((z + 1 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} := by
      rw [run_four]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e]
    refine (chain4 _ _ _ _ ?_ ?_ ?_ (ne ?_ ?_ ?_) (ne ?_ ?_ ?_) (ne ?_ ?_ ?_) (ne ?_ ?_ ?_)
      (ne ?_ ?_ ?_) (ne ?_ ?_ ?_)).swap
    any_goals omega
    · push_cast; linear_combination -hq
    · push_cast; linear_combination -hp
    · push_cast; linear_combination -hq
  have i6 : ∀ z, z + 6 ≤ r → Good p q (run ((p : ZMod r) + (q : ZMod r)) z 6) := by
    intro z hz
    have e : run ((p : ZMod r) + (q : ZMod r)) z 6 = {((z : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
        ((z + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((z + 1 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} ∪
        {((z + 2 + 2 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
        ((z + 2 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((z + 2 + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} := by
      rw [show (6 : ℕ) = 3 + 3 from rfl]
      ext x
      simp only [run, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨k, a, b, c⟩
        obtain rfl | rfl | rfl | rfl | rfl | rfl : k = z ∨ k = z + 1 ∨ k = z + 2 ∨ k = z + 3 ∨
          k = z + 2 + 2 ∨ k = z + 2 + 3 := by omega
        all_goals simp [c]
      · rintro ((c | c | c) | (c | c | c))
        all_goals exact ⟨_, by omega, by omega, c⟩
    rw [e]
    apply (c1 z (by omega)).union (c2 (z + 2) (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl) (h | h | h)
    all_goals exact ne (by omega) (by omega) (by omega) h
  have i9 : 9 ≤ r → Good p q (run ((p : ZMod r) + (q : ZMod r)) 0 9) := by
    intro hr
    let y : Fin 6 → ℕ := ![0, 3, 6, 1, 4, 2]
    have hy : ∀ c, y c < r := by intro c; fin_cases c <;> simp [y] <;> omega
    have hy' : ∀ c c', y c = y c' → c = c' := by decide
    have e : run ((p : ZMod r) + (q : ZMod r)) 0 9 = Set.range (fun c => (y c : ZMod r) * ((p : ZMod r) + (q : ZMod r))) ∪
        {((5 + 2 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)),
        ((5 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r)), ((5 + 3 : ℕ) : ZMod r) * ((p : ZMod r) + (q : ZMod r))} := by
      ext x
      simp only [run, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_range]
      constructor
      · rintro ⟨k, a, b, c⟩
        have b' : k < 9 := by omega
        have : (∃ i, y i = k) ∨ k = 5 + 2 ∨ k = 5 ∨ k = 5 + 3 := by
          clear c a b; revert k; decide
        rcases this with ⟨i, rfl⟩ | rfl | rfl | rfl
        · exact Or.inl ⟨i, c.symm⟩
        · exact Or.inr (Or.inl c)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr c))
      · rintro (⟨i, c⟩ | c | c | c)
        · exact ⟨y i, by omega, (by decide : ∀ i, y i < 0 + 9) i, c.symm⟩
        all_goals exact ⟨_, by omega, by omega, c⟩
    rw [e]
    refine (triangle _ (fun c c' h => hy' _ _ (mul_inj hs (hy c) (hy c') h)) ?_ ?_ ?_ ?_ ?_).union
      (c2 5 (by omega)) ?_
    · simp [y]; linear_combination -hp
    · simp [y]; linear_combination -hp
    · simp [y]; linear_combination -hq
    · simp [y]; linear_combination -hq
    · simp [y]; linear_combination -hq
    · have : ∀ i, y i ≠ 5 + 2 ∧ y i ≠ 5 ∧ y i ≠ 5 + 3 := by decide
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      rintro x ⟨i, rfl⟩ (h | h | h)
      · exact ne (hy i) (by omega) (this i).1 h
      · exact ne (hy i) (by omega) (this i).2.1 h
      · exact ne (hy i) (by omega) (this i).2.2 h
  -- all even lengths from 4 on
  have even : ∀ m z, 2 ≤ m → z + 2 * m ≤ r → Good p q (run ((p : ZMod r) + (q : ZMod r)) z (2 * m)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z hm hz
      obtain rfl | rfl | h : m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
      · exact i4 z hz
      · exact i6 z hz
      · obtain ⟨n, rfl⟩ : ∃ n, m = 2 + n := ⟨m - 2, by omega⟩
        rw [mul_add] at hz ⊢
        exact run_add hs hz (i4 z (by omega)) (ih n (by omega) _ (by omega) (by omega))
  rw [← run_univ hs]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' r
  · have := even m 0 (by omega) (by omega)
    rwa [← hm] at this
  · by_cases h9 : r = 9
    · have := i9 (by omega)
      rwa [show run ((p : ZMod r) + (q : ZMod r)) 0 9 = run ((p : ZMod r) + (q : ZMod r)) 0 r by rw [h9]] at this
    · have e : r = 9 + 2 * (m - 4) := by omega
      have := run_add (z := 0) hs (by omega) (i9 (by omega)) (even (m - 4) (0 + 9) (by omega) (by omega))
      rwa [← e] at this

/-- The main case with `p ≡ u (p + q)`, `2 ≤ u ≤ r / 2`. -/
theorem good_unit {p q : ℤ} (hs : IsUnit ((p : ZMod r) + (q : ZMod r))) {u : ℕ}
    (hp : (p : ZMod r) = u * ((p : ZMod r) + (q : ZMod r))) (h2 : 2 ≤ u) (hu : 2 * u ≤ r)
    (h5 : r ≠ 5) (h7 : r ≠ 7) (h11 : r ≠ 11) : Good p q (Set.univ : Set (ZMod r)) := by
  by_cases u3 : u = 3
  · subst u3
    exact good_three hs (by exact_mod_cast hp) (by omega) h7 h11
  obtain ⟨c, t, hr, ht⟩ : ∃ c t, r = c * u + t ∧ t < u :=
    ⟨r / u, r % u, (Nat.div_add_mod' r u).symm, Nat.mod_lt _ (by omega)⟩
  have hc : 2 ≤ c := by
    by_contra h
    have := Nat.mul_le_mul_right u (show c ≤ 1 by omega)
    omega
  have hr0 : (c : ZMod r) * u + t = 0 := by
    have := congrArg (Nat.cast : ℕ → ZMod r) hr
    rw [ZMod.natCast_self] at this
    push_cast at this
    exact this.symm
  -- for the shift `v = u - 1`
  have hq : (q : ZMod r) = -((u - 1 : ℕ) * ((p : ZMod r) + (q : ZMod r))) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -hp
  by_cases A : t = 0 ∨ (2 ≤ t ∧ t + 2 ≤ u)
  · -- first case
    apply good_rows hs hp hr ht.le
    rcases A with rfl | ⟨A, B⟩
    · have : rows u c 0 = rect 0 u 0 c := by
        ext ⟨i, j⟩; simp only [rows, rect, Set.mem_ofPred_eq]; omega
      rw [this]; exact block _ _ _ _ _ h2 hc _ _
    · have : rows u c t = rect 0 t 0 (c + 1) ∪ rect t (u - t) 0 c := by
        ext ⟨i, j⟩; simp only [rows, rect, Set.mem_ofPred_eq, Set.mem_union]; omega
      rw [this]
      refine (block _ _ _ _ _ A (by omega) _ _).union (block _ _ _ _ _ (by omega) hc _ _) ?_
      rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq]; omega
  by_cases B : t = 1
  · subst B
    by_cases C : 3 ≤ c
    · -- second case
      apply good_rows hs hp hr ht.le
      have chain : GoodAt p q (0 : ZMod r) {(u - 2, 0), (0, c), (u - 1, 0)} := by
        refine goodAt3' _ _ _ ?_ ?_ ?_ ?_ ?_
        · simp only [f]
          rw [Nat.cast_sub h2]
          push_cast at hr0 ⊢
          linear_combination ((c : ZMod r) + 1) * hp + ((p : ZMod r) + (q : ZMod r)) * hr0
        · simp only [f]
          rw [Nat.cast_sub (show 1 ≤ u by omega)]
          push_cast at hr0 ⊢
          linear_combination (-(c : ZMod r) - 1) * hp - ((p : ZMod r) + (q : ZMod r)) * hr0
        all_goals simp only [ne_eq, Prod.mk.injEq]; omega
      by_cases D : u = 2
      · subst D
        have : rows 2 c 1 = {(2 - 2, 0), (0, c), (2 - 1, 0)} ∪ rect 0 2 1 (c - 1) := by
          ext ⟨i, j⟩; simp only [rows, rect, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]; omega
        rw [this]
        refine chain.union (block _ _ _ _ _ le_rfl (by omega) _ _) ?_
        rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]; omega
      · have : rows u c 1 = {(u - 2, 0), (0, c), (u - 1, 0)} ∪
            (rect 0 (u - 2) 0 c ∪ rect (u - 2) 2 1 (c - 1)) := by
          ext ⟨i, j⟩; simp only [rows, rect, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]; omega
        rw [this]
        refine chain.union ((block _ _ _ _ _ (by omega) hc _ _).union
          (block _ _ _ _ _ le_rfl (by omega) _ _) ?_) ?_
        · rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq]; omega
        · rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]; omega
    · -- third case, `r = 2 u + 1 = 2 v + 3`
      obtain rfl : c = 2 := by omega
      apply good_rows' hs hq (c := 2) (t := 3) (by omega) (by omega)
      intro a
      by_cases D : u = 4
      · have : rows' (u - 1) 2 3 = rect 0 3 0 3 := by
          ext ⟨i, j⟩; simp only [rows', rect, Set.mem_ofPred_eq]; omega
        rw [this]; exact block _ _ _ _ _ (by omega) (by omega) _ _
      · have : rows' (u - 1) 2 3 = rect 0 3 0 3 ∪ rect 3 (u - 1 - 3) 1 2 := by
          ext ⟨i, j⟩; simp only [rows', rect, Set.mem_ofPred_eq, Set.mem_union]; omega
        rw [this]
        refine (block _ _ _ _ _ (by omega) (by omega) _ _).union
          (block _ _ _ _ _ (by omega) (by omega) _ _) ?_
        rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq]; omega
  · -- fourth case, `t = u - 1`
    obtain rfl : t = u - 1 := by omega
    by_cases C : 3 ≤ c
    · apply good_rows hs hp hr ht.le
      have : rows u c (u - 1) = {(u - 2, c - 1), (u - 2, c), (u - 1, c - 1)} ∪
          (rect 0 (u - 2) 0 (c + 1) ∪ rect (u - 2) 2 0 (c - 1)) := by
        ext ⟨i, j⟩; simp only [rows, rect, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.mk.injEq]; omega
      rw [this]
      refine (goodAt3 _ _ _ ?_ ?_ ?_ ?_ ?_).union ((block _ _ _ _ _ (by omega) (by omega) _ _).union
        (block _ _ _ _ _ le_rfl (by omega) _ _) ?_) ?_
      · simp only [f]
        rw [Nat.cast_sub (show 1 ≤ c by omega)]; push_cast; ring
      · simp only [f]
        rw [Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_sub (show 1 ≤ u by omega),
          Nat.cast_sub h2]; push_cast; ring
      any_goals (simp only [ne_eq, Prod.mk.injEq]; omega)
      · rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq]; omega
      · rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.mk.injEq]; omega
    · obtain rfl : c = 2 := by omega
      apply good_rows' hs hq (c := 3) (t := 2) (by omega) (by omega)
      intro a
      have : rows' (u - 1) 3 2 = rect 0 2 0 4 ∪ rect 2 (u - 1 - 2) 1 3 := by
        ext ⟨i, j⟩; simp only [rows', rect, Set.mem_ofPred_eq, Set.mem_union]; omega
      rw [this]
      refine (block _ _ _ _ _ (by omega) (by omega) _ _).union
        (block _ _ _ _ _ (by omega) (by omega) _ _) ?_
      rintro ⟨i, j⟩; simp only [rect, Set.mem_ofPred_eq]; omega

/-- Section 4: all `p < q < r` without common factor, with `r ≠ p + q` and `r` not 5, 7, 11. -/
theorem good_main {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hs : p + q ≠ r)
    (hg : Nat.gcd (Nat.gcd p q) r = 1) (h5 : r ≠ 5) (h7 : r ≠ 7) (h11 : r ≠ 11) :
    Good p q (Set.univ : Set (ZMod r)) := by
  have hsr : ¬ r ∣ p + q := by
    rintro ⟨k, hk⟩
    have : k < 2 := by by_contra h; have := Nat.mul_le_mul_left r (show 2 ≤ k by omega); omega
    interval_cases k <;> omega
  obtain ⟨n, hn⟩ : Nat.gcd (p + q) r ∣ r := Nat.gcd_dvd_right _ _
  set d := Nat.gcd (p + q) r with hd
  have d0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases d1 : d = 1
  · -- `p + q` is invertible
    have hs' : IsUnit (((p : ℤ) : ZMod r) + ((q : ℤ) : ZMod r)) := by
      have := (ZMod.isUnit_iff_coprime (p + q) r).2 d1
      simpa using this
    obtain ⟨w, hw⟩ := hs'
    have key : ∀ x : ZMod r, x = ((x * (w⁻¹ : (ZMod r)ˣ)).val : ZMod r) * w := by
      intro x; rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
    set u := (((p : ℤ) : ZMod r) * (w⁻¹ : (ZMod r)ˣ)).val with hu
    have hpu : ((p : ℤ) : ZMod r) = u * w := key _
    have ur : u < r := ZMod.val_lt _
    have small : ∀ k, 0 < k → k < r → (k : ZMod r) ≠ 0 := fun k h0 h1 h => by
      have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff k r).1 h); omega
    have u0 : u ≠ 0 := by
      intro h; rw [h] at hpu; simp at hpu; exact small p hp (by omega) hpu
    have u1 : u ≠ 1 := by
      intro h; rw [h, hw] at hpu; simp at hpu; exact small q (by omega) hqr hpu
    have hs'' : IsUnit (((p : ℤ) : ZMod r) + ((q : ℤ) : ZMod r)) := ⟨w, hw⟩
    by_cases h2 : 2 * u ≤ r
    · exact good_unit hs'' (by rw [← hw]; exact hpu) (by omega) h2 h5 h7 h11
    · have hne : 2 * u ≠ r + 1 := by
        intro h
        have e := congrArg (Nat.cast : ℕ → ZMod r) h
        push_cast at e
        rw [ZMod.natCast_self] at e
        have : ((p : ℕ) : ZMod r) = q := by
          push_cast at hpu hw
          linear_combination (2 : ZMod r) * hpu + (w : ZMod r) * e + hw
        have := (ZMod.natCast_eq_natCast_iff' p q r).1 this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hqr] at this
        omega
      apply Good.swap
      refine good_unit (u := r + 1 - u) (by rw [add_comm]; exact hs'') ?_ (by omega) (by omega)
        h5 h7 h11
      rw [Nat.cast_sub (by omega)]
      push_cast at hpu hw ⊢
      rw [ZMod.natCast_self]
      rw [add_comm (q : ZMod r), ← hw]
      linear_combination -hpu - hw
  · have hn1 : n ≠ 1 := by
      rintro rfl
      rw [mul_one] at hn
      exact hsr (hn ▸ Nat.gcd_dvd_left (p + q) r)
    have hn0 : n ≠ 0 := by rintro rfl; omega
    refine good_common (n := n) (d := d) (by rw [mul_comm]; exact hn) (by omega) (by omega) ?_ ?_
    · rw [hd]; exact_mod_cast Int.gcd_natCast_natCast (p + q) r
    · rw [Nat.isCoprime_iff_coprime]
      apply Nat.eq_one_of_dvd_one
      rw [← hg]
      have e1 := Nat.gcd_dvd_left p d
      have e2 := (Nat.gcd_dvd_right p d)
      have e3 : Nat.gcd p d ∣ p + q := e2.trans (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd (Nat.dvd_gcd e1 ((Nat.dvd_add_right e1).1 e3))
        (e2.trans (Nat.gcd_dvd_right _ _))

end ThreeGaps
