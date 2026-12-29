import ThreeGaps.Columns

/-!
# Two different gaps (Section 6 of `PROOF.md`)

`k` gaps `p` and `l` gaps `q`. Lemma 3 says that `m` columns, infinite in both
directions, with `k + 1 ≤ m ≤ k + l + 1`, can be tiled with lattice paths of `k` steps to the right
and `l` steps up.

A step in a path always goes from a cell `(x, h)` to a cell with `x + h` one larger. So we think of
`t = x + h` as time and of a path as a particle: it lives for `k + l + 1` moments and in each step
stays in its column or moves one column to the right. At every moment every column holds exactly
one particle.
-/

set_option linter.unusedSectionVars false

namespace ThreeGaps

/-- Particle `j` is born at the moment `β j`, lives `n` moments, is in column `X j t` at the moment
`t` and moves `k` columns to the right in its life. The `m` columns are always all occupied. -/
def Strip (k n m : ℕ) (X : ℤ → ℤ → ℤ) (β : ℤ → ℤ) : Prop :=
  (∀ j t, β j ≤ t → t + 1 < β j + n → X j (t + 1) = X j t ∨ X j (t + 1) = X j t + 1) ∧
  (∀ j, X j (β j + n - 1) = X j (β j) + k) ∧
  (∀ j t, β j ≤ t → t < β j + n → 0 ≤ X j t ∧ X j t < m) ∧
  ∀ t x : ℤ, 0 ≤ x → x < m → ∃! j, β j ≤ t ∧ t < β j + n ∧ X j t = x

/-- The hooks: with `i = j mod (e + 1)`, path `j` goes `e - i` up, `k` to the right and `i` up.
These are the hooks of Kupavskii and Popova, arXiv 2304.05082, proof of Lemma 8, Figure 1. -/
def hook (k e : ℕ) (j t : ℤ) : ℤ :=
  j % (e + 1) + max (0 : ℤ) (min (k : ℤ) (t - j - (e - j % (e + 1))))

/-- The case `m = n`: `e + 1` hooks fill a rectangle with `k + e + 1` columns and `e + 1` rows. -/
theorem strip_hook (k e : ℕ) : Strip k (k + e + 1) (k + e + 1) (hook k e) id := by
  have E0 : (0 : ℤ) < e + 1 := by omega
  have m0 : ∀ j : ℤ, 0 ≤ j % (e + 1) ∧ j % (e + 1) < e + 1 := fun j =>
    ⟨Int.emod_nonneg _ E0.ne', Int.emod_lt_of_pos _ E0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j t h1 h2
    have := m0 j
    simp only [hook, id] at *; push_cast at *; omega
  · intro j
    have := m0 j
    simp only [hook, id] at *; push_cast at *; omega
  · intro j t h1 h2
    have := m0 j
    simp only [hook, id] at *; push_cast at *; omega
  · intro t x hx0 hx1
    push_cast at hx1
    -- the rectangle and the row in it
    have hy := m0 (t - x)
    have hd := Int.emod_add_mul_ediv (t - x) (e + 1)
    set y := (t - x) % (e + 1) with hy'
    set c := (t - x) / (e + 1) with hc
    have key : ∀ i : ℤ, 0 ≤ i → i < e + 1 → ((e + 1) * c + i) % (e + 1) = i := by
      intro i h0 h1
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
    obtain ⟨i, hi0, hi1, hi⟩ : ∃ i : ℤ, 0 ≤ i ∧ i < e + 1 ∧
        ((x < e - y ∧ i = x) ∨ (e - y ≤ x ∧ x ≤ e - y + k ∧ i = e - y) ∨
          (e - y + k < x ∧ i = x - k)) := by
      by_cases h1 : x < e - y
      · exact ⟨x, by omega, by omega, Or.inl ⟨h1, rfl⟩⟩
      · by_cases h2 : x ≤ e - y + k
        · exact ⟨e - y, by omega, by omega, Or.inr (Or.inl ⟨by omega, h2, rfl⟩)⟩
        · exact ⟨x - k, by omega, by omega, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
    refine ⟨(e + 1) * c + i, ?_, ?_⟩
    · simp only [hook, id, key i hi0 hi1]
      set C := ((e : ℤ) + 1) * c
      push_cast
      omega
    · rintro j ⟨h1, h2, h3⟩
      have hj := m0 j
      have hjd := Int.emod_add_mul_ediv j (e + 1)
      simp only [hook, id] at h1 h2 h3
      push_cast at h2
      set i' := j % ((e : ℤ) + 1)
      -- the same rectangle
      have hc' : c = j / (e + 1) := by
        have e1 : t - x = (t - x - (e + 1) * (j / (e + 1))) + (e + 1) * (j / (e + 1)) := by ring
        rw [hc, e1, Int.add_mul_ediv_left _ _ E0.ne', Int.ediv_eq_zero_of_lt, zero_add]
        · set C := ((e : ℤ) + 1) * (j / (e + 1)); omega
        · set C := ((e : ℤ) + 1) * (j / (e + 1)); omega
      rw [← hc'] at hjd
      set C := ((e : ℤ) + 1) * c
      omega

/-- After every `m` moments, `g` moments are inserted in which nothing moves. -/
theorem strip_wait {k m : ℕ} (hm : 0 < m) {X : ℤ → ℤ → ℤ} (h : Strip k m m X id) (g : ℕ) :
    ∃ X' β, Strip k (m + g) m X' β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have M0 : (0 : ℤ) < m := by omega
  have N0 : (0 : ℤ) < m + g := by omega
  -- new moment of the old moment `j`; old moment shown at the new moment `τ`
  let φ : ℤ → ℤ := fun j => (m + g) * (j / m) + j % m
  let ψ : ℤ → ℤ := fun τ => m * (τ / (m + g)) + min (τ % (m + g)) (m - 1)
  have gal : ∀ j τ, φ j ≤ τ ↔ j ≤ ψ τ := by
    intro j τ
    have a1 := Int.emod_add_mul_ediv j m
    have a2 := Int.emod_nonneg j M0.ne'
    have a3 := Int.emod_lt_of_pos j M0
    have b1 := Int.emod_add_mul_ediv τ (m + g)
    have b2 := Int.emod_nonneg τ N0.ne'
    have b3 := Int.emod_lt_of_pos τ N0
    simp only [φ, ψ]
    set a := j / m
    set c := τ / (m + g)
    rcases lt_trichotomy a c with h | h | h
    · have e1 := mul_le_mul_of_nonneg_left (show a + 1 ≤ c from h) M0.le
      have e2 := mul_le_mul_of_nonneg_left (show a + 1 ≤ c from h) N0.le
      rw [mul_add, mul_one] at e1 e2
      constructor <;> intro <;> omega
    · clear_value a c
      subst h
      constructor <;> intro <;> omega
    · have e1 := mul_le_mul_of_nonneg_left (show c + 1 ≤ a from h) M0.le
      have e2 := mul_le_mul_of_nonneg_left (show c + 1 ≤ a from h) N0.le
      rw [mul_add, mul_one] at e1 e2
      constructor <;> intro <;> omega
  have φm : ∀ j, φ (j + m) = φ j + (m + g) := by
    intro j
    simp only [φ]
    rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self M0.ne', Int.add_emod_right]; ring
  have φs : ∀ j, φ j < φ (j + 1) := by
    intro j
    by_contra hc
    have a1 := Int.emod_add_mul_ediv j m
    have b1 := Int.emod_add_mul_ediv (j + 1) m
    have a3 := Int.emod_lt_of_pos j M0
    have a2 := Int.emod_nonneg j M0.ne'
    have b2 := Int.emod_nonneg (j + 1) M0.ne'
    have hle : j / m ≤ (j + 1) / m := Int.ediv_le_ediv M0 (by omega)
    simp only [φ] at hc
    have e2 := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ g by omega)
    rw [add_mul, add_mul] at hc
    omega
  have alive : ∀ j τ, (φ j ≤ τ ∧ τ < φ j + ((m + g : ℕ) : ℤ)) ↔ (j ≤ ψ τ ∧ ψ τ < j + m) := by
    intro j τ
    have a := gal j τ
    have b := gal (j + m) τ
    rw [φm] at b
    push_cast
    omega
  have ψφ : ∀ j, ψ (φ j) = j := by
    intro j
    have a := gal j (φ j)
    have b := gal (j + 1) (φ j)
    have := φs j
    omega
  have step : ∀ τ, ψ (τ + 1) = ψ τ ∨ ψ (τ + 1) = ψ τ + 1 := by
    intro τ
    have a := gal (ψ τ) τ
    have b := gal (ψ τ) (τ + 1)
    have c := gal (ψ τ + 1) τ
    have d := gal (ψ τ + 1 + 1) (τ + 1)
    have := φs (ψ τ + 1)
    omega
  have last : ∀ j, ψ (φ j + ((m + g : ℕ) : ℤ) - 1) = j + m - 1 := by
    intro j
    have a := gal (j + m - 1) (φ j + ((m + g : ℕ) : ℤ) - 1)
    have b := gal (j + m) (φ j + ((m + g : ℕ) : ℤ) - 1)
    have c := φs (j + m - 1)
    rw [show j + m - 1 + 1 = j + m by ring] at c
    rw [φm] at b c
    push_cast at *
    omega
  refine ⟨fun j τ => X j (ψ τ), φ, ?_, ?_, ?_, ?_⟩
  · intro j τ a b
    have c := (alive j τ).1 ⟨a, by omega⟩
    have d := (alive j (τ + 1)).1 ⟨by omega, b⟩
    rcases step τ with e | e
    · left; simp only [e]
    · simp only [e] at d ⊢
      exact h1 j (ψ τ) c.1 d.2
  · intro j
    simp only [last, ψφ]
    exact h2 j
  · intro j τ a b
    have c := (alive j τ).1 ⟨a, b⟩
    exact h3 j _ c.1 c.2
  · intro τ x hx hx'
    obtain ⟨j, ⟨a, b, c⟩, u⟩ := h4 (ψ τ) x hx hx'
    have d := (alive j τ).2 ⟨a, b⟩
    refine ⟨j, ⟨d.1, d.2, c⟩, ?_⟩
    rintro j' ⟨a', b', c'⟩
    have d' := (alive j' τ).1 ⟨a', b'⟩
    exact u j' ⟨d'.1, d'.2, c'⟩

theorem strip {k l m : ℕ} (h1 : k + 1 ≤ m) (h2 : m ≤ k + l + 1) :
    ∃ X β, Strip k (k + l + 1) m X β := by
  obtain ⟨e, rfl⟩ : ∃ e, m = k + e + 1 := ⟨m - k - 1, by omega⟩
  have := strip_wait (by omega) (strip_hook k e) (l - e)
  rwa [show k + e + 1 + (l - e) = k + l + 1 by omega] at this

/-- The numbers on the path of a particle have the right gaps. -/
theorem path_points (p q a : ℤ) (s : ℤ → ℤ) : ∀ (n : ℕ) (t : ℤ),
    (∀ u, t ≤ u → u < t + n → s (u + 1) = s u ∨ s (u + 1) = s u + 1) →
    ∃ (k l : ℕ) (L : List ℤ), k + l = n ∧ s (t + n) = s t + k ∧
      (L : Multiset ℤ) = Multiset.replicate k p + Multiset.replicate l q ∧
      {y | ∃ u, t ≤ u ∧ u ≤ t + n ∧ y = a + s u * p + (u - s u) * q} =
        points (a + s t * p + (t - s t) * q) L := by
  intro n
  induction n with
  | zero =>
    intro t _
    refine ⟨0, 0, [], rfl, by simp, by simp, ?_⟩
    ext y
    simp only [points, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, h1, h2, rfl⟩
      obtain rfl : u = t := by push_cast at h2; omega
      rfl
    · rintro rfl; exact ⟨t, le_rfl, by push_cast; omega, rfl⟩
  | succ n ih =>
    intro t h
    obtain ⟨k, l, L, h1, h2, h3, h4⟩ := ih (t + 1) (fun u a b => h u (by omega) (by push_cast; omega))
    have h2' : s (t + (n + 1 : ℕ)) = s (t + 1) + k := by
      rw [← h2]; congr 1; push_cast; ring
    have cut : {y | ∃ u, t ≤ u ∧ u ≤ t + (n + 1 : ℕ) ∧ y = a + s u * p + (u - s u) * q} =
        insert (a + s t * p + (t - s t) * q)
          {y | ∃ u, t + 1 ≤ u ∧ u ≤ t + 1 + n ∧ y = a + s u * p + (u - s u) * q} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      push_cast
      constructor
      · rintro ⟨u, a, b, c⟩
        by_cases e : u = t
        · subst e; exact Or.inl c
        · exact Or.inr ⟨u, by omega, by omega, c⟩
      · rintro (c | ⟨u, a, b, c⟩)
        · exact ⟨t, le_rfl, by omega, c⟩
        · exact ⟨u, by omega, by omega, c⟩
    rw [cut, h4]
    rcases h t le_rfl (by push_cast; omega) with e | e
    · refine ⟨k, l + 1, q :: L, by omega, by rw [h2', e], ?_, ?_⟩
      · rw [← Multiset.cons_coe, h3, Multiset.replicate_succ, Multiset.add_cons]
      · simp only [points, e]
        congr 2; ring
    · refine ⟨k + 1, l, p :: L, by omega, by rw [h2', e]; push_cast; ring, ?_, ?_⟩
      · rw [← Multiset.cons_coe, h3, Multiset.replicate_succ, Multiset.cons_add]
      · simp only [points, e]
        congr 2; ring

/-- `k` gaps `p` and `l` gaps `q` -/
def twoGaps (k l : ℕ) (p q : ℤ) : Multiset ℤ := Multiset.replicate k p + Multiset.replicate l q

variable {q : ℕ} [NeZero q]

/-- The columns `z p, (z + 1) p, …` modulo `q`, between `k + 1` and `k + l + 1` of them. -/
theorem tiling_run {k l m : ℕ} (h1 : k + 1 ≤ m) (h2 : m ≤ k + l + 1) {p : ℤ}
    (hp : IsUnit (p : ZMod q)) (z : ℕ) (hz : z + m ≤ q) :
    Tiling (twoGaps k l p q) 0 {y | (y : ZMod q) ∈ run (p : ZMod q) z m} := by
  obtain ⟨X, β, s1, s2, s3, s4⟩ := strip h1 h2
  have q0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let T : ℤ → Set ℤ := fun j => {y | ∃ u, β j ≤ u ∧ u ≤ β j + (k + l : ℕ) ∧
    y = z * p + X j u * p + (u - X j u) * q}
  -- the column of a point
  have col : ∀ j u, β j ≤ u → u ≤ β j + (k + l : ℕ) → ∃ x : ℕ, x < m ∧ X j u = x := by
    intro j u a b
    have := s3 j u a (by push_cast at *; omega)
    exact ⟨(X j u).toNat, by omega, by omega⟩
  refine ⟨Set.range T, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k', l', L, e1, e2, e3, e4⟩ := path_points p q (z * p) (X j) (k + l) (β j)
        (fun u a b => s1 j u a (by push_cast at *; omega))
      have := s2 j
      rw [show β j + ((k + l + 1 : ℕ) : ℤ) - 1 = β j + ((k + l : ℕ) : ℤ) by push_cast; ring] at this
      obtain rfl : k' = k := by omega
      obtain rfl : l' = l := by omega
      exact ⟨_, L, e3, e4⟩
    · rintro y ⟨u, a, b, rfl⟩
      obtain ⟨x, hx, e⟩ := col j u a b
      refine ⟨z + x, by omega, by omega, ?_⟩
      rw [e]; push_cast; rw [ZMod.natCast_self]; ring
    · exact ⟨j, by simp⟩
  · rintro y ⟨x, a, b, c⟩
    obtain ⟨h, hh⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x * p) y q).1 (by rw [c]; push_cast; rfl)
    obtain ⟨j, ⟨j1, j2, j3⟩, ju⟩ := s4 (h + (x - z)) (x - z) (by omega) (by omega)
    refine ⟨T j, ⟨⟨j, rfl⟩, ⟨h + (x - z), j1, by push_cast at *; omega, ?_⟩⟩, ?_⟩
    · rw [j3]; linear_combination hh
    · rintro _ ⟨⟨j', rfl⟩, ⟨u, u1, u2, u3⟩⟩
      obtain ⟨x', hx', e⟩ := col j' u u1 u2
      have e1 : ((x : ℕ) : ZMod q) * p = ((z + x' : ℕ) : ZMod q) * p := by
        rw [← c, u3, e]; push_cast; rw [ZMod.natCast_self]; ring
      have e2 := mul_inj hp (by omega) (by omega) e1
      have e3 : u = h + (x - z) := by
        have e4 : (q : ℤ) * (u - x') = q * h := by
          rw [e] at u3
          have hx : (x : ℤ) = z + x' := by exact_mod_cast e2
          linear_combination hh - u3 + p * hx
        have := mul_left_cancel₀ q0 e4
        omega
      subst e3
      rw [ju j' ⟨u1, by push_cast at *; omega, by omega⟩]

/-- If `q` is a sum of `j` numbers between `k + 1` and `k + l + 1`, there is a tiling. -/
theorem tiling_sum {k l : ℕ} {p : ℤ} (hp : IsUnit (p : ZMod q)) (j : ℕ) (h1 : j * (k + 1) ≤ q)
    (h2 : q ≤ j * (k + l + 1)) : Tiling (twoGaps k l p q) 0 Set.univ := by
  have key : ∀ j n z : ℕ, 0 < j → j * (k + 1) ≤ n → n ≤ j * (k + l + 1) → z + n ≤ q →
      Tiling (twoGaps k l p q) 0 {y | (y : ZMod q) ∈ run (p : ZMod q) z n} := by
    intro j
    induction j with
    | zero => intro n z h; omega
    | succ j ih =>
      intro n z _ a b c
      rw [Nat.succ_mul] at a b
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact tiling_run (by omega) (by omega) hp z c
      · obtain ⟨m, n', rfl, m1, m2, m3, m4⟩ : ∃ m n', n = m + n' ∧ k + 1 ≤ m ∧ m ≤ k + l + 1 ∧
            j * (k + 1) ≤ n' ∧ n' ≤ j * (k + l + 1) := by
          have : j * (k + 1) ≤ j * (k + l + 1) := Nat.mul_le_mul_left j (by omega)
          by_cases h : n ≤ j * (k + 1) + (k + l + 1)
          · exact ⟨n - j * (k + 1), j * (k + 1), by omega, by omega, by omega, by omega, by omega⟩
          · exact ⟨k + l + 1, n - (k + l + 1), by omega, by omega, by omega, by omega, by omega⟩
        rw [run_split]
        exact (tiling_run m1 m2 hp z (by omega)).union (ih n' (z + m) hj m3 m4 (by omega))
          fun x hx => run_disjoint hp c x hx
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have j0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · omega
    · exact h
  have := key j q 0 j0 h1 h2 (by omega)
  rw [run_univ hp] at this
  simpa using this

theorem twoGaps_comm (k l : ℕ) (p q : ℤ) : twoGaps k l p q = twoGaps l k q p := add_comm _ _

/-- Both ways to use columns, for `p` and `q` without common factor. -/
theorem tiling_two {k l p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hg : Nat.Coprime p q)
    (h : (∃ j, j * (k + 1) ≤ q ∧ q ≤ j * (k + l + 1)) ∨
      ∃ j, j * (l + 1) ≤ p ∧ p ≤ j * (l + k + 1)) :
    Tiling (twoGaps k l p q) 0 Set.univ := by
  rcases h with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
  · have : NeZero q := ⟨hq.ne'⟩
    exact tiling_sum (by simpa using (ZMod.isUnit_iff_coprime p q).2 hg) j h1 h2
  · have : NeZero p := ⟨hp.ne'⟩
    rw [twoGaps_comm]
    exact tiling_sum (by simpa using (ZMod.isUnit_iff_coprime q p).2 hg.symm) j h1 h2

theorem exists_parts {k l q : ℕ} (hl : 0 < l) (h : (k + l - 1) / l * (k + 1) ≤ q) :
    ∃ j, j * (k + 1) ≤ q ∧ q ≤ j * (k + l + 1) := by
  refine ⟨q / (k + 1), Nat.div_mul_le_self _ _, ?_⟩
  have h1 : (k + l - 1) / l ≤ q / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).2 h
  have h2 : k ≤ (k + l - 1) / l * l := by
    have a := Nat.mod_add_div' (k + l - 1) l
    have b := Nat.mod_lt (k + l - 1) hl
    omega
  have h3 := Nat.mul_le_mul_right l h1
  have h4 := Nat.mod_add_div' q (k + 1)
  have h5 := Nat.mod_lt q (show 0 < k + 1 by omega)
  have h6 : q / (k + 1) * (k + l + 1) = q / (k + 1) * (k + 1) + q / (k + 1) * l := by ring
  omega

/-! ### The 56 lists of the corollary -/

/-- The gaps between neighbours in a list of points. -/
def diffs (x : ℕ) : List ℕ → List ℤ
  | [] => []
  | y :: l => ((y : ℤ) - x) :: diffs y l

theorem points_diffs (l : List ℕ) : ∀ x : ℕ, points x (diffs x l) = {y | ∃ a ∈ x :: l, y = (a : ℤ)} := by
  induction l with
  | nil => intro x; ext y; simp [points, diffs]
  | cons b l ih =>
    intro x; ext y
    simp only [points, diffs, add_sub_cancel, ih, Set.mem_insert_iff, Set.mem_ofPred_eq,
      List.mem_cons, exists_eq_or_imp]

/-- gaps, length of the interval, tiles -/
abbrev Entry2 := List ℕ × ℕ × List (List ℕ)

/-- The tilings of `two-lengths.json`, found by computer. -/
def twoLengths : List Entry2 := [
  ([1, 1], 3, [[0, 1, 2]]),
  ([1, 1, 1], 4, [[0, 1, 2, 3]]),
  ([1, 1, 2], 8, [[0, 1, 2, 4], [3, 5, 6, 7]]),
  ([1, 1, 5], 12, [[0, 1, 2, 7], [3, 8, 9, 10], [4, 5, 6, 11]]),
  ([1, 1, 1, 1], 5, [[0, 1, 2, 3, 4]]),
  ([1, 1, 1, 2], 10, [[0, 1, 2, 3, 5], [4, 6, 7, 8, 9]]),
  ([1, 1, 1, 3], 10, [[0, 1, 2, 5, 6], [3, 4, 7, 8, 9]]),
  ([1, 1, 1, 6], 15, [[0, 1, 2, 3, 9], [4, 10, 11, 12, 13], [5, 6, 7, 8, 14]]),
  ([1, 1, 1, 7], 20, [[0, 1, 2, 3, 10], [4, 11, 12, 13, 14], [5, 6, 7, 8, 15], [9, 16, 17, 18, 19]]),
  ([1, 1, 1, 11], 25, [[0, 1, 2, 3, 14], [4, 15, 16, 17, 18], [5, 6, 7, 8, 19], [9, 20, 21, 22, 23], [10, 11, 12, 13, 24]]),
  ([1, 1, 2, 2], 10, [[0, 1, 2, 4, 6], [3, 5, 7, 8, 9]]),
  ([1, 1, 1, 1, 1], 6, [[0, 1, 2, 3, 4, 5]]),
  ([1, 1, 1, 1, 2], 12, [[0, 1, 2, 3, 4, 6], [5, 7, 8, 9, 10, 11]]),
  ([1, 1, 1, 1, 3], 12, [[0, 1, 2, 3, 6, 7], [4, 5, 8, 9, 10, 11]]),
  ([1, 1, 1, 1, 4], 12, [[0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]]),
  ([1, 1, 1, 1, 7], 18, [[0, 1, 2, 3, 4, 11], [5, 12, 13, 14, 15, 16], [6, 7, 8, 9, 10, 17]]),
  ([1, 1, 1, 1, 8], 24, [[0, 1, 2, 3, 4, 12], [5, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 18], [11, 19, 20, 21, 22, 23]]),
  ([1, 1, 1, 1, 9], 24, [[0, 1, 2, 3, 12, 13], [4, 5, 14, 15, 16, 17], [6, 7, 8, 9, 18, 19], [10, 11, 20, 21, 22, 23]]),
  ([1, 1, 1, 1, 13], 30, [[0, 1, 2, 3, 4, 17], [5, 18, 19, 20, 21, 22], [6, 7, 8, 9, 10, 23], [11, 24, 25, 26, 27, 28], [12, 13, 14, 15, 16, 29]]),
  ([1, 1, 1, 1, 14], 36, [[0, 1, 2, 3, 4, 18], [5, 19, 20, 21, 22, 23], [6, 7, 8, 9, 10, 24], [11, 25, 26, 27, 28, 29], [12, 13, 14, 15, 16, 30], [17, 31, 32, 33, 34, 35]]),
  ([1, 1, 1, 1, 19], 42, [[0, 1, 2, 3, 4, 23], [5, 24, 25, 26, 27, 28], [6, 7, 8, 9, 10, 29], [11, 30, 31, 32, 33, 34], [12, 13, 14, 15, 16, 35], [17, 36, 37, 38, 39, 40], [18, 19, 20, 21, 22, 41]]),
  ([1, 1, 1, 2, 2], 12, [[0, 1, 2, 3, 5, 7], [4, 6, 8, 9, 10, 11]]),
  ([1, 1, 1, 3, 3], 12, [[0, 1, 4, 5, 8, 9], [2, 3, 6, 7, 10, 11]]),
  ([1, 1, 1, 7, 7], 24, [[0, 1, 2, 3, 10, 17], [4, 11, 18, 19, 20, 21], [5, 12, 13, 14, 15, 22], [6, 7, 8, 9, 16, 23]]),
  ([1, 1, 2, 2, 2], 12, [[0, 1, 2, 4, 6, 8], [3, 5, 7, 9, 10, 11]]),
  ([2, 2, 2, 3, 3], 36, [[0, 2, 4, 6, 9, 12], [1, 3, 5, 7, 10, 13], [8, 11, 14, 16, 18, 20], [15, 17, 19, 21, 24, 27], [22, 25, 28, 30, 32, 34], [23, 26, 29, 31, 33, 35]]),
  ([2, 2, 2, 7, 7], 24, [[0, 7, 9, 11, 18, 20], [1, 8, 10, 17, 19, 21], [2, 4, 6, 13, 15, 22], [3, 5, 12, 14, 16, 23]]),
  ([1, 1, 1, 1, 1, 1], 7, [[0, 1, 2, 3, 4, 5, 6]]),
  ([1, 1, 1, 1, 2, 2], 14, [[0, 1, 2, 3, 4, 6, 8], [5, 7, 9, 10, 11, 12, 13]]),
  ([1, 1, 1, 1, 3, 3], 14, [[0, 1, 2, 5, 6, 9, 10], [3, 4, 7, 8, 11, 12, 13]]),
  ([1, 1, 1, 1, 4, 4], 14, [[0, 4, 5, 6, 10, 11, 12], [1, 2, 3, 7, 8, 9, 13]]),
  ([1, 1, 1, 1, 8, 8], 28, [[0, 1, 2, 3, 4, 12, 20], [5, 13, 21, 22, 23, 24, 25], [6, 14, 15, 16, 17, 18, 26], [7, 8, 9, 10, 11, 19, 27]]),
  ([1, 1, 1, 1, 9, 9], 35, [[0, 1, 2, 3, 4, 13, 22], [5, 14, 23, 24, 25, 26, 27], [6, 15, 16, 17, 18, 19, 28], [7, 8, 9, 10, 11, 20, 29], [12, 21, 30, 31, 32, 33, 34]]),
  ([1, 1, 1, 2, 2, 2], 14, [[0, 1, 2, 3, 5, 7, 9], [4, 6, 8, 10, 11, 12, 13]]),
  ([1, 1, 1, 3, 3, 3], 14, [[0, 3, 4, 7, 8, 11, 12], [1, 2, 5, 6, 9, 10, 13]]),
  ([1, 1, 2, 2, 2, 2], 14, [[0, 1, 2, 4, 6, 8, 10], [3, 5, 7, 9, 11, 12, 13]]),
  ([2, 2, 2, 2, 3, 3], 42, [[0, 2, 4, 6, 8, 11, 14], [1, 3, 5, 7, 9, 12, 15], [10, 13, 16, 18, 20, 22, 24], [17, 19, 21, 23, 25, 28, 31], [26, 29, 32, 34, 36, 38, 40], [27, 30, 33, 35, 37, 39, 41]]),
  ([2, 2, 2, 2, 9, 9], 35, [[0, 2, 4, 6, 15, 17, 26], [1, 3, 12, 21, 23, 25, 27], [5, 14, 16, 18, 20, 29, 31], [7, 9, 11, 13, 22, 24, 33], [8, 10, 19, 28, 30, 32, 34]]),
  ([2, 2, 2, 3, 3, 3], 42, [[0, 2, 4, 6, 9, 12, 15], [1, 3, 5, 7, 10, 13, 16], [8, 11, 14, 17, 19, 21, 23], [18, 20, 22, 24, 27, 30, 33], [25, 28, 31, 34, 36, 38, 40], [26, 29, 32, 35, 37, 39, 41]]),
  ([1, 1, 1, 1, 1, 1, 1], 8, [[0, 1, 2, 3, 4, 5, 6, 7]]),
  ([1, 1, 1, 1, 2, 2, 2], 16, [[0, 1, 2, 3, 4, 6, 8, 10], [5, 7, 9, 11, 12, 13, 14, 15]]),
  ([1, 1, 1, 1, 3, 3, 3], 16, [[0, 1, 4, 5, 8, 9, 12, 13], [2, 3, 6, 7, 10, 11, 14, 15]]),
  ([1, 1, 1, 1, 4, 4, 4], 32, [[0, 1, 5, 6, 7, 11, 12, 16], [2, 3, 4, 8, 9, 10, 14, 18], [13, 17, 21, 22, 23, 27, 28, 29], [15, 19, 20, 24, 25, 26, 30, 31]]),
  ([1, 1, 1, 1, 9, 9, 9], 40, [[0, 1, 2, 3, 4, 13, 22, 31], [5, 14, 23, 32, 33, 34, 35, 36], [6, 15, 24, 25, 26, 27, 28, 37], [7, 16, 17, 18, 19, 20, 29, 38], [8, 9, 10, 11, 12, 21, 30, 39]]),
  ([1, 1, 1, 2, 2, 2, 2], 16, [[0, 1, 2, 3, 5, 7, 9, 11], [4, 6, 8, 10, 12, 13, 14, 15]]),
  ([1, 1, 1, 3, 3, 3, 3], 40, [[0, 1, 2, 5, 6, 9, 12, 15], [3, 4, 7, 8, 11, 14, 17, 18], [10, 13, 16, 19, 20, 21, 22, 25], [23, 26, 29, 30, 33, 34, 37, 38], [24, 27, 28, 31, 32, 35, 36, 39]]),
  ([2, 2, 2, 2, 3, 3, 3], 48, [[0, 2, 4, 6, 8, 11, 14, 17], [1, 3, 5, 7, 9, 12, 15, 18], [10, 13, 16, 19, 21, 23, 25, 27], [20, 22, 24, 26, 28, 31, 34, 37], [29, 32, 35, 38, 40, 42, 44, 46], [30, 33, 36, 39, 41, 43, 45, 47]]),
  ([2, 2, 2, 2, 9, 9, 9], 40, [[0, 9, 18, 20, 22, 31, 33, 35], [1, 10, 12, 14, 23, 32, 34, 36], [2, 11, 13, 15, 24, 26, 28, 37], [3, 5, 7, 16, 25, 27, 29, 38], [4, 6, 8, 17, 19, 21, 30, 39]]),
  ([2, 2, 2, 3, 3, 3, 3], 48, [[0, 2, 4, 6, 9, 12, 15, 18], [1, 3, 5, 7, 10, 13, 16, 19], [8, 11, 14, 17, 20, 22, 24, 26], [21, 23, 25, 27, 30, 33, 36, 39], [28, 31, 34, 37, 40, 42, 44, 46], [29, 32, 35, 38, 41, 43, 45, 47]]),
  ([3, 3, 3, 3, 4, 4, 4], 96, [[0, 3, 6, 9, 12, 16, 20, 24], [1, 4, 7, 10, 13, 17, 21, 25], [2, 5, 8, 11, 14, 18, 22, 26], [15, 19, 23, 27, 30, 33, 36, 39], [28, 31, 34, 37, 40, 44, 48, 52], [29, 32, 35, 38, 41, 45, 49, 53], [42, 46, 50, 54, 57, 60, 63, 66], [43, 47, 51, 55, 58, 61, 64, 67], [56, 59, 62, 65, 68, 72, 76, 80], [69, 73, 77, 81, 84, 87, 90, 93], [70, 74, 78, 82, 85, 88, 91, 94], [71, 75, 79, 83, 86, 89, 92, 95]]),
  ([1, 1, 1, 1, 1, 1, 1, 1], 9, [[0, 1, 2, 3, 4, 5, 6, 7, 8]]),
  ([1, 1, 1, 1, 2, 2, 2, 2], 18, [[0, 1, 2, 3, 4, 6, 8, 10, 12], [5, 7, 9, 11, 13, 14, 15, 16, 17]]),
  ([1, 1, 1, 1, 3, 3, 3, 3], 18, [[0, 3, 4, 7, 8, 11, 12, 15, 16], [1, 2, 5, 6, 9, 10, 13, 14, 17]]),
  ([1, 1, 1, 1, 4, 4, 4, 4], 36, [[0, 1, 5, 6, 7, 11, 12, 16, 20], [2, 3, 4, 8, 9, 10, 14, 18, 22], [13, 17, 21, 25, 26, 27, 31, 32, 33], [15, 19, 23, 24, 28, 29, 30, 34, 35]]),
  ([2, 2, 2, 2, 3, 3, 3, 3], 54, [[0, 2, 4, 6, 8, 11, 14, 17, 20], [1, 3, 5, 7, 9, 12, 15, 18, 21], [10, 13, 16, 19, 22, 24, 26, 28, 30], [23, 25, 27, 29, 31, 34, 37, 40, 43], [32, 35, 38, 41, 44, 46, 48, 50, 52], [33, 36, 39, 42, 45, 47, 49, 51, 53]]),
  ([3, 3, 3, 3, 4, 4, 4, 4], 108, [[0, 3, 6, 9, 12, 16, 20, 24, 28], [1, 4, 7, 10, 13, 17, 21, 25, 29], [2, 5, 8, 11, 14, 18, 22, 26, 30], [15, 19, 23, 27, 31, 34, 37, 40, 43], [32, 35, 38, 41, 44, 48, 52, 56, 60], [33, 36, 39, 42, 45, 49, 53, 57, 61], [46, 50, 54, 58, 62, 65, 68, 71, 74], [47, 51, 55, 59, 63, 66, 69, 72, 75], [64, 67, 70, 73, 76, 80, 84, 88, 92], [77, 81, 85, 89, 93, 96, 99, 102, 105], [78, 82, 86, 90, 94, 97, 100, 103, 106], [79, 83, 87, 91, 95, 98, 101, 104, 107]])]

/-- Every tile has the right gaps, there are `L` points in all, and every number below `L` is one
of them. -/
def Entry2.ok : Entry2 → Bool
  | (g, L, T) =>
    decide (0 < L) && decide (T.length * (g.length + 1) = L) &&
    T.all (fun t => decide (t.length = g.length + 1) &&
      (diffs (t.headD 0) t.tail).isPerm (g.map (Nat.cast : ℕ → ℤ))) &&
    (List.range L).all (fun x => T.any fun t => t.contains x)

theorem twoLengths_ok : twoLengths.all Entry2.ok = true := by decide +kernel

theorem tiling_of_ok2 {g : List ℕ} {L : ℕ} {T : List (List ℕ)} (h : Entry2.ok (g, L, T) = true) :
    Tiling (g.map (Nat.cast : ℕ → ℤ) : Multiset ℤ) 0 Set.univ := by
  simp only [Entry2.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have len : ∀ i : Fin T.length, (T[i]).length = g.length + 1 := fun i =>
    (h3 _ (List.getElem_mem i.2)).1
  let f : Fin T.length × Fin (g.length + 1) → ℕ := fun x => (T[x.1])[x.2]'(by rw [len]; exact x.2.2)
  -- every number below `L` occurs, so it occurs once and nothing else occurs
  have sur : ∀ x < L, ∃ a, f a = x := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := h4 x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hxt
    exact ⟨(⟨i, hi⟩, ⟨j, by have := len ⟨i, hi⟩; simp only [Fin.getElem_fin] at this; omega⟩), e⟩
  have card : (Finset.univ : Finset (Fin T.length × Fin (g.length + 1))).card = L := by
    simp [h2]
  have im : Finset.image f Finset.univ = Finset.range L := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, rfl⟩ := sur x (Finset.mem_range.1 hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [Finset.card_range]; exact Finset.card_image_le.trans card.le
  have inj : Function.Injective f := by
    have := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := f)
      (by rw [im, Finset.card_range, card])
    exact fun a b h => this (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) h
  have lt : ∀ a, f a < L := fun a => by
    rw [← Finset.mem_range, ← im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have mem : ∀ (i : Fin T.length) (a : ℕ), a ∈ T[i] ↔ ∃ j, f (i, j) = a := by
    intro i a
    constructor
    · intro h
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨j, by rw [← len i]; exact hj⟩, e⟩
    · rintro ⟨j, rfl⟩; exact List.getElem_mem _
  refine tiling_periodic (ι := Fin T.length) (L := L) (dvd_zero _)
    (fun i => {y | ∃ a ∈ T[i], y = (a : ℤ)}) _ ?_ ?_ ?_
  · intro i
    have a := (h3 _ (List.getElem_mem i.2)).2
    have b := len i
    obtain ⟨x, l, e⟩ : ∃ x l, T[i] = x :: l := by
      cases h : T[i] with
      | nil => rw [h] at b; simp at b
      | cons x l => exact ⟨x, l, rfl⟩
    simp only [Fin.getElem_fin] at e ⊢
    rw [e] at a ⊢
    exact ⟨x, diffs x l, Multiset.coe_eq_coe.2 (List.isPerm_iff.1 a), (points_diffs l x).symm⟩
  · rintro i _ ⟨a, ha, rfl⟩ i' _ ⟨a', ha', rfl⟩ hd
    obtain ⟨j, rfl⟩ := (mem i a).1 ha
    obtain ⟨j', rfl⟩ := (mem i' a').1 ha'
    have l1 := lt (i, j)
    have l2 := lt (i', j')
    have e : f (i, j) = f (i', j') := by
      have := (Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 hd))
      have := Nat.ModEq.eq_of_lt_of_lt this l2 l1
      exact this.symm
    have := inj e
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, by rw [e]⟩
  · intro x
    simp only [Set.mem_univ, true_iff]
    have L0 : (L : ℤ) ≠ 0 := by omega
    have a := Int.emod_nonneg x L0
    have b := Int.emod_lt_of_pos x (show (0 : ℤ) < L by omega)
    obtain ⟨⟨i, j⟩, e⟩ := sur (x % L).toNat (by omega)
    refine ⟨i, _, ⟨f (i, j), (mem i _).2 ⟨j, rfl⟩, rfl⟩, x / L, ?_⟩
    have := Int.emod_add_mul_ediv x L
    omega

/-- Every pair that the two conditions leave open is in the table. -/
theorem twoLengths_complete : ∀ k ∈ [1, 2, 3, 4], ∀ l ∈ [1, 2, 3, 4], ∀ q ∈ List.range (k * (k + 1)),
    ∀ p ∈ List.range (l * (l + 1)), (p == 0 || q == 0 || Nat.gcd p q != 1 ||
      ((List.range 21).any fun j => decide (j * (k + 1) ≤ q) && decide (q ≤ j * (k + l + 1))) ||
      ((List.range 21).any fun j => decide (j * (l + 1) ≤ p) && decide (p ≤ j * (l + k + 1))) ||
      twoLengths.any fun e => e.1.isPerm (List.replicate k p ++ List.replicate l q)) = true := by
  decide +kernel

theorem tiling_small {k l p q : ℕ} (hk : 0 < k) (hk4 : k ≤ 4) (hl : 0 < l) (hl4 : l ≤ 4)
    (hp : 0 < p) (hq : 0 < q) (hg : Nat.Coprime p q) : Tiling (twoGaps k l p q) 0 Set.univ := by
  by_cases h1 : k * (k + 1) ≤ q
  · refine tiling_two hp hq hg (Or.inl (exists_parts hl (le_trans ?_ h1)))
    apply Nat.mul_le_mul_right
    rw [Nat.div_le_iff_le_mul_add_pred hl]
    have := Nat.mul_le_mul_right k hl
    omega
  by_cases h2 : l * (l + 1) ≤ p
  · refine tiling_two hp hq hg (Or.inr (exists_parts hk (le_trans ?_ h2)))
    apply Nat.mul_le_mul_right
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    have := Nat.mul_le_mul_right l hk
    omega
  have h := twoLengths_complete k (by simp; omega) l (by simp; omega) q (List.mem_range.2 (by omega))
    p (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ((((h | h) | h) | ⟨j, -, h⟩) | ⟨j, -, h⟩) | ⟨⟨g, L, T⟩, he, h⟩
  · omega
  · omega
  · exact absurd hg h
  · exact tiling_two hp hq hg (Or.inl ⟨j, h⟩)
  · exact tiling_two hp hq hg (Or.inr ⟨j, h⟩)
  · have := tiling_of_ok2 (List.all_eq_true.1 twoLengths_ok _ he)
    have e : (g.map (Nat.cast : ℕ → ℤ) : Multiset ℤ) = twoGaps k l p q := by
      rw [Multiset.coe_eq_coe.2 ((List.isPerm_iff.1 h).map _)]
      simp [twoGaps, ← Multiset.coe_add, Multiset.coe_replicate]
    rwa [e] at this

end ThreeGaps
