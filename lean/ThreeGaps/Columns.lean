import ThreeGaps.Basic

/-!
# Columns modulo the largest gap (Section 2 of `PROOF.md`)
-/

set_option linter.unusedSectionVars false

namespace ThreeGaps

variable {r : ℕ} [NeZero r]

/-- The columns (all integers with these remainders mod `r`) of the set `G` can be tiled. -/
def Good (p q : ℤ) (G : Set (ZMod r)) : Prop :=
  Tiled p q r (8 * r) {x | (x : ZMod r) ∈ G}

theorem Good.swap {p q : ℤ} {G : Set (ZMod r)} (h : Good p q G) : Good q p G :=
  Tiled.perm h (by simp [Order])

theorem Good.union {p q : ℤ} {G G' : Set (ZMod r)} (h : Good p q G) (h' : Good p q G')
    (hd : ∀ x ∈ G, x ∉ G') : Good p q (G ∪ G') :=
  Tiling.union h h' fun x hx => hd x hx

/-- A pattern: `n` tiles in `m` columns, repeated with height `H`. -/
theorem good_pattern {p q : ℤ} {m n : ℕ} (H : ℕ) (hH : H ∣ 8) (y : Fin m → ℤ)
    (hy : ∀ c c', (y c : ZMod r) = y c' → c = c')
    (C : Fin n → Fin 4 → Fin m) (h : Fin n → Fin 4 → ℤ)
    (inj : ∀ i j i' j', C i j = C i' j' → h i j % H = h i' j' % H → i = i' ∧ j = j')
    (sur : ∀ c, ∀ k : Fin H, ∃ i j, C i j = c ∧ h i j % H = (k : ℕ))
    (gaps : ∀ i, Order p q r (y (C i 1) + r * h i 1 - (y (C i 0) + r * h i 0))
      (y (C i 2) + r * h i 2 - (y (C i 1) + r * h i 1))
      (y (C i 3) + r * h i 3 - (y (C i 2) + r * h i 2)))
    (G : Set (ZMod r)) (hG : ∀ x, x ∈ G ↔ ∃ c, x = y c) : Good p q G := by
  have r0 : (r : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have H0 : 0 < H := Nat.pos_of_dvd_of_pos hH (by norm_num)
  refine tiled_periodic (L := r * H) ?_ (fun i j => y (C i j) + r * h i j) _ gaps ?_ ?_
  · obtain ⟨k, hk⟩ := hH
    refine ⟨k, ?_⟩
    have : (8 : ℤ) = H * k := by exact_mod_cast hk
    rw [this]; ring
  · rintro i j i' j' ⟨k, hk⟩
    have e : C i j = C i' j' := by
      apply hy
      have := congrArg (Int.cast : ℤ → ZMod r) hk
      push_cast at this
      simpa [sub_eq_zero] using this
    rw [e] at hk
    apply inj _ _ _ _ e
    have : h i j - h i' j' = H * k := by
      apply mul_left_cancel₀ r0
      linear_combination hk
    exact (Int.emod_emod_of_dvd _ dvd_rfl).symm.trans
      ((Int.ModEq.symm ((Int.modEq_iff_dvd).2 ⟨k, this⟩)) ▸ Int.emod_emod_of_dvd _ dvd_rfl)
  · intro x
    show (x : ZMod r) ∈ G ↔ _
    rw [hG]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y c) x r).1 hc.symm
      obtain ⟨i, j, h1, h2⟩ := sur c ⟨(k % H).toNat, by
        have := Int.emod_lt_of_pos k (by exact_mod_cast H0 : (0 : ℤ) < H)
        have := Int.emod_nonneg k (by exact_mod_cast H0.ne' : (H : ℤ) ≠ 0)
        omega⟩
      have h3 : h i j % H = k % H := by
        rw [h2]
        have := Int.emod_nonneg k (by exact_mod_cast H0.ne' : (H : ℤ) ≠ 0)
        simp [Int.toNat_of_nonneg this]
      obtain ⟨l, hl⟩ := (Int.modEq_iff_dvd).1 h3
      refine ⟨i, j, l, ?_⟩
      simp only [h1]
      linear_combination hk + r * hl
    · rintro ⟨i, j, k, hk⟩
      refine ⟨C i j, ?_⟩
      have := congrArg (Int.cast : ℤ → ZMod r) hk
      push_cast at this
      simpa [sub_eq_zero] using this

/-- 3-chain (Lemma 1). -/
theorem chain3 {p q : ℤ} (a b c : ZMod r) (hb : b = a + p) (hc : c = b + q)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Good p q ({a, b, c} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  have ec : c = ((a + p + q : ℤ) : ZMod r) := by rw [hc, hb]; push_cast; ring
  subst eb ec
  refine good_pattern 4 (by norm_num) ![a, a + p, a + p + q] ?_
    ![![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 0, 1, 2]] ![![0, 0, 0, 1], ![1, 1, 2, 2], ![2, 3, 3, 3]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-- 4-chain (Lemma 1). -/
theorem chain4 {p q : ℤ} (a b c d : ZMod r) (hb : b = a + p) (hc : c = b + q) (hd : d = c + p)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Good p q ({a, b, c, d} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  have ec : c = ((a + p + q : ℤ) : ZMod r) := by rw [hc, hb]; push_cast; ring
  have ed : d = ((a + p + q + p : ℤ) : ZMod r) := by rw [hd, hc, hb]; push_cast; ring
  subst eb ec ed
  refine good_pattern 2 (by norm_num) ![a, a + p, a + p + q, a + p + q + p] ?_
    ![![0, 0, 1, 2], ![1, 2, 3, 3]] ![![0, 1, 1, 1], ![0, 0, 0, 1]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-- Triangle (Lemma 1): columns `0, p, 2p, p+q, 2p+q, 2p+2q`. -/
theorem triangle {p q : ℤ} (y : Fin 6 → ZMod r) (hy : Function.Injective y)
    (h1 : y 1 = y 0 + p) (h2 : y 2 = y 1 + p) (h3 : y 3 = y 1 + q) (h4 : y 4 = y 2 + q)
    (h5 : y 5 = y 4 + q) : Good p q (Set.range y) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (y 0)
  have key : ∀ c, y c = ((![a, a + p, a + 2 * p, a + p + q, a + 2 * p + q,
      a + 2 * p + 2 * q] c : ℤ) : ZMod r) := by
    intro c
    fin_cases c
    · simp [ha]
    · simp [h1, ha]
    · simp [h2, h1, ha]; ring
    · simp [h3, h1, ha]
    · simp [h4, h2, h1, ha]; ring
    · simp [h5, h4, h2, h1, ha]; ring
  refine good_pattern 2 (by norm_num) ![a, a + p, a + 2 * p, a + p + q, a + 2 * p + q,
      a + 2 * p + 2 * q] ?_
    ![![0, 0, 1, 3], ![1, 2, 2, 4], ![3, 4, 5, 5]] ![![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j h
    rw [← key, ← key] at h
    exact hy h
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x
    simp only [Set.mem_range, ← key, eq_comm]

/-- Two columns, `r = p + q`. -/
theorem sum2 {p q : ℤ} (hr : (r : ℤ) = p + q) (a b : ZMod r) (hb : b = a + p) (h1 : a ≠ b) :
    Good p q ({a, b} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  subst eb
  refine good_pattern 4 (by norm_num) ![a, a + p] ?_
    ![![0, 0, 1, 0], ![1, 0, 1, 1]] ![![0, 1, 1, 2], ![2, 3, 3, 4]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-- Three columns, `r = p + q`. -/
theorem sum3 {p q : ℤ} (hr : (r : ℤ) = p + q) (a b c : ZMod r) (hb : b = a + p) (hc : c = b + p)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Good p q ({a, b, c} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  have ec : c = ((a + p + p : ℤ) : ZMod r) := by rw [hc, hb]; push_cast; ring
  subst eb ec
  refine good_pattern 8 (by norm_num) ![a, a + p, a + p + p] ?_
    ![![0, 0, 1, 0], ![0, 0, 1, 0], ![1, 2, 2, 1], ![1, 0, 0, 1], ![2, 1, 2, 2], ![2, 1, 2, 2]]
    ![![0, 1, 1, 2], ![3, 4, 4, 5], ![0, 0, 1, 2], ![5, 6, 7, 7], ![2, 3, 3, 4], ![5, 6, 6, 7]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-- Two columns, `q = r`. -/
theorem double2 {p q : ℤ} (hr : (r : ℤ) = q) (a b : ZMod r) (hb : b = a + p) (h1 : a ≠ b) :
    Good p q ({a, b} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  subst eb
  refine good_pattern 2 (by norm_num) ![a, a + p] ?_
    ![![0, 0, 1, 1]] ![![0, 1, 1, 2]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-- Three columns, `q = r`. -/
theorem double3 {p q : ℤ} (hr : (r : ℤ) = q) (a b c : ZMod r) (hb : b = a + p) (hc : c = b + p)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Good p q ({a, b, c} : Set (ZMod r)) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  have eb : b = ((a + p : ℤ) : ZMod r) := by rw [hb]; push_cast; ring
  have ec : c = ((a + p + p : ℤ) : ZMod r) := by rw [hc, hb]; push_cast; ring
  subst eb ec
  refine good_pattern 8 (by norm_num) ![a, a + p, a + p + p] ?_
    ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 2, 2, 2], ![1, 1, 2, 2], ![1, 2, 2, 2]]
    ![![0, 1, 2, 2], ![3, 4, 5, 5], ![6, 7, 7, 8], ![1, 1, 2, 3], ![3, 4, 4, 5], ![6, 6, 7, 8]]
    (by decide) (by decide) ?_ _ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simp [Order] <;> omega
  · intro x; simp [Fin.exists_fin_succ]

/-! ### Runs: the remainders `k w` for `z ≤ k < z + n` -/

/-- `z w, (z+1) w, …`, with `n` terms. -/
def run (w : ZMod r) (z n : ℕ) : Set (ZMod r) := {x | ∃ k : ℕ, z ≤ k ∧ k < z + n ∧ x = k * w}

theorem mul_inj {w : ZMod r} (hw : IsUnit w) {k l : ℕ} (hk : k < r) (hl : l < r)
    (h : (k : ZMod r) * w = l * w) : k = l := by
  have := (ZMod.natCast_eq_natCast_iff' k l r).1 (hw.mul_right_cancel h)
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this

theorem mul_ne {w : ZMod r} (hw : IsUnit w) {k l : ℕ} (hk : k < r) (hl : l < r) (h : k ≠ l) :
    (k : ZMod r) * w ≠ l * w := fun e => h (mul_inj hw hk hl e)

theorem run_univ {w : ZMod r} (hw : IsUnit w) : run w 0 r = Set.univ := by
  ext x
  simp only [run, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨u, rfl⟩ := hw
  refine ⟨(x * (u⁻¹ : (ZMod r)ˣ)).val, Nat.zero_le _, by simpa using ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]

theorem run_split (w : ZMod r) (z m n : ℕ) :
    run w z (m + n) = run w z m ∪ run w (z + m) n := by
  ext x
  constructor
  · rintro ⟨k, a, b, c⟩
    by_cases h : k < z + m
    · exact Or.inl ⟨k, a, h, c⟩
    · exact Or.inr ⟨k, by omega, by omega, c⟩
  · rintro (⟨k, a, b, c⟩ | ⟨k, a, b, c⟩)
    · exact ⟨k, a, by omega, c⟩
    · exact ⟨k, by omega, by omega, c⟩

theorem run_disjoint {w : ZMod r} (hw : IsUnit w) {z m n : ℕ} (hr : z + (m + n) ≤ r) :
    ∀ x ∈ run w z m, x ∉ run w (z + m) n := by
  rintro x ⟨k, a, b, c⟩ ⟨l, a', b', c'⟩
  have := mul_inj hw (by omega) (by omega) (c.symm.trans c')
  omega

theorem run_add {p q : ℤ} {w : ZMod r} (hw : IsUnit w) {z m n : ℕ} (hr : z + (m + n) ≤ r)
    (h1 : Good p q (run w z m)) (h2 : Good p q (run w (z + m) n)) :
    Good p q (run w z (m + n)) := by
  rw [run_split]
  exact h1.union h2 (run_disjoint hw hr)

theorem run_two (w : ZMod r) (z : ℕ) :
    run w z 2 = {(z : ZMod r) * w, ((z + 1 : ℕ) : ZMod r) * w} := by
  ext x
  simp only [run, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, a, b, c⟩
    obtain rfl | rfl : k = z ∨ k = z + 1 := by omega
    exacts [Or.inl c, Or.inr c]
  · rintro (c | c)
    exacts [⟨z, by omega, by omega, c⟩, ⟨z + 1, by omega, by omega, c⟩]

theorem run_three (w : ZMod r) (z : ℕ) :
    run w z 3 = {(z : ZMod r) * w, ((z + 1 : ℕ) : ZMod r) * w, ((z + 2 : ℕ) : ZMod r) * w} := by
  ext x
  simp only [run, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, a, b, c⟩
    obtain rfl | rfl | rfl : k = z ∨ k = z + 1 ∨ k = z + 2 := by omega
    exacts [Or.inl c, Or.inr (Or.inl c), Or.inr (Or.inr c)]
  · rintro (c | c | c)
    exacts [⟨z, by omega, by omega, c⟩, ⟨z + 1, by omega, by omega, c⟩,
      ⟨z + 2, by omega, by omega, c⟩]

theorem run_four (w : ZMod r) (z : ℕ) :
    run w z 4 = {(z : ZMod r) * w, ((z + 1 : ℕ) : ZMod r) * w, ((z + 2 : ℕ) : ZMod r) * w,
      ((z + 3 : ℕ) : ZMod r) * w} := by
  ext x
  simp only [run, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, a, b, c⟩
    obtain rfl | rfl | rfl | rfl : k = z ∨ k = z + 1 ∨ k = z + 2 ∨ k = z + 3 := by omega
    exacts [Or.inl c, Or.inr (Or.inl c), Or.inr (Or.inr (Or.inl c)), Or.inr (Or.inr (Or.inr c))]
  · rintro (c | c | c | c)
    exacts [⟨z, by omega, by omega, c⟩, ⟨z + 1, by omega, by omega, c⟩,
      ⟨z + 2, by omega, by omega, c⟩, ⟨z + 3, by omega, by omega, c⟩]

/-- Cutting a run into twos and threes. -/
theorem run_23 {p q : ℤ} {w : ZMod r} (hw : IsUnit w)
    (h2 : ∀ z, z + 2 ≤ r → Good p q (run w z 2)) (h3 : ∀ z, z + 3 ≤ r → Good p q (run w z 3)) :
    ∀ n z, 2 ≤ n → z + n ≤ r → Good p q (run w z n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hn hz
    obtain rfl | rfl | h : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
    · exact h2 z hz
    · exact h3 z hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
      exact run_add hw hz (h2 z (by omega)) (ih m (by omega) _ (by omega) (by omega))

/-- Cutting a run into threes and fours. -/
theorem run_34 {p q : ℤ} {w : ZMod r} (hw : IsUnit w)
    (h3 : ∀ z, z + 3 ≤ r → Good p q (run w z 3)) (h4 : ∀ z, z + 4 ≤ r → Good p q (run w z 4)) :
    ∀ n z, 3 ≤ n → n ≠ 5 → z + n ≤ r → Good p q (run w z n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hn hn' hz
    obtain rfl | rfl | rfl | h : n = 3 ∨ n = 4 ∨ n = 8 ∨ (6 ≤ n ∧ n ≠ 8) := by omega
    · exact h3 z hz
    · exact h4 z hz
    · exact run_add (m := 4) (n := 4) hw hz (h4 z (by omega)) (h4 _ (by omega))
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
      exact run_add hw hz (h3 z (by omega)) (ih m (by omega) _ (by omega) (by omega) (by omega))

/-! ### The special cases (Section 5) -/

theorem good_sum {p q : ℤ} (hr : (r : ℤ) = p + q) (hw : IsUnit (p : ZMod r)) (h2 : 2 ≤ r) :
    Good p q (Set.univ : Set (ZMod r)) := by
  rw [← run_univ hw]
  refine run_23 hw (fun z hz => ?_) (fun z hz => ?_) r 0 h2 (by omega)
  · rw [run_two]
    exact sum2 hr _ _ (by push_cast; ring) (mul_ne hw (by omega) (by omega) (by omega))
  · rw [run_three]
    exact sum3 hr _ _ _ (by push_cast; ring) (by push_cast; ring)
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))
      (mul_ne hw (by omega) (by omega) (by omega))

theorem good_double {p q : ℤ} (hr : (r : ℤ) = q) (hw : IsUnit (p : ZMod r)) (h2 : 2 ≤ r) :
    Good p q (Set.univ : Set (ZMod r)) := by
  rw [← run_univ hw]
  refine run_23 hw (fun z hz => ?_) (fun z hz => ?_) r 0 h2 (by omega)
  · rw [run_two]
    exact double2 hr _ _ (by push_cast; ring) (mul_ne hw (by omega) (by omega) (by omega))
  · rw [run_three]
    exact double3 hr _ _ _ (by push_cast; ring) (by push_cast; ring)
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))
      (mul_ne hw (by omega) (by omega) (by omega))

theorem good_equal {p : ℤ} (hw : IsUnit (p : ZMod r)) (h3 : 3 ≤ r) (h5 : r ≠ 5) :
    Good p p (Set.univ : Set (ZMod r)) := by
  rw [← run_univ hw]
  refine run_34 hw (fun z hz => ?_) (fun z hz => ?_) r 0 h3 h5 (by omega)
  · rw [run_three]
    exact chain3 _ _ _ (by push_cast; ring) (by push_cast; ring)
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))
      (mul_ne hw (by omega) (by omega) (by omega))
  · rw [run_four]
    exact chain4 _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))
      (mul_ne hw (by omega) (by omega) (by omega)) (mul_ne hw (by omega) (by omega) (by omega))

end ThreeGaps
