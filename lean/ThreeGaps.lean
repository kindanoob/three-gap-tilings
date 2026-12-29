import ThreeGaps.MainCase
import ThreeGaps.Small
import ThreeGaps.TwoLengths

/-!
# Every multiset of three gaps tiles the integers
-/

namespace ThreeGaps

theorem tiled_sorted {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hg : Nat.gcd (Nat.gcd p q) r = 1) : Tiled p q r (8 * r) Set.univ := by
  have : NeZero r := ⟨by omega⟩
  have fin : Good (r := r) p q Set.univ → Tiled p q r (8 * r) Set.univ := by
    intro h; simpa [Good] using h
  have unit : Nat.gcd p r = 1 → IsUnit (((p : ℤ)) : ZMod r) := by
    intro h; simpa using (ZMod.isUnit_iff_coprime p r).2 h
  by_cases r1 : r = 1
  · obtain rfl : p = 1 := by omega
    obtain rfl : q = 1 := by omega
    subst r1
    exact tiled_of_ok (L := 4) (l := [[0, 1, 2, 3]]) (by decide +kernel)
  by_cases h1 : q = r
  · subst h1
    refine fin (good_double rfl (unit ?_) (by omega))
    rwa [Nat.gcd_assoc, Nat.gcd_self] at hg
  by_cases h2 : p + q = r
  · refine fin (good_sum (by exact_mod_cast h2.symm) (unit ?_) (by omega))
    rw [← h2, Nat.gcd_self_add_right]
    apply Nat.eq_one_of_dvd_one
    rw [← hg, ← h2]
    exact Nat.dvd_gcd dvd_rfl (Dvd.dvd.add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q))
  by_cases h3 : (r = 5 ∨ r = 7 ∨ r = 11) ∧ (p < q ∨ r = 5)
  · exact tiled_small h3.1 (by omega) hpq hp h2 h3.2
  by_cases h4 : p = q
  · subst h4
    rw [Nat.gcd_self] at hg
    exact fin (good_equal (unit hg) (by omega) (by omega))
  · exact fin (good_main hp (by omega) (by omega) h2 hg (by omega) (by omega) (by omega))

/-- **Theorem 1.** Let `p, q, r` be positive integers. The integers can be partitioned into sets of
four points whose successive gaps are `p, q, r` in some order (`HasGaps`), and the partition does
not change when everything is moved by `8 * max(p, q, r)`. -/
theorem every_three_gaps_tile (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ 𝒯 : Set (Set ℤ), Setoid.IsPartition 𝒯 ∧ (∀ T ∈ 𝒯, HasGaps {(p : ℤ), (q : ℤ), (r : ℤ)} T) ∧
      (fun T : Set ℤ => (fun x : ℤ => x + 8 * ((max p (max q r) : ℕ) : ℤ)) '' T) '' 𝒯 = 𝒯 := by
  -- sorted lists, with a common factor
  have sorted : ∀ p q r : ℕ, 0 < p → p ≤ q → q ≤ r → Tiled p q r (8 * r) Set.univ := by
    intro p q r hp hpq hqr
    set g := Nat.gcd (Nat.gcd p q) r with hg
    have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨p', hp'⟩ : g ∣ p := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    obtain ⟨q', hq'⟩ : g ∣ q := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    obtain ⟨r', hr'⟩ : g ∣ r := Nat.gcd_dvd_right _ _
    have g1 : Nat.gcd (Nat.gcd p' q') r' = 1 := by
      have : g * Nat.gcd (Nat.gcd p' q') r' = g * 1 := by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hp', ← hq', ← hr', mul_one]
      exact Nat.eq_of_mul_eq_mul_left g0 this
    have := (tiled_sorted (p := p') (q := q') (r := r')
      (Nat.pos_of_ne_zero (by rintro rfl; omega))
      (Nat.le_of_mul_le_mul_left (by rw [← hp', ← hq']; exact hpq) g0)
      (Nat.le_of_mul_le_mul_left (by rw [← hq', ← hr']; exact hqr) g0) g1).scale
      (g := g) (by exact_mod_cast g0)
    have e : (g : ℤ) * (8 * r') = 8 * (g * r') := by ring
    rw [e] at this
    have hp'' : (p : ℤ) = g * p' := by exact_mod_cast hp'
    have hq'' : (q : ℤ) = g * q' := by exact_mod_cast hq'
    have hr'' : (r : ℤ) = g * r' := by exact_mod_cast hr'
    rw [hp'', hq'', hr'']; exact this
  -- any order
  have any : Tiled p q r (8 * (max p (max q r) : ℕ)) Set.univ := by
    rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
      rcases le_total p r with h3 | h3
    · rw [show max p (max q r) = r by omega]; exact sorted p q r hp h1 h2
    · rw [show max p (max q r) = r by omega]; exact sorted p q r hp h1 h2
    · rw [show max p (max q r) = q by omega]
      exact (sorted p r q hp h3 h2).perm (by simp [Order])
    · rw [show max p (max q r) = q by omega]
      exact (sorted r p q hr h3 h1).perm (by simp [Order])
    · rw [show max p (max q r) = r by omega]
      exact (sorted q p r hq h1 h3).perm (by simp [Order])
    · rw [show max p (max q r) = p by omega]
      exact (sorted q r p hq h2 h3).perm (by simp [Order])
    · rw [show max p (max q r) = p by omega]
      exact (sorted r q p hr h2 h1).perm (by simp [Order])
    · rw [show max p (max q r) = p by omega]
      exact (sorted r q p hr h2 h1).perm (by simp [Order])
  exact any.partition

/-- **Theorem 2.** Let `k, l, p, q` be positive integers, `p` and `q` without common factor, and let
`J = ⌈k / l⌉`, written `(k + l - 1) / l` with division rounded down. If `q ≥ J (k + 1)`, then the
integers can be partitioned into sets with `k` gaps `p` and `l` gaps `q`. The same holds with
`(p, k)` and `(q, l)` exchanged. -/
theorem two_gaps_tile (k l p q : ℕ) (hk : 0 < k) (hl : 0 < l) (hp : 0 < p) (hq : 0 < q)
    (hg : Nat.gcd p q = 1)
    (h : (k + l - 1) / l * (k + 1) ≤ q ∨ (l + k - 1) / k * (l + 1) ≤ p) :
    ∃ 𝒯 : Set (Set ℤ), Setoid.IsPartition 𝒯 ∧
      ∀ T ∈ 𝒯, HasGaps (Multiset.replicate k (p : ℤ) + Multiset.replicate l (q : ℤ)) T := by
  obtain ⟨𝒯, h1, h2, -⟩ := (tiling_two (k := k) (l := l) hp hq hg
    (h.imp (exists_parts hl) (exists_parts hk))).partition
  exact ⟨𝒯, h1, h2⟩

/-- **Corollary.** For `k, l ≤ 4` this is possible for all positive integers `p, q`. -/
theorem two_gaps_tile_small (k l p q : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (hl : 0 < l) (hl4 : l ≤ 4)
    (hp : 0 < p) (hq : 0 < q) :
    ∃ 𝒯 : Set (Set ℤ), Setoid.IsPartition 𝒯 ∧
      ∀ T ∈ 𝒯, HasGaps (Multiset.replicate k (p : ℤ) + Multiset.replicate l (q : ℤ)) T := by
  obtain ⟨g, p', q', g0, cop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
  have p0 : 0 < p' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have q0 : 0 < q' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨𝒯, h1, h2, -⟩ := ((tiling_small hk hk4 hl hl4 p0 q0 cop).scale
    (g := g) (by exact_mod_cast g0)).partition
  refine ⟨𝒯, h1, fun T hT => ?_⟩
  have := h2 T hT
  rw [twoGaps, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate] at this
  push_cast
  rwa [mul_comm (p' : ℤ), mul_comm (q' : ℤ)]

end ThreeGaps

#print axioms ThreeGaps.every_three_gaps_tile
#print axioms ThreeGaps.two_gaps_tile
#print axioms ThreeGaps.two_gaps_tile_small
