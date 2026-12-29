import ThreeGaps.Imports

/-!
# Tiles, tilings, and how to put them together
-/

namespace ThreeGaps

/-- The points `x`, `x + a`, `x + a + b`, … for a list `[a, b, …]` of gaps. -/
def points (x : ℤ) : List ℤ → Set ℤ
  | [] => {x}
  | a :: l => insert x (points (x + a) l)

/-- `T` is a finite set of integers whose successive gaps are the elements of `g`, in some order.
The gaps in `g` are positive in all theorems. -/
def HasGaps (g : Multiset ℤ) (T : Set ℤ) : Prop :=
  ∃ (x : ℤ) (l : List ℤ), (l : Multiset ℤ) = g ∧ T = points x l

/-- The set `S` can be partitioned into sets with gaps `g`, and moving a set of the partition by
`P` gives a set of the partition. -/
def Tiling (g : Multiset ℤ) (P : ℤ) (S : Set ℤ) : Prop :=
  ∃ 𝒯 : Set (Set ℤ), (∀ T ∈ 𝒯, HasGaps g T ∧ T ⊆ S ∧ (· + P) '' T ∈ 𝒯) ∧
    ∀ x ∈ S, ∃! T, T ∈ 𝒯 ∧ x ∈ T

/-- The same for three gaps. -/
abbrev Tiled (p q r P : ℤ) (S : Set ℤ) : Prop := Tiling {p, q, r} P S

theorem image_points (f : ℤ → ℤ) (g : ℤ) (hf : ∀ x a, f (x + a) = f x + g * a) (l : List ℤ) :
    ∀ x, f '' points x l = points (f x) (l.map (g * ·)) := by
  induction l with
  | nil => intro x; simp [points]
  | cons a l ih => intro x; simp only [points, Set.image_insert_eq, ih, hf, List.map_cons]

theorem HasGaps.move {g : Multiset ℤ} {T : Set ℤ} (h : HasGaps g T) (c : ℤ) :
    HasGaps g ((· + c) '' T) := by
  obtain ⟨x, l, h, rfl⟩ := h
  refine ⟨x + c, l, h, ?_⟩
  rw [image_points (· + c) 1 (fun x a => by ring)]
  simp

theorem HasGaps.scale {g : Multiset ℤ} {T : Set ℤ} (h : HasGaps g T) (d c : ℤ) :
    HasGaps (g.map (d * ·)) ((fun x => d * x + c) '' T) := by
  obtain ⟨x, l, rfl, rfl⟩ := h
  refine ⟨d * x + c, l.map (d * ·), by simp, ?_⟩
  rw [image_points (fun x => d * x + c) d (fun x a => by ring)]

theorem points_nonempty (x : ℤ) (l : List ℤ) : x ∈ points x l := by
  cases l <;> simp [points]

theorem HasGaps.nonempty {g : Multiset ℤ} {T : Set ℤ} (h : HasGaps g T) : ∃ x, x ∈ T := by
  obtain ⟨x, l, -, rfl⟩ := h; exact ⟨x, points_nonempty x l⟩

/-- `a, b, c` are `p, q, r` in some order, written out. -/
def Order (p q r a b c : ℤ) : Prop :=
  (a = p ∧ b = q ∧ c = r) ∨ (a = p ∧ b = r ∧ c = q) ∨ (a = q ∧ b = p ∧ c = r) ∨
  (a = q ∧ b = r ∧ c = p) ∨ (a = r ∧ b = p ∧ c = q) ∨ (a = r ∧ b = q ∧ c = p)

instance (p q r a b c : ℤ) : Decidable (Order p q r a b c) := by unfold Order; infer_instance

theorem Order.multiset {p q r a b c : ℤ} (h : Order p q r a b c) :
    ({a, b, c} : Multiset ℤ) = {p, q, r} := by
  have s1 : ∀ x y z : ℤ, ({x, y, z} : Multiset ℤ) = {y, x, z} := fun x y z =>
    Multiset.cons_swap x y {z}
  have s2 : ∀ x y z : ℤ, ({x, y, z} : Multiset ℤ) = {x, z, y} := fun x y z => by
    show x ::ₘ y ::ₘ z ::ₘ 0 = x ::ₘ z ::ₘ y ::ₘ 0
    rw [Multiset.cons_swap y z]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact s2 _ _ _
  · exact s1 _ _ _
  · rw [s2, s1]
  · rw [s1, s2]
  · rw [s1, s2, s1]

theorem Tiling.union {g : Multiset ℤ} {P : ℤ} {S S' : Set ℤ} (h : Tiling g P S)
    (h' : Tiling g P S')
    (hd : ∀ x ∈ S, x ∉ S') : Tiling g P (S ∪ S') := by
  obtain ⟨𝒯, h1, h2⟩ := h
  obtain ⟨𝒯', h1', h2'⟩ := h'
  refine ⟨𝒯 ∪ 𝒯', ?_, ?_⟩
  · rintro T (hT | hT)
    · exact ⟨(h1 T hT).1, (h1 T hT).2.1.trans Set.subset_union_left, Or.inl (h1 T hT).2.2⟩
    · exact ⟨(h1' T hT).1, (h1' T hT).2.1.trans Set.subset_union_right, Or.inr (h1' T hT).2.2⟩
  · rintro x (hx | hx)
    · obtain ⟨T, ⟨hT, hxT⟩, hu⟩ := h2 x hx
      refine ⟨T, ⟨Or.inl hT, hxT⟩, ?_⟩
      rintro T' ⟨hT' | hT', hx'⟩
      · exact hu T' ⟨hT', hx'⟩
      · exact absurd ((h1' T' hT').2.1 hx') (hd x hx)
    · obtain ⟨T, ⟨hT, hxT⟩, hu⟩ := h2' x hx
      refine ⟨T, ⟨Or.inr hT, hxT⟩, ?_⟩
      rintro T' ⟨hT' | hT', hx'⟩
      · exact absurd hx (hd x ((h1 T' hT').2.1 hx'))
      · exact hu T' ⟨hT', hx'⟩

/-- A family of sets `U i`, whose points cover every element of `S` exactly once modulo `L`,
gives a tiling of `S` when it is moved by all multiples of `L`. -/
theorem tiling_periodic {ι : Type} {g : Multiset ℤ} {L P : ℤ} (hL : L ∣ P) (U : ι → Set ℤ)
    (S : Set ℤ) (gaps : ∀ i, HasGaps g (U i))
    (inj : ∀ i, ∀ u ∈ U i, ∀ i', ∀ u' ∈ U i', L ∣ u - u' → i = i' ∧ u = u')
    (cov : ∀ x, x ∈ S ↔ ∃ i, ∃ u ∈ U i, L ∣ x - u) : Tiling g P S := by
  refine ⟨{T | ∃ i k, T = (· + L * k) '' U i}, ?_, ?_⟩
  · rintro T ⟨i, k, rfl⟩
    refine ⟨(gaps i).move _, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact (cov _).2 ⟨i, u, hu, k, by ring⟩
    · obtain ⟨m, rfl⟩ := hL
      refine ⟨i, k + m, ?_⟩
      rw [Set.image_image]
      congr 1; funext x; ring
  · intro x hx
    obtain ⟨i, u, hu, k, hk⟩ := (cov x).1 hx
    refine ⟨_, ⟨⟨i, k, rfl⟩, ⟨u, hu, by simp only; linarith⟩⟩, ?_⟩
    rintro T ⟨⟨i', k', rfl⟩, ⟨u', hu', e⟩⟩
    simp only at e
    obtain ⟨rfl, rfl⟩ := inj i' u' hu' i u hu ⟨k - k', by linear_combination e + hk⟩
    have : L * k' = L * k := by linarith
    simp only [this]

/-- The same for sets of four points. -/
theorem tiled_periodic {ι : Type} {p q r L P : ℤ} (hL : L ∣ P) (t : ι → Fin 4 → ℤ) (S : Set ℤ)
    (gaps : ∀ i, Order p q r (t i 1 - t i 0) (t i 2 - t i 1) (t i 3 - t i 2))
    (inj : ∀ i j i' j', L ∣ t i j - t i' j' → i = i' ∧ j = j')
    (cov : ∀ x, x ∈ S ↔ ∃ i j, L ∣ x - t i j) : Tiled p q r P S := by
  refine tiling_periodic hL (fun i => Set.range (t i)) S ?_ ?_ ?_
  · intro i
    refine ⟨t i 0, [_, _, _], (gaps i).multiset, ?_⟩
    ext x
    simp only [points, Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff, add_sub_cancel]
    constructor
    · rintro (h | h | h | h | ⟨h, _⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr h.symm))
      · exact h.elim0
    · rintro (h | h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · rintro i _ ⟨j, rfl⟩ i' _ ⟨j', rfl⟩ h
    obtain ⟨rfl, rfl⟩ := inj i j i' j' h
    exact ⟨rfl, rfl⟩
  · intro x
    rw [cov]
    simp only [Set.mem_range, exists_exists_eq_and]

theorem Tiled.perm {p q r p' q' r' P : ℤ} {S : Set ℤ} (h : Tiled p q r P S)
    (e : Order p q r p' q' r') : Tiled p' q' r' P S := by
  unfold Tiled
  rw [e.multiset]
  exact h

/-- Common factors: all gaps are multiplied by `g`. -/
theorem Tiling.scale {G : Multiset ℤ} {P : ℤ} (h : Tiling G P Set.univ) {g : ℤ} (hg : 0 < g) :
    Tiling (G.map (g * ·)) (g * P) Set.univ := by
  obtain ⟨𝒯, h1, h2⟩ := h
  refine ⟨{T' | ∃ T ∈ 𝒯, ∃ i, 0 ≤ i ∧ i < g ∧ T' = (fun x => g * x + i) '' T}, ?_, ?_⟩
  · rintro _ ⟨T, hT, i, hi, hi', rfl⟩
    refine ⟨(h1 T hT).1.scale g i, Set.subset_univ _, ?_⟩
    · refine ⟨_, (h1 T hT).2.2, i, hi, hi', ?_⟩
      rw [Set.image_image, Set.image_image]
      congr 1; funext x; ring
  · intro x _
    obtain ⟨T, ⟨hT, hx⟩, hu⟩ := h2 (x / g) (Set.mem_univ _)
    refine ⟨_, ⟨⟨T, hT, x % g, Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg, rfl⟩,
      ⟨x / g, hx, Int.mul_ediv_add_emod x g⟩⟩, ?_⟩
    rintro _ ⟨⟨T', hT', i, hi, hi', rfl⟩, ⟨y, hy, hxy⟩⟩
    simp only at hxy
    have e1 : x / g = y := by
      rw [← hxy, add_comm, Int.add_mul_ediv_left _ _ hg.ne', Int.ediv_eq_zero_of_lt hi hi', zero_add]
    have e2 : x % g = i := by
      rw [← hxy, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hi']
    rw [hu T' ⟨hT', e1 ▸ hy⟩, e2]

/-- A tiling of all integers, as a partition in the sense of Mathlib. -/
theorem Tiling.partition {g : Multiset ℤ} {P : ℤ} (h : Tiling g P Set.univ) :
    ∃ 𝒯 : Set (Set ℤ), Setoid.IsPartition 𝒯 ∧ (∀ T ∈ 𝒯, HasGaps g T) ∧
      (fun T : Set ℤ => (fun x : ℤ => x + P) '' T) '' 𝒯 = 𝒯 := by
  obtain ⟨𝒯, h1, h2⟩ := h
  refine ⟨𝒯, ⟨fun h => ?_, fun x => h2 x (Set.mem_univ x)⟩, fun T hT => (h1 T hT).1, ?_⟩
  · obtain ⟨x, hx⟩ := (h1 _ h).1.nonempty; exact hx
  · apply Set.Subset.antisymm
    · rintro _ ⟨T, hT, rfl⟩; exact (h1 T hT).2.2
    · intro T hT
      obtain ⟨x, hx⟩ := (h1 T hT).1.nonempty
      obtain ⟨T', ⟨hT', hx'⟩, -⟩ := h2 (x - P) (Set.mem_univ _)
      refine ⟨T', hT', ?_⟩
      exact (h2 x (Set.mem_univ _)).unique ⟨(h1 T' hT').2.2, ⟨x - P, hx', by simp⟩⟩ ⟨hT, hx⟩

end ThreeGaps
