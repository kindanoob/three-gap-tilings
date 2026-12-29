# The proof

This page proves the two theorems of the [README](README.md) in words. The same proof in Lean is in the folder [`lean`](lean).

1. [Results](#1-results)
2. [Columns](#2-columns)
3. [Blocks](#3-blocks)
4. [The main case](#4-the-main-case)
5. [The other cases of Theorem 1](#5-the-other-cases-of-theorem-1)
6. [Two different gaps](#6-two-different-gaps)
7. [Checks](#7-checks)
8. [Sources](#8-sources)

## 1. Results

The **gap list** of a set of integers x₀ < x₁ < … < xₘ is the list of the differences between neighbours, where the order does not matter but repetitions count. A **tile** with a given gap list may have its gaps in any order. "Tiling" means that every integer is in exactly one tile. Nakamigawa [1] asked whether, for every gap list, the integers can be tiled with that gap list.

> **Theorem 1.** Let 1 ≤ p ≤ q ≤ r be integers. Then the integers can be tiled with gap list {p, q, r}, and the tiling can be chosen so that it does not change when it is moved by 8r.

> **Theorem 2.** Let k, l, p, q be positive integers, where p and q have no common factor, and let J = ⌈k/l⌉ (rounded up). If q ≥ J(k + 1), then the integers can be tiled with k gaps p and l gaps q. The same holds with (p, k) and (q, l) exchanged. So for fixed k and l only finitely many such pairs p, q remain.

> **Corollary.** For 1 ≤ k, l ≤ 4 and all positive integers p, q, the integers can be tiled with k gaps p and l gaps q.

**What was known.** We could not obtain [1] beyond its abstract. We quote it from the later papers.

- Lists with one or two gaps always work. For two gaps, reversing the order of the gaps reflects a tile, so this is the question whether a three-point set tiles with reflections allowed. Koutský and Sekanina [6] did this for the real line, and Sands and Świerczkowski [2] gave a shorter proof that also covers the integers. For three gaps, Nakamigawa wrote in 2015 that the problem "is open, even for n = 4" [3], where n is the number of points. Choi, Jung and Kim [4] call it "the first open case". They proved it for r ≥ 63·max(p, q)², in a stronger form: a finite interval can be tiled.
- For two different gaps, Nakamigawa conjectured that a finite interval can always be tiled [4, Conjecture 4.1]. As Theorems 2 and 3 of Kupavskii and Popova [5] report, Nakamigawa proved this for k = 1, for q ≥ k(k + 1)p, for k ≤ l and q ≥ (k + 1)p, and under a further condition on q/p. If p and q have no common factor, Theorem 2 removes the factor p from the two growth conditions and so gives additional cases, but only for all integers and not for an interval. The other conditions give cases that our two bounds do not give. Theorem 2 does not prove the conjecture.
- Kupavskii and Popova [5, Theorem 4] show that a finite interval can be tiled for any number of different gaps, if the gaps grow fast enough and the numbers of repetitions satisfy a condition. They know of no gap list for which the answer is no.

**What stays open.** We do not show that every list of three gaps tiles a finite interval. For four or more gaps with at least three different values the question is open in general, as far as we know. For two different gaps with k > 4 or l > 4, we do not settle all p and q: for each such k and l, Theorem 2 leaves at most finitely many pairs without a common factor, and some of these are covered by Nakamigawa's results. The conjecture about finite intervals is open as far as we know.

**Common factors.** If g is the greatest common factor of p, q, r, take a tiling for p/g, q/g, r/g with period 8r/g. Multiply it by g and move it by 0, 1, …, g − 1. This gives a tiling for p, q, r with period 8r. So from now on the gaps have no common factor. In the same way Theorem 2 applies to p, q with a common factor, if its bounds hold after division by it.

## 2. Columns

Let r be the largest gap. A **column** is the set of all integers with a given remainder mod r. Let x₀, …, xₘ₋₁ be integers with different remainders mod r. We call the column of x_c "column c" and say that the integer x_c + rh is in column c at **height** h. Every integer of these m columns has exactly one column c and one height h. A gap r is one step up.

The idea is to split the remainders mod r into small groups so that the columns of each group can be tiled on their own. Then all integers are tiled. We use this in the following way.

- The groups will be made of sums of p's and q's, added to a starting integer a. We take these integers themselves as x₀, …, xₘ₋₁. Then steps p and q between the columns are exact. Each group may have its own starting integer a.
- A **pattern** with height H is a finite set of tiles in these columns such that every pair (c, h mod H) occurs exactly once. Moved by all multiples of rH, its tiles cover every point of the columns exactly once, also where a tile reaches beyond the height H.
- If every H divides 8, the whole tiling does not change when it is moved by 8r. This holds for all patterns below.

> **Lemma 1.** Suppose that the listed numbers have different remainders mod r. Then the columns of each of the following sets can be tiled with gap list {p, q, r}:
> - the **3-chain** 0, p, p+q, with H = 4,
> - the **4-chain** 0, p, p+q, 2p+q, with H = 2,
> - the **triangle** 0, p, 2p, p+q, 2p+q, 2p+2q, with H = 2.
>
> The same holds with p and q exchanged.

*Proof.* A row of the picture is a height, and equal letters form a tile.

![The patterns for the 3-chain, the 4-chain and the triangle](pictures/patterns.svg)

In every tile one step is p, one is q and one goes up. For example, tile A of the triangle is 0, r, r+p, r+p+q. It goes one up in column 0, then to column p, then to column p+q. ∎

These three patterns are in Lemma 2.3 of Choi, Jung and Kim [4], parts (i), (iv) and (v), in other coordinates. Working in columns also goes back to them and to Nakamigawa. New here, as far as we know, is how the remainders mod the largest gap are split into groups. Each group has its own starting integer and its own repeating pattern, so the numbers of a group need not form one interval.

**Longer chains.** An **alternating chain** starts at any integer and adds p, q, p, q, … or q, p, q, p, … in turn. If it has n points with different remainders and n = 3, n = 4 or n ≥ 6, then n = 3a + 4b, and we can cut it into 3-chains and 4-chains.

## 3. Blocks

Put s = p + q. A **block** of width m and height h in direction p is the set of the numbers x + is + jp with 0 ≤ i < m and 0 ≤ j < h, if their remainders mod r are all different. In direction q it has jq in place of jp.

> **Lemma 2.** A block with m ≥ 2 and h ≥ 2 can be cut into 3-chains, 4-chains and triangles.

![A block of height 2 cut into chains, and blocks of height 3 with width 2 and 3](pictures/blocks.svg)

In the picture i counts to the right and j upwards. T is a triangle, the other letters are chains.

*Proof.* Take direction p. The other direction is the same with p and q exchanged. Cut the block into parts of height 2 and at most one part of height 3. In each part below, x is its first number, and i and j are counted from 0 again.

*Height 2.* The part is the alternating chain x, x+p, x+s, x+s+p, … with 2m points. As 2m ≥ 4 is even, it can be cut.

*Height 3.* Write (i, j) for x + is + jp. Cut the width into twos and at most one three, and take x and i anew for each of these.

- In width 2, (0,0), (0,1), (1,0) is the 3-chain 0, p, p+q, and (0,2), (1,1), (1,2) is the 3-chain 2p, 2p+q, 3p+q, both relative to x.
- In width 3, (0,0), (0,1), (0,2), (1,0), (1,1), (2,0) is the triangle. The other three points (1,2), (2,1), (2,2) are s+2p, 2s+p, 2s+2p, with differences q and p, so they form a 3-chain. ∎

## 4. The main case

Let p < q < r, r ≠ p + q and r not 5, 7 or 11. We split all remainders mod r into 3-chains, 4-chains and triangles. Let d be the greatest common factor of s and r, and n = r/d. As s < 2r and s ≠ r, r does not divide s, so n ≥ 2.

### Case d > 1

A common factor of p and d divides p, r and s = p + q, so it is 1. Suppose that is + jp and i's + j'p have the same remainder mod r, with 0 ≤ i, i' < n and 0 ≤ j, j' < d. Reducing mod d gives j = j'. Then i = i', because the first positive multiple of s that r divides is ns. So all nd = r remainders form one block of width n ≥ 2 and height d ≥ 2. Lemma 2 finishes this case.

### Case d = 1

Multiply all remainders by the inverse of s mod r. Then s becomes 1, p becomes some u and q becomes 1 − u. Exchanging p and q exchanges u and 1 − u. Since r divides neither p nor q, u is neither 0 nor 1. So we may assume 2 ≤ u ≤ (r+1)/2. If u = (r+1)/2, then 2u ≡ 1, so p and q have the same remainder mod r, which is impossible. Hence 2 ≤ u ≤ r/2. Put v = u − 1.

Now the remainders 0, 1, …, r − 1 stand on a circle. A block in direction p is a stack of h rows of m neighbours, each row moved by u from the one before. Direction q moves by 1 − u = −v. So, read from the last row, a stack with rows moved by v is a block too. Also, {a, a+1, a+u} and {a, a+1, a+1−u} are 3-chains. Below, a block of width 0 is left out.

**If u = 3, v = 2.** Here r ≥ 6. An interval of 4, 6 or 9 numbers, if it fits, is a block:

| Interval | Width | Height | Rows moved by |
|---|---|---|---|
| 4 numbers | 2 | 2 | v |
| 6 numbers | 3 | 2 | u |
| 9 numbers | 3 | 3 | u |

Every even number from 4 on is a sum of fours and sixes. This settles even r. For odd r take one interval of 9 and cut the remaining r − 9 numbers in the same way. This works for r = 9 and r ≥ 13. Only 7 and 11 are missing, and they are excluded.

**If u ≠ 3.** Write r = cu + t with 0 ≤ t < u, so c ≥ 2. Put 0, 1, …, r − 1 into rows of length u. Rows and places in a row are counted from 0. The picture has an example for each case. Blue and orange are blocks.

![Examples for the cases 1, 2, 3, 4a and 4b](pictures/main-case.svg)

1. **t = 0, or t ≥ 2 and u − t ≥ 2.** The places 0, …, t − 1 form a block of height c + 1. The places t, …, u − 1 form a block of height c.
2. **t = 1 and c ≥ 3.** Take the 3-chain {u−2, u−1, r−1}, with a = u − 2 and a + 1 − u ≡ −1. What is left are the places 0, …, u − 3 with height c, and the places u − 2, u − 1 in the rows 1, …, c − 1. The width u − 2 is 0 or at least 2, and c − 1 ≥ 2.
3. **t = 1 and c = 2.** Then r = 2u + 1 = 2v + 3. For u = 2 and u = 5 this is 5 and 11, excluded. For u = 4 we have r = 9 = 3v, one block of width 3 and height 3 with rows moved by v. For u ≥ 6 use rows of length v: the first three places have height 3, and the other v − 3 ≥ 2 places have height 2.
4. **t = u − 1 and u ≥ 4.** (For u = 2 this is t = 1.) Then r = Cu − 1 with C = c + 1 ≥ 3.
   - **4a. C ≥ 4.** Take the 3-chain {a, a+1, a+u} with a = (C−1)u − 2. These are the places u − 2, u − 1 of row C − 2 and the last number r − 1, which is place u − 2 of row C − 1. What is left are the places 0, …, u − 3 with height C and the places u − 2, u − 1 with height C − 2 ≥ 2.
   - **4b. C = 3.** Then r = 3u − 1 = 3v + 2. For u = 4 this is 11, excluded. For u ≥ 5 use rows of length v: the first two places have height 4, and the other v − 2 ≥ 2 places have height 3.

In every case only blocks of width and height at least 2 and 3-chains are used. Lemmas 1 and 2 give the tiling. ∎

## 5. The other cases of Theorem 1

In the first three cases p has no common factor with r. So 0, p, 2p, …, (r−1)p are all remainders mod r, once each. The columns in the pictures are 0, p or 0, p, 2p, moved by a starting number. A tile that leaves the picture at the top comes in again at the bottom, because heights are counted mod H.

![Patterns with two and three columns, for r = p+q and for q = r](pictures/special-patterns.svg)

**r = p + q.** Then r ≥ 2. Cut the list into twos and at most one three. A step q from x + p leads to x + r, so it goes one column back and one up. Each tile below has one step to the next column, one such step back, and one step up. We write (c, h) for column c at height h.

- Two columns, H = 4: {(0,0),(0,1),(1,1),(0,2)}, {(1,2),(0,3),(1,3),(1,4)}.
- Three columns, H = 8: {(0,0),(0,1),(1,1),(0,2)}, {(0,3),(0,4),(1,4),(0,5)}, {(1,0),(2,0),(2,1),(1,2)}, {(1,5),(0,6),(0,7),(1,7)}, {(2,2),(1,3),(2,3),(2,4)}, {(2,5),(1,6),(2,6),(2,7)}.

**p < q = r.** Again cut the list into twos and at most one three. Each tile has one step p and two steps up.

- Two columns, H = 2: {(0,0),(0,1),(1,1),(1,2)}.
- Three columns, H = 8: {(0,0),(0,1),(0,2),(1,2)}, {(0,3),(0,4),(0,5),(1,5)}, {(0,6),(0,7),(1,7),(1,8)}, {(1,1),(2,1),(2,2),(2,3)}, {(1,3),(1,4),(2,4),(2,5)}, {(1,6),(2,6),(2,7),(2,8)}.

**p = q < r and r ≠ 2p.** Then r ≥ 3, and the list is one alternating chain with r points. It can be cut into 3-chains and 4-chains unless r = 5. (The cases with two equal gaps were known, even for an interval: this is Nakamigawa's case k = 1.)

**p = q = r = 1.** Take four neighbours, with period 4.

**The small lists.** What is left are the lists with p < q < r, p + q ≠ r and r = 5, 7 or 11, and the lists with p = q < r = 5. These are 4 + 12 + 40 + 4 = 60 lists. The file [`small-lists.json`](small-lists.json) has a tiling for each of them, found by computer. The recorded period is 4r for 55 lists and 8r for {1,2,5}, {1,3,5}, {3,4,5}, {2,4,7} and {3,6,7}. For example, {1,3,5} even tiles the interval from 0 to 15, with the tiles {0,1,4,9}, {2,3,8,11}, {5,10,13,14} and {6,7,12,15}. This completes the proof of Theorem 1. ∎

## 6. Two different gaps

The proof uses lattice paths with k unit steps to the right and l unit steps up. Nakamigawa showed that a rectangle of m columns and some finite height can be cut into such paths if k + 1 ≤ m ≤ k + l + 1 (quoted as Proposition 6 in [5]). This implies the lemma below, by repeating the rectangle upwards and downwards. So the lemma is not new. We give a short proof for all integers, so that nothing here rests on a paper that we could not read. Its first step is not ours: the hooks are those of Kupavskii and Popova [5, proof of Lemma 8, Case 1, Figure 1], who describe that part of their argument as a slightly modified proof of Nakamigawa's theorem.

> **Lemma 3.** If k + 1 ≤ m ≤ k + l + 1, then m columns that are infinite in both directions can be cut into lattice paths with k unit steps to the right and l unit steps up.

*Proof.* Let e = m − k − 1, so 0 ≤ e ≤ l. Take a rectangle with the columns 0, …, m − 1 and the rows 0, …, e. As in [5], for 0 ≤ i ≤ e let path i start at the bottom of column i and go e − i up, k to the right and i up (in the notation of [5], k₁ = k and k₂ = e).

![Three hooks, numbered 0, 1 and 2, fill a rectangle with six columns and three rows](pictures/hooks.svg)

In row e − i the columns i, …, i + k belong to path i. A column x < i belongs to path x there, and a column x > i + k to path x − k. So these e + 1 **hooks** fill the rectangle, each cell once. Repeat this upwards and downwards.

If e = l, this is all. If not, each path still needs l − e more steps up. Give the cell in column x and row y the **time** x + y. Every step of a path takes one unit of time, so every path has one cell at each of m successive times. At every time each column has one cell. Now let time stand still: for each integer a, repeat the time am another l − e times, with every path staying in its column. Each path is present at exactly one of the times am, so it gets exactly l − e more steps up. Still, at every time each column has one cell, and every cell belongs to one path. ∎

*Proof of Theorem 2.* Take columns mod q. As p and q have no common factor, the numbers 0, p, …, (q−1)p are all remainders mod q. Suppose that q is a sum of j numbers between k + 1 and k + l + 1. Then cut this list into j runs of these lengths and tile the columns of each run with Lemma 3. A step to the right is a gap p, a step up is a gap q.

The sums of j such numbers are all integers from j(k + 1) to j(k + l + 1). The next range starts at (j + 1)(k + 1), which is k + 1 − jl more than the end of the range before. This is at most 1 if j ≥ k/l. So from j = J on there is no hole, and every q ≥ J(k + 1) works. Exchanging the roles of p and q gives the other condition. If a pair satisfies neither, then p and q are both bounded. ∎

*Proof of the corollary.* We may assume that p and q have no common factor. A number q is a sum of j numbers between k + 1 and k + l + 1 exactly if q/(k + l + 1) ≤ j ≤ q/(k + 1). So a pair is left open if there is no integer j in this range and none in the range for p with k and l exchanged. Such pairs satisfy q < k(k + 1) and p < l(l + 1). Going through them gives 56 different gap lists, including seven with p = q = 1. The file [`two-lengths.json`](two-lengths.json) has a tiling of a finite interval 0, …, L − 1 for each of them, found by computer. Moved by all multiples of L, it covers all integers. ∎

## 7. Checks

The program `check.py` tests both data files and all patterns from the definition. It also builds the tilings of Theorem 1 for every list of three positive gaps up to a chosen limit. All 374,660 lists p ≤ q ≤ r with gaps up to 130 passed. For Theorem 1 the computer is needed only for the 60 small lists. The rest of the proof can be checked by hand.

Both theorems and the corollary are also proved in Lean 4 with Mathlib, in the folder [`lean`](lean). The Lean proof follows this page, contains the data of both files, and uses only the three standard axioms of Lean.

The [README](README.md#how-ai-was-used) says how AI was used, and who contributed what. No mathematician has reviewed the work yet.

## 8. Sources

1. T. Nakamigawa, "One-dimensional tilings using tiles with two gap lengths", Graphs and Combinatorics 21 (2005), 97–105. [doi:10.1007/s00373-004-0590-z](https://doi.org/10.1007/s00373-004-0590-z)
2. A. D. Sands and S. Świerczkowski, "Decomposition of the line in isometric three-point sets", Fundamenta Mathematicae 48 (1960), 361–362. [doi:10.4064/fm-48-3-361-362](https://doi.org/10.4064/fm-48-3-361-362)
3. T. Nakamigawa, "Partitioning a cyclic group into well-dispersed subsets with a common gap sequence", Australasian Journal of Combinatorics 61 (2015), 281–287. [PDF](https://ajc.maths.uq.edu.au/download/61/ajc_v61_p281.pdf)
4. I. Choi, J. Jung and M. Kim, "On tiling the integers with 4-sets of the same gap sequence", Discrete Mathematics 341 (2018), 957–964. [doi:10.1016/j.disc.2017.12.017](https://doi.org/10.1016/j.disc.2017.12.017)
5. A. Kupavskii and E. Popova, "Tilings of ℤ with multisets of distances", Discrete Mathematics 347 (2024), 114053. [doi:10.1016/j.disc.2024.114053](https://doi.org/10.1016/j.disc.2024.114053)
6. K. Koutský and M. Sekanina, "On the decomposition of the straight line in the congruent three-point sets" (in Czech), Časopis pro pěstování matematiky 83 (1958), 317–326. [DML-CZ](https://dml.cz/handle/10338.dmlcz/108293)
