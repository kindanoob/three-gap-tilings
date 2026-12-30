# Every multiset of three gaps tiles the integers

[![DOI](https://zenodo.org/badge/github/1517083059.svg)](https://doi.org/10.5281/zenodo.25766527)

DOI of version 1.0.0: [10.5281/zenodo.25766528](https://doi.org/10.5281/zenodo.25766528). DOI of all versions: [10.5281/zenodo.25766527](https://doi.org/10.5281/zenodo.25766527).

Take three distances, for example 1, 3 and 5. A **tile** is a set of four integers whose neighbours are 1, 3 and 5 apart, **in any order**. Can such tiles cover all integers, each exactly once?

![Four tiles with the gaps 1, 3 and 5 cover the numbers 0 to 15](example.svg)

Here four tiles cover 0 to 15, each number once. So copies of this block cover all integers. For every choice of three distances there is a tiling of all integers. Whether it can always be built from such a block of consecutive integers is not known.

> **Theorem 1.** For all positive integers p, q, r the integers can be partitioned into 4-point sets whose successive gaps are p, q, r in some order. The partition can be chosen so that it repeats after 8·max(p, q, r).

In 2005 [Tomoki Nakamigawa](https://doi.org/10.1007/s00373-004-0590-z) asked whether every list of gaps, of any length, can tile all integers. The question, as later papers quote it, does not mention a period: the bound 8·max(p, q, r) is an addition. Lists with one or two gaps were known to work. Three gaps were the first open case.

> **Theorem 2.** Let k, l, p, q be positive integers, where p and q have no common factor. Lists with k gaps p and l gaps q work if q ≥ (k+1)·⌈k/l⌉ or p ≥ (l+1)·⌈l/k⌉, where ⌈ ⌉ means rounded up. So for fixed k and l only finitely many such pairs p, q remain.
>
> **Corollary.** If 1 ≤ k, l ≤ 4, all positive integers p and q work, even with a common factor.

**[Read the proof: PROOF.md](PROOF.md)**, in words and with pictures

**The idea.** Sort the integers into columns by their remainder after division by the largest gap r. A step by r then stays in its column and goes one up. The columns can be split into small groups, and each group has a simple repeating tiling.

## What has been checked, and what has not

- **Both theorems and the corollary are proved in Lean 4**, a program that checks proofs. The Lean proof assumes nothing beyond Lean's three standard axioms. It is in the folder [`lean`](lean).
- The proof of Theorem 1 can be checked by hand, except for 60 small lists without a common factor, with largest gap 5, 7 or 11. Their tilings are in `small-lists.json`.
- `check.py` builds the tilings of the proof and tests them from the definition. All 374,660 lists p ≤ q ≤ r with gaps up to 130 passed.
- Searches on 28 and 29 December 2026 found no earlier proof of Theorem 1. We could read only the abstract of Nakamigawa's 2005 paper. Nakamigawa's [2015 paper](https://ajc.maths.uq.edu.au/download/61/ajc_v61_p281.pdf) says that the problem is open even for sets of four points. If you know an earlier proof, please open an issue and I will correct this page.

## How AI was used

This repository was developed under my direction with extensive assistance from AI.

- **Claude (Anthropic)** found the proofs, wrote the Python programs and the Lean proof, searched for earlier work, and drafted the texts and pictures.
- **OpenAI Codex** checked the proofs and the check program in three rounds, with its own programs. It contributed the period 8·max(p, q, r) in Theorem 1, the tilings in the two data files and the present bound in Theorem 2. It also traced the three patterns to the work of Choi, Jung and Kim. The short proof of Lemma 3 and the Lean proof came after the first two rounds. In the third it checked Lemma 3, compared the Lean statements with the text, built the Lean project, and pointed out that the hooks in Lemma 3 are in the paper of Kupavskii and Popova.
- **I** chose the problem from a list of candidates, supplied the journal version of the article by Choi, Jung and Kim, ran the Codex checks, asked for the Lean proof and decided how the work is published.
- After publication, a separate session of Claude reviewed this repository, with its own test programs and a second Lean kernel (nanoda). It found no error and nine points of wording, which have been corrected.

I read the formal problem statement and the proof, ran `check.py` and looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository.

The mathematics is checked by machine:

- `lake build` in the folder `lean` checks Theorem 1 with its period, Theorem 2 and the corollary, for all numbers they speak about.
- `python check.py` checks the seven patterns, the two data files and the finished tilings for every list of three positive gaps up to a limit. It tests examples and does not replace the proof.

Neither of them checks what we say about earlier work. No mathematician has reviewed it yet.

## What was known before, and what stays open

- [Choi, Jung and Kim](https://doi.org/10.1016/j.disc.2017.12.017) (2018) proved the case r ≥ 63·max(p, q)², even for a finite interval. The three small patterns in our proof are in their paper.
- The hooks that start the proof of Lemma 3 are in Figure 1 of the paper by Kupavskii and Popova below. Theorem 2 uses that lemma.
- For two different gaps, Nakamigawa proved several cases, also for a finite interval, and conjectured that an interval always works. For p and q without a common factor, Theorem 2 removes a factor p from two of Nakamigawa's conditions and so adds new cases, but only for tilings of all integers. Some of Nakamigawa's cases are not covered by our bounds. Theorem 2 does not prove the conjecture.
- [Kupavskii and Popova](https://doi.org/10.1016/j.disc.2024.114053) (2024) proved cases with more different gaps, if the gaps grow fast enough and the numbers of repetitions satisfy a condition.
- Open: does every list of three gaps tile a finite interval? What about four or more gaps with at least three different values? For two different gaps with k > 4 or l > 4, we do not settle all p and q: for each such k and l, Theorem 2 leaves at most finitely many pairs without a common factor, and some of these are covered by Nakamigawa's results. The conjecture about finite intervals is open as far as we know.

## Check it yourself

You need Python 3.8 or newer and nothing else. Open a terminal in this folder and run:

```
python check.py
```

It takes about 15 seconds and ends with `ALL CHECKS PASSED`. It tests the seven patterns for three gaps, both data files and the tilings for every list 1 ≤ p ≤ q ≤ r ≤ 60. It also tries more than 500 damaged copies of its input, among them empty and incomplete ones, and makes sure that each is rejected. `python check.py 130` goes up to 130 and takes about 5 minutes.

To see a tiling for your own three gaps:

```
python tilings.py 5 19 31
```

To check the Lean proof, see [`lean/README.md`](lean/README.md).

## Files

| File | What it is |
|---|---|
| `PROOF.md`, `pictures/` | The theorems and their proofs, in words and with pictures |
| `check.py` | The tests |
| `tilings.py` | Builds a tiling for any three gaps |
| `small-lists.json` | Tilings for the 60 small lists |
| `two-lengths.json` | Tilings for the 56 lists with k, l ≤ 4 that the proof of the corollary leaves to the computer |
| `lean/` | The proof in Lean 4 |
| `example.svg` | The picture above |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
