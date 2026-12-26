# No-Three-in-Line Problem for $N \le 60$ — Green's Open Problem 72 (Lean 4)

A complete, sorry-free, pure-kernel Lean 4 formalization of **`Green72.no_three_in_line_le`** from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/GreensOpenProblems/72.lean`), formalized by **Gemini Neon** and maintained by **Hong Haomiao (洪浩淼)** (`@dumbjack`).

## Theorem Statement

For every integer $3 \le N \le 60$, the maximum size `AllowedSetSize 3 N` of a subset of the $N \times N$ integer grid $\{0, \dots, N-1\}^2$ containing no three collinear points attains the pigeonhole upper bound $2N$:

```lean
namespace Green72

structure AllowedSet (k : ℕ) (N : ℕ) (s : Finset (ℕ × ℕ)) : Prop where
  is_bounded : ∀ i ∈ s, i.1 < N ∧ i.2 < N
  not_collinear : ∀ ⦃t : Finset (ℕ × ℕ)⦄, t ⊆ s → t.card = k →
    ¬ Collinear ℝ ({r | ∃ i ∈ t, r = ((↑i.1 : ℝ), (↑i.2 : ℝ))} : Set (ℝ × ℝ))

noncomputable def AllowedSetSize (k : ℕ) (N : ℕ) : ℕ :=
  sSup {r | ∃ s, r = s.card ∧ AllowedSet k N s}

def NoKInLineFor (k : ℕ) (N : ℕ) : Prop :=
  AllowedSetSize k N = (k - 1) * N

theorem no_three_in_line_le {N : ℕ} (hN : 3 ≤ N) (hN' : N ≤ 60) :
    NoKInLineFor 3 N

end Green72
```

## Proof Architecture

Instead of checking $O(N^3)$ triples per grid size (which would require $> 280{,}000$ triple checks at $N = 60$ alone) or relying on `native_decide`, we verify all 58 configurations ($3 \le N \le 60$) **inside the pure Lean 4 kernel** (`rfl`, zero `native_decide`, strictly 3 standard axioms) in $O(N^2 \log N)$ arithmetic operations per $N$:

1. **`Green72/Verifier.lean` (437 lines)** — Pure-`ℕ` strict `(y, x)`-lexicographic order `lexLt` and upper-half-plane strict angular order `angLt a b c` (equivalent to positive 2D cross product $(b_x - a_x)(c_y - a_y) - (c_x - a_x)(b_y - a_y) > 0$), proved transitive on upper-half-plane rays. For each anchor point $a$, all lexicographically subsequent points are inserted into a strict angular binary search tree (`AngTree`), rejecting any collinear duplicate slope; `checkConfig_sound` proves soundness all the way to `¬ Collinear ℝ` on `ℝ × ℝ`.
2. **`Green72/Data1.lean` – `Green72/Data8.lean` (424 lines total)** — 58 explicit $2N$-point configurations for $3 \le N \le 60$ sourced from Achim Flammenkamp's No-Three-in-Line database (including the 2026 record solutions through $N = 60$ by Thomas Prellberg, Mitchell Riley, Achim Flammenkamp, et al.), each kernel-verified via `rfl`.
3. **`Solution.lean` (144 lines)** — Combines the column-pigeonhole upper bound `AllowedSetSize 3 N ≤ 2 * N` with the 58 kernel-verified lower-bound witnesses to prove `Green72.no_three_in_line_le`.
4. **`Challenge.lean` (44 lines)** — Standalone target statement matching `google-deepmind/formal-conjectures`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution` and `Green72.*`
- **Axioms**: `#print axioms Green72.no_three_in_line_le` reports strictly `[propext, Classical.choice, Quot.sound]` (no `Lean.ofReduceBool` / `native_decide`)
- **Statement equivalence**: `set_option pp.all true` comparison of `Green72.AllowedSet`, `Green72.AllowedSetSize`, `Green72.NoKInLineFor`, and `@Green72.no_three_in_line_le` between `Challenge` and `Solution` has **0 diff**

```bash
lake build Challenge Solution
```

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **Problem**: H. E. Dudeney (1917), *Amusements in Mathematics*, Problem 317; Ben Green, *100 Open Problems*, Problem 72
- **Configurations Source**: [Achim Flammenkamp's No-Three-in-Line Database](https://wwwhomes.uni-bielefeld.de/achim/no3in/) (solutions for $N \le 60$ by A. Flammenkamp, T. Prellberg, M. Riley, et al.)
- **Problem Statement Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/GreensOpenProblems/72.lean`)
- **License**: Apache-2.0
