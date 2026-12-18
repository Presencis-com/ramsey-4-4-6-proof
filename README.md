# Explicit Lower Bounds `R(4, 4, 6) >= 215` and Pure-Kernel Lean 4 Proof of `R(4, 4, 6) >= 206`

This repository provides two independently verified explicit 3-colorings of complete graphs establishing new lower bounds on the classical 3-color Ramsey number $R(4, 4, 6)$ (discovered and verified December 18, 2026):

| Witness | Order $n$ | Lower Bound | Construction | Independent Verification |
|---|---:|---|---|---|
| [`witnesses/4-4-6-214-presencis.g6.txt`](witnesses/4-4-6-214-presencis.g6.txt) | **214** | **$R(4, 4, 6) \ge 215$** | Unfrozen Gaussian circulant $\mathbb{Z}[i]/(14 + 5i)$ ($K_{221}$, $i \equiv 47 \pmod{221}$) $\to$ greedy max-clique vertex pruning $\to$ Metropolis simulated annealing edge repair | Exhaustive all-vertex verification in C and standalone Python (`K4(c0) = 0`, `K4(c1) = 0`, `K6(c2) = 0`) |
| [`witnesses/4-4-6-205-presencis.g6.txt`](witnesses/4-4-6-205-presencis.g6.txt) | **205** | **$R(4, 4, 6) \ge 206$** | Exact Gaussian integer circulant $\mathbb{Z}[i]/(14 + 3i) \cong \mathbb{Z}_{205}$ ($i \equiv 132 \pmod{205}$, $|\mathrm{Aut}| \ge 410$) | **Standalone pure-kernel Lean 4.37.1 proof** ([`lean/R446_Ge206_PureKernel.lean`](lean/R446_Ge206_PureKernel.lean)) + exhaustive C & Python checks |

## Prior Art (Checked December 18, 2026)

On the [Ramsey Graph Repository (`ramseygraphs.org/mcell/4-4-6`)](https://www.ramseygraphs.org/mcell/4-4-6):

- **Machine-checked record:** `4-4-6-203-1` ($K_{203}$, proving $R(4, 4, 6) \ge 204$).
- **Latest unchecked submission:** `4-4-6-204-1` ($K_{204}$, proving $R(4, 4, 6) \ge 205$, uploaded December 17, 2026 by Will Mitchell).

Our $K_{214}$ witness improves the lower bound to **$R(4, 4, 6) \ge 215$** (+11 vertices over the machine-checked record and +10 vertices over the December 17, 2026 record). Our $K_{205}$ Gaussian circulant witness also beats both prior records while carrying a zero-dependency pure-kernel Lean 4 formal proof.

## Witness Summary & SHA-256 Checksums

- **`witnesses/4-4-6-214-presencis.g6.txt`** ($K_{214} \implies R(4, 4, 6) \ge 215$)
  - Format: standard McKay comma-separated `graph6` (`color0_g6,color1_g6,color2_g6`)
  - Edge counts: `[6707, 7343, 8741]` (sum `22,791 = C(214, 2)`)
  - Degree ranges `(min, max)`: `[(55, 71), (60, 77), (76, 87)]`
  - SHA-256: `0f657c7a8188acd8a721f364376e007ebe9fa16f1895f9d1c6489302062bd8d6`
- **`witnesses/4-4-6-205-presencis.g6.txt`** ($K_{205} \implies R(4, 4, 6) \ge 206$)
  - Format: standard McKay comma-separated `graph6`
  - Regular degrees: `[66, 66, 72]`, edge counts: `[6765, 6765, 7380]` (sum `20,910 = C(205, 2)`)
  - Color-swapping automorphism: multiplication by $132 \pmod{205}$ ($132^2 \equiv -1 \pmod{205}$) exchanges Color 0 and Color 1 and stabilizes Color 2
  - SHA-256: `da574b7b09c05038f3d633992d70351dbea9029c05e5c10f510ed4654ca98123`

## Independent Verification

### 1. Verify Both `graph6` Witnesses in Pure Python (Zero Dependencies, ~1 second)

```bash
python3 verify/verify_r446_g6.py \
  witnesses/4-4-6-205-presencis.g6.txt \
  witnesses/4-4-6-214-presencis.g6.txt
```

### 2. Verify the Pure-Kernel Lean 4.37.1 Formal Proof (`R(4, 4, 6) >= 206`, ~35 seconds)

[`lean/R446_Ge206_PureKernel.lean`](lean/R446_Ge206_PureKernel.lean) is 100% standalone (zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`):

```bash
lean lean/R446_Ge206_PureKernel.lean
```

Expected `#print axioms` output (strictly standard Lean kernel axioms):

```text
'PresencisRamsey.edgeColor_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresencisRamsey.no_mono_K4_color0' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresencisRamsey.no_mono_K4_color1' depends on axioms: [propext, Classical.choice, Quot.sound]
'PresencisRamsey.no_mono_K6_color2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

MIT License — see [`LICENSE`](LICENSE).
