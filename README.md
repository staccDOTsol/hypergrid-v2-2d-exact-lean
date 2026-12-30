> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Single-Point Saturation Spectrum for `V_2` and `Lambda_2` in 2D Hypergrids (`[t1] x [t2]`)

Standalone, zero-import, zero-Mathlib Lean 4 (`v4.37.1`, `-DautoImplicit=false`) proof establishing the **complete single-point induced saturation spectrum** (`sat* = SAT*`) for both the 3-element fork poset `V_2` and its order dual `Lambda_2` in every 2-dimensional hypergrid `[t1] x [t2]` (`t1, t2 >= 1`):

```text
sat*([t1] x [t2], V_2)      = SAT*([t1] x [t2], V_2)      = t1 + t2 - 1   for all t1 >= 1, t2 >= 1
sat*([t]^2, V_2)            = SAT*([t]^2, V_2)            = 2 * t - 1     for all t >= 1
sat*([t1] x [t2], Lambda_2) = SAT*([t1] x [t2], Lambda_2) = t1 + t2 - 1   for all t1 >= 1, t2 >= 1
sat*([t]^2, Lambda_2)       = SAT*([t]^2, Lambda_2)       = 2 * t - 1     for all t >= 1
```

Every duplicate-free induced-`V_2`-saturated (resp. induced-`Lambda_2`-saturated) subset `F` of `[t1] x [t2]` is the edge set of a **spanning tree** of the complete bipartite graph `K_{t1, t2}` and therefore has exact cardinality `t1 + t2 - 1`. This extends the exact `sat*([t]^n, V_2) = (t - 1) * n + 1` result to rectangular 2D grids `[t1] x [t2]` and proves the entire spectrum `sat* = SAT*` (in contrast to `n >= 3`, where `sat*([2]^3, V_2) = 4 < 5`).

## Main Theorems (`HypergridV2_2DExact.lean`)

- `HypergridV2_2DExact.sat_grid2_V2_exact`:
  For all `t1 >= 1` and `t2 >= 1`, `canonChain2 t1 t2` is duplicate-free and induced-`V_2`-saturated of exact size `t1 + t2 - 1`, and every duplicate-free induced-`V_2`-saturated subset `F` of `[t1] x [t2]` satisfies `F.length = t1 + t2 - 1`.
- `HypergridV2_2DExact.sat_grid_sq_V2_exact`:
  Square hypergrid corollary `sat*([t]^2, V_2) = SAT*([t]^2, V_2) = 2 * t - 1` for all `t >= 1`.
- `HypergridV2_2DExact.sat_grid2_Lambda2_exact`, `HypergridV2_2DExact.sat_grid_sq_Lambda2_exact`:
  Order-dual single-point spectrum theorems for `Lambda_2` via coordinate reversal `revPt`.
- `HypergridV2_2DExact.v2_free_support_le`, `HypergridV2_2DExact.v2_free_length_le`:
  Every duplicate-free induced-`V_2`-free subset `F` of `[t1] x [t2]` satisfies `F.length <= t1 + t2 - 1`.
- `HypergridV2_2DExact.top_mem_of_V2Sat`, `HypergridV2_2DExact.empty_col_has_free_pt`, `HypergridV2_2DExact.grid2_hit_every_col`, `HypergridV2_2DExact.grid2_hit_every_row`, `HypergridV2_2DExact.grid2_bipartite_connected`, `HypergridV2_2DExact.grow_spanning_edges`, `HypergridV2_2DExact.sat_grid2_V2_ge`:
  Every induced-`V_2`-saturated subset hits every column and row and induces a connected bipartite graph on `[t1] + [t2]`, yielding `t1 + t2 - 1 <= F.length`.

## Proof Overview

1. **Existence (`canonChain2`):** The L-shaped maximal chain `{(x, 0) : x < t1} union {(t1 - 1, y) : 0 < y < t2}` has exact cardinality `t1 + t2 - 1`, is `V_2`-free, and every missing point `(x, y)` satisfies `x < t1 - 1` and `y > 0`, forming an induced `V_2` with `(0, 0)` and `(t1 - 1, 0)`.
2. **Upper bound (`v2_free_support_le`, `v2_free_length_le`):** By induction on `|F|`, pick `p = (x, y) in F` minimizing `x + y`. Then either no other point of `F` shares column `x` or no other point shares row `y` (otherwise `(x, y) < (x, y'), (x', y)` forms an induced `V_2`). Deleting `p` reduces the active column + row support by at least `1`.
3. **Lower bound (`sat_grid2_V2_ge`):**
   - `top = (t1 - 1, t2 - 1)` lies in every induced-`V_2`-saturated family `F`.
   - If column `c` is empty, let `ys in [t2]` maximize `y` among those safe from right-side witnesses (no `a in F_<`, `w in F_>` with `a < (c, y)`, `a < w`, `w.2 < y`); then `(c, ys)` is `V_2`-free in `F`. Row coverage follows by coordinate swap symmetry.
   - If `F subset (A1 x A2) union (B1 x B2)` for a nontrivial bipartition `[t1] = A1 + B1`, `[t2] = A2 + B2`, pick a comparable cross-pair `(p, q)` in `F` with `p < q` minimizing `q.1 + q.2` and then maximizing `p.2`; then `Z = (q.1, p.2)` is mixed (`Z not in F`) and `V_2`-free in `F`.
   - `grow_spanning_edges` yields `t1 + t2 - 1 <= F.length`.
4. **Duality (`revPt`):** Reversing both coordinates `(x, y) -> (t1 - 1 - x, t2 - 1 - y)` transforms `V_2` into `Lambda_2` while preserving cardinality and saturation.

## Verification

Tested on Lean `4.37.1` (`arm64-apple-darwin24.6.0`):

```bash
lean -DautoImplicit=false HypergridV2_2DExact.lean
```

- Exit code `0`, `0` errors, `0` warnings.
- `0` imports (zero Mathlib, zero Std), `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `1,048` lines, `51,814` bytes, `49` theorems (`49` public).
- SHA-256 (`HypergridV2_2DExact.lean`): `e1a9a4d0e94ba75921ef403a550fe6427467e10f4f141b7ab2bf697f64b9c365`.

Axiom check (`16/16` checked theorems, `AX_RC=0`, all strictly `[propext, Classical.choice, Quot.sound]`):

`canonChain2_length`, `canonChain2_nodup`, `canonChain2_isGrid2V2Sat`, `v2_free_support_le`, `v2_free_length_le`, `top_mem_of_V2Sat`, `empty_col_has_free_pt`, `grid2_hit_every_col`, `grid2_hit_every_row`, `grid2_bipartite_connected`, `grow_spanning_edges`, `sat_grid2_V2_ge`, `sat_grid2_V2_exact`, `sat_grid_sq_V2_exact`, `sat_grid2_Lambda2_exact`, `sat_grid_sq_Lambda2_exact`.

## Author & Attribution

Author: Jarett Dunn (`@staccoverflow`).

Prior context: induced poset saturation in hypergrids (`arXiv:2604.12641`, Ciceksiz, Falgas-Ravry, Lato, and Sharifzadeh, Apr 2026).

## Scope Note

This repository proves the complete single-point saturation spectrum `sat* = SAT* = t1 + t2 - 1` for `V_2` and `Lambda_2` on all 2D hypergrids `[t1] x [t2]` (`t1, t2 >= 1`). General `V_k` (`k >= 3`) on `[t1] x [t2]` and maximum saturation `SAT*` on higher-dimensional grids (`n >= 3`) are not proved in this file.

## License

MIT License. See [LICENSE](LICENSE).
