# Changelog

## 2026-12-30T01:10:57Z - Initial publication

- **Summary:** Published standalone zero-import Lean `4.37.1` proof of the complete single-point induced saturation spectrum `sat*([t1] x [t2], V_2) = SAT*([t1] x [t2], V_2) = t1 + t2 - 1` and dual `sat*([t1] x [t2], Lambda_2) = SAT*([t1] x [t2], Lambda_2) = t1 + t2 - 1` for all `t1, t2 >= 1` (square corollaries `2 * t - 1`) via a bipartite spanning-tree characterization (minimum-`(x + y)` leaf deletion upper bound, safe-from-right column projection + minimum-`(q.1 + q.2)` cross-pair connectivity lower bound).
- **Changed files:** `HypergridV2_2DExact.lean`, `README.md`, `CHANGELOG.md`, `LICENSE`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- **Metrics:** `HypergridV2_2DExact.lean` (`1,048` lines, `51,814` bytes, `49` public theorems, SHA-256 `e1a9a4d0e94ba75921ef403a550fe6427467e10f4f141b7ab2bf697f64b9c365`).
- **Verification:** `lean -DautoImplicit=false HypergridV2_2DExact.lean` exit `0` (`0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`/`native_decide`); `16/16` checked theorems strictly `[propext, Classical.choice, Quot.sound]`; `SHA256SUMS.txt` verified `5/5 OK`.
