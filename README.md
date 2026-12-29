# Monotonic Subsequences in a Data Stream — Lean 4 Formalization

Zero-dependency Lean 4 (`v4.23.0`) formalization of all theoretical results in:

> **Counting monotonic subsequences in a data stream**  
> Ashish Bora, Abhishek Sinha, Harshal Priyadarshi  
> Paper (patched version incorporating the audit fixes below): [report.pdf](https://ashishbora.github.io/assets/projects/cc/report.pdf)

## Build & Verification

```bash
lake build
lake env lean Statements.lean
```

All proofs compile with **0 errors, 0 warnings, 0 `sorry`s**, and **standard axioms only** (subsets of `[propext, Classical.choice, Quot.sound]`; zero `Lean.ofReduceBool` / `Lean.trustCompiler`).

## Paper-to-Lean Mapping

| Paper Section / Result | Lean Declaration | Module | Status |
|---|---|---|---|
| **Sec 1–2**: $`k`$-dec-count, inversions ($`2`$-dec), $`3`$-dec | `decCount`, `invCount`, `dec3Count` | `CCReport/Defs.lean` | Unconditional |
| **App 7.1**: Exact sorted-stream inversion identity $`N_1 + N_2 + |x \cap y| = |x||y|`$ | `invCount_disjointness_exact` | `CCReport/Disjointness.lean` | Unconditional |
| **App 7.1**: Disjointness iff $`\binom{|x|+|y|}{2}`$ identity | `disjoint_iff_invCount_identity` | `CCReport/Disjointness.lean` | Unconditional |
| **Thm 2.1 (Deterministic)**: $`\min(\lfloor t/2\rfloor, \lfloor n/2\rfloor) \le 2M`$ ($`\Omega(n)`$ space) | `theorem_2_1_deterministic` | `CCReport/Disjointness.lean` | Unconditional (via $`2^k`$ fooling set) |
| **App 7.1**: Zero-error randomized reduction $`R_0(\mathrm{DISJ}^n_k) \le 2M + \lfloor\log_2(k^2)\rfloor + 1`$ | `streamingToDisjProtocol` | `CCReport/Disjointness.lean` | Unconditional |
| **Thm 2.1 (Randomized)**: $`\Omega(n)`$ space lower bound for exact 2-dec-count | `theorem_2_1_randomized` | `CCReport/Disjointness.lean` | Bridge hypothesis: Håstad–Wigderson [8] |
| **App 7.2**: Exact binomial inversion on $`\mathbb{Z}`$ | `binomial_inversion` | `CCReport/KDecLowerBound.lean` | Unconditional |
| **App 7.2**: Appending decreasing tail expansion | `decCount_append_descTail` | `CCReport/KDecLowerBound.lean` | Unconditional |
| **App 7.2 ($`k=3`$)**: $`\mathrm{dec}_3(S \mathbin{+\!+} [0]) = \mathrm{dec}_3(S) + \mathrm{inv}(S)`$ | `appendix_7_2_k3` | `CCReport/KDecLowerBound.lean` | Unconditional |
| **App 7.2 (All $`k \ge 2`$)**: Recovering $`\mathrm{inv}(S)`$ via order-$`(k-2)`$ finite differences | `invCount_via_kDec` | `CCReport/KDecLowerBound.lean` | Unconditional (repairs paper's $`k \ge 4`$ gap) |
| **Thm 2.2 (Deterministic, all $`k \ge 2`$)**: $`\Omega(n)`$ space lower bound for exact $`k`$-dec-count | `theorem_2_2_deterministic` | `CCReport/KDecLowerBound.lean` | Unconditional |
| **Thm 2.2 (Randomized, all $`k \ge 2`$)**: Reduction & $`\Omega(n)`$ lower bound | `kDecToInvZeroErr`, `theorem_2_2_randomized` | `CCReport/KDecLowerBound.lean` | Bridge hypothesis: Håstad–Wigderson [8] |
| **Sec 4.1**: Diaconis–Graham Theorem $`K(\sigma, \tau) \le F(\sigma, \tau) \le 2K(\sigma, \tau)`$ | `diaconis_graham` | `CCReport/MetricsAndApprox.lean` | Unconditional (proved from scratch) |
| **Sec 4.1 / 6.1**: Metric properties of $`F`$ and $`K`$ | `footrule_eq_zero_iff`, `footrule_triangle`, `kendallTau_eq_zero_iff` | `CCReport/MetricsAndApprox.lean` | Unconditional |
| **Sec 4**: Exact global + local bucket decomposition of inversions | `permInversions_eq_global_add_local` | `CCReport/MetricsAndApprox.lean` | Unconditional |
| **Sec 4**: Exactness of right-bucket streaming global counter | `globalInv_eq_right_bucket_stream_sum` | `CCReport/MetricsAndApprox.lean` | Unconditional (fixes "left" typo) |
| **Sec 4.2**: Sliding-window buffer $`(1-\epsilon)`$-approximation bound $`(c-1)\cdot\mathrm{missed} \le 4K(\sigma)`$ | `approxInv_add_missed`, `approxInv_le_permInversions`, `missedLocalInv_bound` | `CCReport/MetricsAndApprox.lean` | Unconditional |
| **Sec 5**: 4-way bucket classification of $`K_3(\sigma)`$ | `permK3_four_way_partition` | `CCReport/K3Analysis.lean` | Unconditional |
| **Sec 5.2**: Recursive bucket counting $`\Omega(n)`$ space lower bound | `recursive_counting_omega_n` | `CCReport/K3Analysis.lean` | Unconditional |
| **Sec 5.3**: Counterexample $`\sigma_m = (m+1,\dots,2m,1,\dots,m)`$ with $`K_3=0, K=m^2, F=2m^2`$ | `halfShiftPerm_k3_zero`, `halfShiftPerm_inversions`, `halfShiftPerm_footrule` | `CCReport/K3Analysis.lean` | Unconditional |
| **Sec 5.4**: "Zero or Not" $`O(k \log n)`$-space deterministic DP algorithm & correctness | `zeroOrNotRun_invariant`, `zeroOrNot_correct` | `CCReport/K3Analysis.lean` | Unconditional |
| **Sec 6.1**: $`K_3`$ is not a metric (via adjacent transposition $`(2,1,3,\dots,n)`$) | `swap01Perm_ne_id`, `swap01Perm_k3_zero`, `k3Count_not_metric` | `CCReport/K3Analysis.lean` | Unconditional |
| **Sec 6.2**: $`K_3(\sigma, \tau) \le n \cdot K(\sigma, \tau)`$ and no multiplicative lower bound | `k3Count_le_n_mul_kendallTau`, `no_multiplicative_bound_K_by_K3` | `CCReport/K3Analysis.lean` | Unconditional |
| **New (Track 1)**: Sharp upper bound $`K_3(\sigma) \le (n-2) K(\sigma, \tau)`$ for all $`\tau \in \mathcal{A}_{321}`$ | `permK3_le_n_sub_two_mul_kendallTau`, `permK3_le_n_sub_two_mul_footrule` | `CCReport/DiaconisGraham3.lean` | Unconditional |
| **New (Track 1)**: Tightness of $`n-2`$ via $`\rho_m = (2,\dots,m+1,1,0)`$ ($`K_3=n-2, d_K=1, d_F=2`$) | `rhoPerm_k3`, `rhoPerm_kendallTau_near`, `rhoPerm_footrule_near` | `CCReport/DiaconisGraham3.lean` | Unconditional |
| **New (Track 1)**: Linear impossibility of Diaconis–Graham for $`K_3`$ via $`\sigma_m`$ ($`K_3=1, d_F \ge m+2, 2 d_K \ge m+2`$) | `sigmaPerm_k3_eq_one`, `sigmaPerm_footrule_lower_bound`, `sigmaPerm_kendallTau_lower_bound`, `no_diaconis_graham_for_k3` | `CCReport/DiaconisGraham3.lean` | Unconditional |
| **New (Track 2)**: Block-stream query identity & exact geometric tail bound | `dec3Count_append_query`, `blockStream_dec3_zero`, `blockStream_query`, `geoSpec_tail_lt` | `CCReport/ApproxLowerBound.lean` | Unconditional |
| **New (Track 2)**: Deterministic 1-pass $`(1+\frac{1}{2B})`$-approx lower bound $`M \ge B \cdot L = \Omega(\frac{1}{\epsilon}\log(\epsilon n))`$ | `approx_3dec_deterministic_lower_bound` | `CCReport/ApproxLowerBound.lean` | Unconditional |
| **New (Track 2)**: 1-way Augmented Index reduction & randomized $`\Omega(\frac{1}{\epsilon}\log(\epsilon n))`$ bound | `approx3DecToAugIndex`, `approx_3dec_randomized_lower_bound` | `CCReport/ApproxLowerBound.lean` | Bridge: 1-way AugIndex |
| **New (Cross-Area)**: Discrete convexity & exact block minimization $`\sum \binom{b_i}{k} \ge \mathrm{bal}(N,k,q)`$, $`\ge \Phi(n,k,L)`$ | `sum_binom_ge_bal`, `chain_partition_binom_ge_phi` | `CCReport/Supersaturation.lean` | Unconditional |
| **New (Cross-Area, Thm A)**: Generalized Turán–Patience supersaturation $`\mathrm{dec}_k(S) \ge \mathrm{bal}(n,k,L_1)`$ (all $`k \ge 2`$) | `turan_patience_supersaturation` | `CCReport/Supersaturation.lean` | Unconditional |
| **New (Cross-Area, Thm B)**: Linear removal lemma / RSK tail mass bound $`R_k(S) = n - \mathrm{LIS}_{k-1}(S) \le \mathrm{dec}_k(S)`$ | `linear_removal_lemma` | `CCReport/Supersaturation.lean` | Unconditional |
| **New (Cross-Area, Thm C1)**: Greene–Kleitman chain-partition supersaturation $`\mathrm{dec}_k(S) \ge \Phi(n,k,L)`$ | `greene_kleitman_chain_supersaturation` | `CCReport/Supersaturation.lean` | Unconditional |
| **New (Cross-Area, Thm C2)**: Explicit block-balanced extremal stream $`\beta_{n,k,L}`$ achieving $`\mathrm{dec}_k = \Phi(n,k,L)`$ | `blockBalancedStream_length`, `blockBalancedStream_nodup`, `blockBalancedStream_decCount` | `CCReport/Supersaturation.lean` | Unconditional |
| **New (Cross-Area, Thm D)**: Exact phase transition at $`r = \lfloor n/k \rfloor`$ ($`\Phi(n,k,n-r) = r \iff r \le \lfloor n/k \rfloor`$) | `phi_phase_transition_linear`, `phi_phase_transition_strict` | `CCReport/Supersaturation.lean` | Unconditional |

## Mathematical Audit Findings (Repaired in Lean & Patched Report)

1. **Appendix 7.2 ($`k \ge 4`$ gap):** The original report proves the reduction only for $`k = 3`$ (appending one $`0`$ and subtracting) and states that larger $`k`$ "follows along similar lines." Appending $`k-2`$ decreasing elements actually yields $`\sum_{j=0}^{k-2} \binom{k-2}{j} \mathrm{dec}_{k-j}(S)`$, mixing intermediate counts for $`k \ge 4`$. We repair this rigorously via exact binomial inversion (`binomial_inversion`, `invCount_via_kDec`), proving Theorem 2.2 for all $`k \ge 2`$.
2. **Appendix 7.1 (odd $`t`$ & prose direction slip):** The original proof writes $`t/2`$ as if $`t`$ were always even, and its prose swaps "smaller" and "greater" when explaining $`N_1 + \binom{|x|}{2}`$ (though the displayed identity is correct). Our formalization handles arbitrary even/odd $`t`$ via padding with $`n-1`$ (which preserves `decCount k` for all $`k \ge 2`$) and proves the stronger exact identity `invCount_disjointness_exact`.
3. **Section 4 (bucket direction typo):** Page 3 originally instructed adding counts from buckets "to the **left** of $`d`$" when updating the global inversion counter. Earlier elements forming inversions with $`p`$ are strictly greater than $`p`$, hence lie in buckets to the **right** ($`d' > d`$). `globalInv_eq_right_bucket_stream_sum` formalizes and proves the corrected right-bucket sum.
