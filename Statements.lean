import CCReport

/-!
# Statements & Axiom Audit for *Counting monotonic subsequences in a data stream*

This file checks every headline theorem from:
  Ashish Bora, Abhishek Sinha, Harshal Priyadarshi,
  "Counting monotonic subsequences in a data stream"
and audits all axioms used via `#print axioms`.

Expected result: 0 errors, 0 warnings, 0 `sorry`s, and standard axioms only
(subset of `[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool` / `Lean.trustCompiler`).
-/

open CCReport

-- Section 2 & Appendix 7.1: Disjointness Identity & Theorem 2.1
#check @invCount_disjointness_exact
#check @disjoint_iff_invCount_identity
#check @theorem_2_1_deterministic
#check @streamingToDisjProtocol
#check @theorem_2_1_randomized

-- Section 2 & Appendix 7.2: Binomial Inversion & Theorem 2.2
#check @binomial_inversion
#check @decCount_append_descTail
#check @appendix_7_2_k3
#check @invCount_via_kDec
#check @theorem_2_2_deterministic
#check @kDecToInvZeroErr
#check @theorem_2_2_randomized

-- Section 4: Diaconis–Graham Theorem & Approximate Inversion Counting
#check @diaconis_graham
#check @footrule_eq_zero_iff
#check @footrule_triangle
#check @kendallTau_eq_zero_iff
#check @permInversions_eq_global_add_local
#check @globalInv_eq_right_bucket_stream_sum
#check @approxInv_add_missed
#check @approxInv_le_permInversions
#check @missedLocalInv_bound

-- Section 5: 3-dec-count Analysis, Counterexample, and "Zero or Not" DP
#check @permK3_four_way_partition
#check @recursive_counting_omega_n
#check @halfShiftPerm_k3_zero
#check @halfShiftPerm_inversions
#check @halfShiftPerm_footrule
#check @zeroOrNotRun_invariant
#check @zeroOrNot_correct

-- Section 6: Properties of K₃(σ, τ)
#check @swap01Perm_ne_id
#check @swap01Perm_k3_zero
#check @k3Count_not_metric
#check @k3Count_le_n_mul_kendallTau
#check @no_multiplicative_bound_K_by_K3

-- Axiom Audit (every headline declaration)
#print axioms invCount_disjointness_exact
#print axioms disjoint_iff_invCount_identity
#print axioms theorem_2_1_deterministic
#print axioms streamingToDisjProtocol
#print axioms theorem_2_1_randomized
#print axioms binomial_inversion
#print axioms decCount_append_descTail
#print axioms appendix_7_2_k3
#print axioms invCount_via_kDec
#print axioms theorem_2_2_deterministic
#print axioms kDecToInvZeroErr
#print axioms theorem_2_2_randomized
#print axioms diaconis_graham
#print axioms footrule_eq_zero_iff
#print axioms footrule_triangle
#print axioms kendallTau_eq_zero_iff
#print axioms permInversions_eq_global_add_local
#print axioms globalInv_eq_right_bucket_stream_sum
#print axioms approxInv_add_missed
#print axioms approxInv_le_permInversions
#print axioms missedLocalInv_bound
#print axioms permK3_four_way_partition
#print axioms recursive_counting_omega_n
#print axioms halfShiftPerm_k3_zero
#print axioms halfShiftPerm_inversions
#print axioms halfShiftPerm_footrule
#print axioms zeroOrNotRun_invariant
#print axioms zeroOrNot_correct
#print axioms k3Count_not_metric
#print axioms k3Count_le_n_mul_kendallTau
#print axioms no_multiplicative_bound_K_by_K3
