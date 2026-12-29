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

-- Track 1 (RES-CC-DG3): Higher-Order Diaconis–Graham Bounds via Distance to A_321
#check @permK3_le_n_sub_two_mul_kendallTau
#check @permK3_le_n_sub_two_mul_footrule
#check @rhoNear_k3_zero
#check @rhoPerm_k3
#check @rhoPerm_kendallTau_near
#check @rhoPerm_footrule_near
#check @sigmaPerm_k3_eq_one
#check @sigmaPerm_footrule_lower_bound
#check @sigmaPerm_kendallTau_lower_bound
#check @no_diaconis_graham_for_k3

-- Track 2 (RES-CC-3DEC-APPROX): Ω((1/ε) log(ε n)) 1-Pass (1+ε)-Approximation Lower Bound
#check @dec3Count_append_query
#check @halfShiftBlock_invCount
#check @halfShiftBlock_dec3Count
#check @blockStream_dec3_zero
#check @blockStream_query
#check @geoSpec_tail_lt
#check @approx_3dec_deterministic_lower_bound
#check @approx3DecToAugIndex
#check @approx_3dec_randomized_lower_bound

-- Cross-Area Bridge: Exact k-Chain Supersaturation, RSK Tail Mass, and Phase Transition
#check @sum_binom_ge_bal
#check @chain_partition_binom_ge_phi
#check @decCount_ge_sum_binom_of_dec_coloring
#check @turan_patience_supersaturation
#check @linear_removal_lemma
#check @greene_kleitman_chain_supersaturation
#check @blockBalancedStream_length
#check @blockBalancedStream_nodup
#check @blockBalancedStream_decCount
#check @phi_phase_transition_linear
#check @phi_phase_transition_strict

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
#print axioms permK3_le_n_sub_two_mul_kendallTau
#print axioms permK3_le_n_sub_two_mul_footrule
#print axioms rhoNear_k3_zero
#print axioms rhoPerm_k3
#print axioms rhoPerm_kendallTau_near
#print axioms rhoPerm_footrule_near
#print axioms sigmaPerm_k3_eq_one
#print axioms sigmaPerm_footrule_lower_bound
#print axioms sigmaPerm_kendallTau_lower_bound
#print axioms no_diaconis_graham_for_k3
#print axioms dec3Count_append_query
#print axioms halfShiftBlock_invCount
#print axioms halfShiftBlock_dec3Count
#print axioms blockStream_dec3_zero
#print axioms blockStream_query
#print axioms geoSpec_tail_lt
#print axioms approx_3dec_deterministic_lower_bound
#print axioms approx3DecToAugIndex
#print axioms approx_3dec_randomized_lower_bound
#print axioms sum_binom_ge_bal
#print axioms chain_partition_binom_ge_phi
#print axioms decCount_ge_sum_binom_of_dec_coloring
#print axioms turan_patience_supersaturation
#print axioms linear_removal_lemma
#print axioms greene_kleitman_chain_supersaturation
#print axioms blockBalancedStream_length
#print axioms blockBalancedStream_nodup
#print axioms blockBalancedStream_decCount
#print axioms phi_phase_transition_linear
#print axioms phi_phase_transition_strict
