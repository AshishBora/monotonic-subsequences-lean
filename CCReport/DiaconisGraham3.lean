import CCReport.Defs
import CCReport.MetricsAndApprox
import CCReport.K3Analysis

/-!
# Track 1 (RES-CC-DG3): Higher-Order Diaconis–Graham Bounds via Distance to A_321

Formalizes the complete bidirectional relationship between `permK3 σ` and distance to the
set `A_321 = {τ : Perm n | permK3 τ = 0}` of 321-avoiding permutations:

1. **Sharp Universal Upper Bound (`permK3_le_n_sub_two_mul_kendallTau`)**:
   For every `σ : Perm n` (`n ≥ 3`) and every `τ : Perm n` with `permK3 τ = 0`,
   `permK3 σ ≤ (n - 2) * kendallTau σ τ` (and hence `≤ (n - 2) * footrule σ τ`).
2. **Exactness / Tightness of `(n - 2)` (`rhoPerm_k3`, `rhoPerm_near_a321`)**:
   For every `m ≥ 1` (`n = m + 2`), `rhoPerm m = (2, 3, ..., m + 1, 1, 0)` satisfies
   `permK3 (rhoPerm m) = m = n - 2` while there exists `τ ∈ A_321` with
   `kendallTau (rhoPerm m) τ = 1` and `footrule (rhoPerm m) τ = 2`.
3. **Linear Impossibility of a Higher-Order Diaconis–Graham Inequality (`sigmaPerm_k3_eq_one`,
   `sigmaPerm_footrule_lower_bound`, `sigmaPerm_kendallTau_lower_bound`)**:
   For every `m : Nat` (`n = 2 * m + 3`),
   `sigmaPerm m = (1, ..., m, 2*m+2, m+1, 0, m+2, ..., 2*m+1)` satisfies:
   - `permK3 (sigmaPerm m) = 1`,
   - `∀ τ : Perm (2 * m + 3), permK3 τ = 0 → m + 2 ≤ footrule (sigmaPerm m) τ`,
   - `∀ τ : Perm (2 * m + 3), permK3 τ = 0 → m + 2 ≤ 2 * kendallTau (sigmaPerm m) τ`.
   Thus NO constant-factor (or `o(n)`) bound `d_K(σ, A_321) ≤ C * K_3(σ)` or
   `d_F(σ, A_321) ≤ C * K_3(σ)` can hold!
-/

namespace CCReport

/-! ## 1. Sharp Universal Upper Bound: `K_3(σ) ≤ (n - 2) * K(σ, τ)` for all `τ ∈ A_321` -/

/-- For any `u < v` in `Fin n`, the number of `k > v` plus the number of `i < u` is `≤ n - 2`. -/
theorem count_outside_pair_le {n : Nat} (u v : Fin n) (huv : u.val < v.val) :
    countFin n (fun k => decide (v.val < k.val)) +
    countFin n (fun i => decide (i.val < u.val)) ≤ n - 2 := by
  have h1 : countFin n (fun i => decide (i.val < u.val)) = u.val := countFin_lt n u
  have htot : countFin n (fun k => decide (k.val < v.val + 1)) +
      countFin n (fun k => decide (v.val < k.val)) = n := by
    rw [← countFin_disjoint_union]
    · have hall : (finList n).filter (fun k : Fin n =>
          decide (k.val < v.val + 1) || decide (v.val < k.val)) = finList n := by
        rw [List.filter_eq_self]; intro k _
        by_cases hk : k.val < v.val + 1 <;> simp [hk] <;> omega
      unfold countFin; rw [hall, length_finList]
    · intro k ⟨ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb; omega
  have h2 : countFin n (fun k => decide (k.val < v.val + 1)) = v.val + 1 := by
    by_cases hv : v.val + 1 < n
    · exact countFin_lt n ⟨v.val + 1, hv⟩
    · have heq : v.val + 1 = n := by omega
      rw [heq]
      have hall : (finList n).filter (fun k : Fin n => decide (k.val < n)) = finList n := by
        rw [List.filter_eq_self]; intro k _; simp [k.isLt]
      unfold countFin; rw [hall, length_finList]
  have hv_lt := v.isLt
  omega

/-- **Track 1 — Sharp Universal Upper Bound**:
    For every permutation `σ : Perm n` and every 321-avoiding permutation `τ : Perm n`
    (`permK3 τ = 0`), `permK3 σ ≤ (n - 2) * kendallTau σ τ`. -/
theorem permK3_le_n_sub_two_mul_kendallTau {n : Nat} (σ τ : Perm n) (hτ : permK3 τ = 0) :
    permK3 σ ≤ (n - 2) * kendallTau σ τ := by
  -- Characterize `permK3 τ = 0`: no `i < j < k` has `τ k < τ j < τ i`
  have hτ_avoid : ∀ i j k : Fin n,
      i.val < j.val → j.val < k.val → ¬ ((τ j).val < (τ i).val ∧ (τ k).val < (τ j).val) := by
    intro i j k hij hjk ⟨h1, h2⟩
    unfold permK3 k3Count at hτ
    rw [sumFin_eq_zero_iff] at hτ
    have hi := hτ i
    rw [sumFin_eq_zero_iff] at hi
    have hj := hi j
    rw [countFin_eq_zero_iff] at hj
    have hk := hj k
    simp only [Perm.id, decide_eq_false_iff_not] at hk
    exact hk ⟨h1, h2, hij, hjk⟩
  -- Rewrite `kendallTau σ τ` as `∑ u, ∑ v, if u < v ∧ σ v < σ u ∧ τ u < τ v then 1 else 0`
  -- Wait: `kendallTau σ τ` counts pairs `(u, v)` with `σ u < σ v ∧ τ v < τ u`.
  -- By swapping `(u, v)`, it also counts pairs `(u, v)` with `σ v < σ u ∧ τ u < τ v`!
  -- And we only need the subset with `u < v ∧ σ v < σ u ∧ τ u < τ v`, which is `≤ kendallTau σ τ`!
  let invPair (u v : Fin n) : Bool :=
    decide (u.val < v.val ∧ (σ v).val < (σ u).val ∧ (τ u).val < (τ v).val)
  have hinv_le : sumFin n (fun u => countFin n (fun v => invPair u v)) ≤ kendallTau σ τ := by
    rw [kendallTau_symm]
    unfold kendallTau
    apply sumFin_le_sumFin; intro u
    apply countFin_le_countFin; intro v hv
    simp only [invPair, decide_eq_true_eq] at hv ⊢
    exact ⟨hv.2.2, hv.2.1⟩
  -- Split `permK3 σ` into two parts:
  -- Part 1: `(i, j, k)` where `invPair i j = true` (so `k > j`)
  -- Part 2: `(i, j, k)` where `invPair j k = true` (so `i < j`)
  let part1 : Nat :=
    sumFin n fun i => sumFin n fun j =>
      if invPair i j then countFin n (fun k => decide (j.val < k.val)) else 0
  let part2 : Nat :=
    sumFin n fun j => sumFin n fun k =>
      if invPair j k then countFin n (fun i => decide (i.val < j.val)) else 0
  have hk3_le : permK3 σ ≤ part1 + part2 := by
    -- Express `part2` with outer loop over `i`, then `j`, then `k`
    have hpart2_eq : part2 =
        sumFin n fun i => sumFin n fun j => countFin n fun k =>
          decide (i.val < j.val) && invPair j k := by
      unfold part2
      have h1 : ∀ j : Fin n,
          sumFin n (fun k => if invPair j k then countFin n (fun i => decide (i.val < j.val)) else 0) =
          sumFin n (fun i => countFin n (fun k => decide (i.val < j.val) && invPair j k)) := by
        intro j
        simp only [countFin_eq_sumFin]
        rw [sumFin_swap]
        apply sumFin_congr; intro k
        cases hjk : invPair j k
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
          symm; rw [sumFin_eq_zero_iff]; intro i; rfl
        · simp only [↓reduceIte, Bool.and_true]
      rw [sumFin_congr h1, sumFin_swap]
    have hpart1_eq : part1 =
        sumFin n fun i => sumFin n fun j => countFin n fun k =>
          invPair i j && decide (j.val < k.val) := by
      unfold part1
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      cases hij : invPair i j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm; rw [countFin_eq_zero_iff]; intro k; rfl
      · simp only [↓reduceIte, Bool.true_and]
    rw [hpart1_eq, hpart2_eq, ← sumFin_add]
    unfold permK3 k3Count
    apply sumFin_le_sumFin; intro i
    rw [← sumFin_add]
    apply sumFin_le_sumFin; intro j
    simp only [countFin_eq_sumFin]
    rw [← sumFin_add]
    apply sumFin_le_sumFin; intro k
    by_cases h : (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧ i.val < j.val ∧ j.val < k.val
    · rcases h with ⟨hσ1, hσ2, hij, hjk⟩
      simp only [Perm.id, hσ1, hσ2, hij, hjk, and_self, decide_true, ↓reduceIte]
      have hnot := hτ_avoid i j k hij hjk
      have hne1 : (τ i).val ≠ (τ j).val := fun eq => by
        have := τ.injective (Fin.ext eq); omega
      have hne2 : (τ j).val ≠ (τ k).val := fun eq => by
        have := τ.injective (Fin.ext eq); omega
      by_cases hτ1 : (τ i).val < (τ j).val
      · have hp1 : invPair i j = true := decide_eq_true ⟨hij, hσ1, hτ1⟩
        simp [hp1]
      · have hτ1' : (τ j).val < (τ i).val := by omega
        have hτ2 : (τ j).val < (τ k).val := by
          have : ¬ ((τ k).val < (τ j).val) := fun hlt => hnot ⟨hτ1', hlt⟩
          omega
        have hp2 : invPair j k = true := decide_eq_true ⟨hjk, hσ2, hτ2⟩
        simp [hp2]
    · simp only [Perm.id, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.zero_le _
  -- Combine `part1 + part2` over `(u, v)` with `invPair u v = true`
  have hsum_le : part1 + part2 ≤ (n - 2) * sumFin n (fun u => countFin n (fun v => invPair u v)) := by
    dsimp only [part1, part2]
    rw [← sumFin_add, ← sumFin_mul_left]
    apply sumFin_le_sumFin; intro u
    rw [← sumFin_add]
    conv => rhs; rw [countFin_eq_sumFin]
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin; intro v
    cases huv : invPair u v
    · simp
    · simp only [↓reduceIte, Nat.mul_one]
      have huv_lt : u.val < v.val := (of_decide_eq_true huv).1
      exact count_outside_pair_le u v huv_lt
  calc permK3 σ
      ≤ part1 + part2 := hk3_le
    _ ≤ (n - 2) * sumFin n (fun u => countFin n (fun v => invPair u v)) := hsum_le
    _ ≤ (n - 2) * kendallTau σ τ := Nat.mul_le_mul_left (n - 2) hinv_le

theorem permK3_le_n_sub_two_mul_footrule {n : Nat} (σ τ : Perm n) (hτ : permK3 τ = 0) :
    permK3 σ ≤ (n - 2) * footrule σ τ := by
  have h1 := permK3_le_n_sub_two_mul_kendallTau σ τ hτ
  have h2 := (diaconis_graham σ τ).1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left (n - 2) h2)

/-! ## 2. Exactness of `(n - 2)`: Extremal Family `rhoPerm m = (2, 3, ..., m + 1, 1, 0)` -/

/-- `rhoPerm m` on `Fin (m + 2)`: `(2, 3, ..., m + 1, 1, 0)`. -/
def rhoPerm (m : Nat) : Perm (m + 2) where
  toFun i :=
    if h1 : i.val < m then ⟨i.val + 2, by omega⟩
    else if i.val = m then ⟨1, by omega⟩
    else ⟨0, by omega⟩
  invFun v :=
    if v.val = 0 then ⟨m + 1, by omega⟩
    else if v.val = 1 then ⟨m, by omega⟩
    else ⟨v.val - 2, by omega⟩
  left_inv i := by
    cases i with | mk i hi =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega
  right_inv v := by
    cases v with | mk v hv =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega

/-- Nearest 321-avoiding neighbor of `rhoPerm m`: `(2, 3, ..., m + 1, 0, 1)`. -/
def rhoNear (m : Nat) : Perm (m + 2) where
  toFun i :=
    if h1 : i.val < m then ⟨i.val + 2, by omega⟩
    else if i.val = m then ⟨0, by omega⟩
    else ⟨1, by omega⟩
  invFun v :=
    if v.val = 0 then ⟨m, by omega⟩
    else if v.val = 1 then ⟨m + 1, by omega⟩
    else ⟨v.val - 2, by omega⟩
  left_inv i := by
    cases i with | mk i hi =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega
  right_inv v := by
    cases v with | mk v hv =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega

theorem sumFin_ite_eq_countFin {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    sumFin n (fun i => if p i then 1 else 0) = countFin n (fun i => decide (p i)) := by
  rw [countFin_eq_sumFin]
  apply sumFin_congr; intro i
  by_cases h : p i <;> simp [h]

theorem rhoNear_k3_zero (m : Nat) : permK3 (rhoNear m) = 0 := by
  unfold permK3 k3Count
  rw [sumFin_eq_zero_iff]; intro i
  rw [sumFin_eq_zero_iff]; intro j
  rw [countFin_eq_zero_iff]; intro k
  simp only [Perm.id, rhoNear, decide_eq_false_iff_not]
  intro ⟨h1, h2, h3, h4⟩
  by_cases hi1 : i.val < m <;> by_cases hi2 : i.val = m <;>
    by_cases hj1 : j.val < m <;> by_cases hj2 : j.val = m <;>
    by_cases hk1 : k.val < m <;> by_cases hk2 : k.val = m <;>
    simp [hi1, hi2, hj1, hj2, hk1, hk2] at h1 h2 <;> omega

/-- `countFin n (fun i => decide (i.val = a)) = 1` when `a < n`. -/
theorem countFin_eq_singleton {n a : Nat} (ha : a < n) :
    countFin n (fun i => decide (i.val = a)) = 1 := by
  have h1 : countFin n (fun i => decide (i.val < a + 1)) =
      countFin n (fun i => decide (i.val < a)) + countFin n (fun i => decide (i.val = a)) := by
    rw [← countFin_disjoint_union]
    · apply countFin_congr; intro i
      by_cases hlt : i.val < a <;> by_cases heq : i.val = a
      · omega
      · have h2 : i.val < a + 1 := by omega
        simp [hlt, heq, h2]
      · simp [heq]
      · have h2 : ¬ (i.val < a + 1) := by omega
        simp [hlt, heq, h2]
    · intro i ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2; omega
  have hlt_a : countFin n (fun i => decide (i.val < a)) = a := countFin_lt n ⟨a, ha⟩
  have hlt_a1 : countFin n (fun i => decide (i.val < a + 1)) = a + 1 := by
    by_cases ha1 : a + 1 < n
    · exact countFin_lt n ⟨a + 1, ha1⟩
    · have heq : a + 1 = n := by omega
      rw [heq]
      have hall : (finList n).filter (fun i : Fin n => decide (i.val < n)) = finList n := by
        rw [List.filter_eq_self]; intro i _; simp [i.isLt]
      unfold countFin; rw [hall, length_finList]
  omega

/-- **Exactness of `(n - 2)`**: `permK3 (rhoPerm m) = m` (`= n - 2`). -/
theorem rhoPerm_k3 (m : Nat) : permK3 (rhoPerm m) = m := by
  unfold permK3 k3Count
  have hrow : ∀ i : Fin (m + 2),
      sumFin (m + 2) (fun j => countFin (m + 2) (fun k =>
        decide (((rhoPerm m) j).val < ((rhoPerm m) i).val ∧
                ((rhoPerm m) k).val < ((rhoPerm m) j).val ∧
                i.val < j.val ∧ j.val < k.val))) =
      if i.val < m then 1 else 0 := by
    intro i
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceIte]
      have hj_row : ∀ j : Fin (m + 2),
          countFin (m + 2) (fun k =>
            decide (((rhoPerm m) j).val < ((rhoPerm m) i).val ∧
                    ((rhoPerm m) k).val < ((rhoPerm m) j).val ∧
                    i.val < j.val ∧ j.val < k.val)) =
          if j.val = m then 1 else 0 := by
        intro j
        by_cases hjm : j.val = m
        · simp only [hjm, ↓reduceIte]
          have hcongr : countFin (m + 2) (fun k =>
              decide (((rhoPerm m) j).val < ((rhoPerm m) i).val ∧
                      ((rhoPerm m) k).val < ((rhoPerm m) j).val ∧
                      i.val < m ∧ m < k.val)) =
              countFin (m + 2) (fun k => decide (k.val = m + 1)) := by
            apply countFin_congr; intro k
            dsimp only [rhoPerm]
            repeat' split
            all_goals (simp only [decide_eq_decide] at *; try omega)
            all_goals (constructor <;> intro _ <;> omega)
          rw [hcongr, countFin_eq_singleton (by omega)]
        · simp only [hjm, ↓reduceIte]
          rw [countFin_eq_zero_iff]; intro k
          simp only [rhoPerm, hi, hjm, ↓reduceIte, ↓reduceDIte, decide_eq_false_iff_not]
          intro ⟨h1, h2, h3, h4⟩
          by_cases hj1 : j.val < m <;> by_cases hk1 : k.val < m <;> by_cases hk2 : k.val = m <;>
            simp [hj1, hk1, hk2] at h1 h2 <;> omega
      rw [sumFin_congr hj_row, sumFin_ite_eq_countFin, countFin_eq_singleton (by omega)]
    · simp only [hi, ↓reduceIte]
      rw [sumFin_eq_zero_iff]; intro j
      rw [countFin_eq_zero_iff]; intro k
      simp only [rhoPerm, hi, ↓reduceDIte, decide_eq_false_iff_not]
      intro ⟨h1, h2, h3, h4⟩
      by_cases hi2 : i.val = m <;> by_cases hj1 : j.val < m <;> by_cases hj2 : j.val = m <;>
        by_cases hk1 : k.val < m <;> by_cases hk2 : k.val = m <;>
        simp [hi2, hj1, hj2, hk1, hk2] at h1 h2 <;> omega
  simp only [Perm.id]
  rw [sumFin_congr hrow, sumFin_ite_eq_countFin, countFin_lt (m + 2) ⟨m, by omega⟩]

theorem rhoPerm_kendallTau_near (m : Nat) : kendallTau (rhoPerm m) (rhoNear m) = 1 := by
  unfold kendallTau
  have hrow : ∀ u : Fin (m + 2),
      countFin (m + 2) (fun v =>
        decide (((rhoPerm m) u).val < ((rhoPerm m) v).val ∧
                ((rhoNear m) v).val < ((rhoNear m) u).val)) =
      if u.val = m + 1 then 1 else 0 := by
    intro u
    by_cases hu : u.val = m + 1
    · simp only [hu, ↓reduceIte]
      have hcongr : countFin (m + 2) (fun v =>
          decide (((rhoPerm m) u).val < ((rhoPerm m) v).val ∧
                  ((rhoNear m) v).val < ((rhoNear m) u).val)) =
          countFin (m + 2) (fun v => decide (v.val = m)) := by
        apply countFin_congr; intro v
        have hu1 : ¬ (u.val < m) := by omega
        have hu2 : u.val ≠ m := by omega
        simp only [rhoPerm, rhoNear, hu1, hu2, ↓reduceDIte, ↓reduceIte]
        by_cases hv : v.val = m
        · simp [hv]
        · by_cases hv1 : v.val < m
          · have hnot : ¬ (v.val + 2 < 1) := by omega
            simp [hv, hv1, hnot]
          · simp [hv, hv1]
      rw [hcongr, countFin_eq_singleton (by omega)]
    · simp only [hu, ↓reduceIte]
      rw [countFin_eq_zero_iff]; intro v
      simp only [rhoPerm, rhoNear, decide_eq_false_iff_not]
      intro ⟨h1, h2⟩
      by_cases hu1 : u.val < m <;> by_cases hu2 : u.val = m <;>
        by_cases hv1 : v.val < m <;> by_cases hv2 : v.val = m <;>
        simp [hu1, hu2, hv1, hv2] at h1 h2 <;> omega
  rw [sumFin_congr hrow, sumFin_ite_eq_countFin, countFin_eq_singleton (by omega)]

theorem rhoPerm_footrule_near (m : Nat) : footrule (rhoPerm m) (rhoNear m) = 2 := by
  unfold footrule
  have hpt : ∀ u : Fin (m + 2),
      natDist ((rhoPerm m) u).val ((rhoNear m) u).val =
      (if u.val = m then 1 else 0) + (if u.val = m + 1 then 1 else 0) := by
    intro u
    cases u with | mk u hu =>
    dsimp only [rhoPerm, rhoNear, natDist]
    repeat' (split <;> try dsimp only at *)
    all_goals omega
  rw [sumFin_congr hpt, sumFin_add, sumFin_ite_eq_countFin, sumFin_ite_eq_countFin,
      countFin_eq_singleton (by omega), countFin_eq_singleton (by omega)]

/-! ## 3. Linear Impossibility of Higher-Order Diaconis–Graham (`sigmaPerm m`) -/

/-- Extremal permutation `sigmaPerm m` on `Fin (2 * m + 3)`:
    `(1, 2, ..., m, 2*m+2, m+1, 0, m+2, ..., 2*m+1)`.
    It has `K_3 = 1` (the single triple `(2m+2, m+1, 0)` at positions `(m, m+1, m+2)`),
    yet every 321-avoiding permutation `τ` has `F(sigmaPerm m, τ) ≥ m + 2` and
    `2 * K(sigmaPerm m, τ) ≥ m + 2`! -/
def sigmaPerm (m : Nat) : Perm (2 * m + 3) where
  toFun i :=
    if h1 : i.val < m then ⟨i.val + 1, by omega⟩
    else if i.val = m then ⟨2 * m + 2, by omega⟩
    else if i.val = m + 1 then ⟨m + 1, by omega⟩
    else if i.val = m + 2 then ⟨0, by omega⟩
    else ⟨i.val - 1, by omega⟩
  invFun v :=
    if v.val = 0 then ⟨m + 2, by omega⟩
    else if h1 : v.val ≤ m then ⟨v.val - 1, by omega⟩
    else if v.val = m + 1 then ⟨m + 1, by omega⟩
    else if h3 : v.val = 2 * m + 2 then ⟨m, by omega⟩
    else ⟨v.val + 1, by omega⟩
  left_inv i := by
    cases i with | mk i hi =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega
  right_inv v := by
    cases v with | mk v hv =>
    apply Fin.ext; dsimp only
    repeat' (split <;> try dsimp only at *)
    all_goals omega

theorem sigmaPerm_val_spec (m : Nat) (x : Fin (2 * m + 3)) :
    (x.val < m ∧ ((sigmaPerm m) x).val = x.val + 1) ∨
    (x.val = m ∧ ((sigmaPerm m) x).val = 2 * m + 2) ∨
    (x.val = m + 1 ∧ ((sigmaPerm m) x).val = m + 1) ∨
    (x.val = m + 2 ∧ ((sigmaPerm m) x).val = 0) ∨
    (m + 2 < x.val ∧ ((sigmaPerm m) x).val = x.val - 1) := by
  dsimp only [sigmaPerm]
  split
  · left; exact ⟨‹_›, rfl⟩
  · split
    · right; left; exact ⟨‹_›, rfl⟩
    · split
      · right; right; left; exact ⟨‹_›, rfl⟩
      · split
        · right; right; right; left; exact ⟨‹_›, rfl⟩
        · right; right; right; right; exact ⟨by omega, rfl⟩

/-- **Track 1**: `sigmaPerm m` has EXACTLY ONE 3-decreasing subsequence (`permK3 (sigmaPerm m) = 1`). -/
theorem sigmaPerm_k3_eq_one (m : Nat) : permK3 (sigmaPerm m) = 1 := by
  have huniq : ∀ i j k : Fin (2 * m + 3),
      ((sigmaPerm m) j).val < ((sigmaPerm m) i).val ∧
      ((sigmaPerm m) k).val < ((sigmaPerm m) j).val ∧
      i.val < j.val ∧ j.val < k.val ↔
      i.val = m ∧ j.val = m + 1 ∧ k.val = m + 2 := by
    intro i j k
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases sigmaPerm_val_spec m i with ⟨hi, hvi⟩ | ⟨hi, hvi⟩ | ⟨hi, hvi⟩ | ⟨hi, hvi⟩ | ⟨hi, hvi⟩ <;>
        rcases sigmaPerm_val_spec m j with ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨hj, hvj⟩ | ⟨hj, hvj⟩ <;>
        rcases sigmaPerm_val_spec m k with ⟨hk, hvk⟩ | ⟨hk, hvk⟩ | ⟨hk, hvk⟩ | ⟨hk, hvk⟩ | ⟨hk, hvk⟩ <;>
        omega
    · rintro ⟨hi, hj, hk⟩
      have hvi : ((sigmaPerm m) i).val = 2 * m + 2 := by
        simp [sigmaPerm, hi]
      have hvj : ((sigmaPerm m) j).val = m + 1 := by
        have h1 : ¬ (m + 1 < m) := by omega
        simp [sigmaPerm, hj, h1]
      have hvk : ((sigmaPerm m) k).val = 0 := by
        have h1 : ¬ (m + 2 < m) := by omega
        simp [sigmaPerm, hk, h1]
      omega
  unfold permK3 k3Count
  simp only [Perm.id]
  have hrow : ∀ i : Fin (2 * m + 3),
      sumFin (2 * m + 3) (fun j => countFin (2 * m + 3) (fun k =>
        decide (((sigmaPerm m) j).val < ((sigmaPerm m) i).val ∧
                ((sigmaPerm m) k).val < ((sigmaPerm m) j).val ∧
                i.val < j.val ∧ j.val < k.val))) =
      if i.val = m then 1 else 0 := by
    intro i
    have hstep1 : ∀ j : Fin (2 * m + 3),
        countFin (2 * m + 3) (fun k =>
          decide (((sigmaPerm m) j).val < ((sigmaPerm m) i).val ∧
                  ((sigmaPerm m) k).val < ((sigmaPerm m) j).val ∧
                  i.val < j.val ∧ j.val < k.val)) =
        if i.val = m ∧ j.val = m + 1 then 1 else 0 := by
      intro j
      have hcongr : countFin (2 * m + 3) (fun k =>
          decide (((sigmaPerm m) j).val < ((sigmaPerm m) i).val ∧
                  ((sigmaPerm m) k).val < ((sigmaPerm m) j).val ∧
                  i.val < j.val ∧ j.val < k.val)) =
          countFin (2 * m + 3) (fun k => decide (i.val = m ∧ j.val = m + 1 ∧ k.val = m + 2)) := by
        apply countFin_congr; intro k
        simp only [decide_eq_decide]
        exact huniq i j k
      rw [hcongr]
      by_cases hij : i.val = m ∧ j.val = m + 1
      · simp only [hij, true_and, ↓reduceIte]
        exact countFin_eq_singleton (by omega)
      · simp only [hij, ↓reduceIte]
        rw [countFin_eq_zero_iff]; intro k
        simp only [decide_eq_false_iff_not]
        intro ⟨h1, h2, _⟩; exact hij ⟨h1, h2⟩
    rw [sumFin_congr hstep1]
    by_cases hi : i.val = m
    · simp only [hi, true_and, ↓reduceIte]
      rw [sumFin_ite_eq_countFin, countFin_eq_singleton (by omega)]
    · simp only [hi, false_and, ↓reduceIte]
      rw [sumFin_eq_zero_iff]; intro j; rfl
  rw [sumFin_congr hrow, sumFin_ite_eq_countFin, countFin_eq_singleton (by omega)]

/-- Sum of `f` over `Fin n` is at least `f a + f b` for any distinct `a ≠ b`. -/
theorem sumFin_ge_two {n : Nat} (f : Fin n → Nat) {a b : Fin n} (hab : a ≠ b) :
    f a + f b ≤ sumFin n f := by
  let g : Fin n → Nat := fun i => if i = a ∨ i = b then f i else 0
  have hle : sumFin n g ≤ sumFin n f := by
    apply sumFin_le_sumFin; intro i
    dsimp [g]; split <;> omega
  have heq : sumFin n g = f a + f b := by
    have hsplit : ∀ i : Fin n, g i = (if i.val = a.val then f a else 0) +
        (if i.val = b.val then f b else 0) := by
      intro i
      dsimp [g]
      by_cases ha : i = a
      · subst ha
        have hnb : i.val ≠ b.val := fun h => hab (Fin.ext h)
        simp [hnb]
      · by_cases hb : i = b
        · subst hb
          have hna : i.val ≠ a.val := fun h => hab (Fin.ext h.symm)
          simp [hna]
        · have hna : i.val ≠ a.val := fun h => ha (Fin.ext h)
          have hnb : i.val ≠ b.val := fun h => hb (Fin.ext h)
          simp [ha, hb, hna, hnb]
    rw [sumFin_congr hsplit, sumFin_add]
    have hterm : ∀ (x : Fin n), sumFin n (fun i => if i.val = x.val then f x else 0) = f x := by
      intro x
      have hc : sumFin n (fun i => if i.val = x.val then f x else 0) =
          f x * countFin n (fun i => decide (i.val = x.val)) := by
        rw [countFin_eq_sumFin, ← sumFin_mul_left]
        apply sumFin_congr; intro i
        by_cases h : i.val = x.val <;> simp [h]
      rw [hc, countFin_eq_singleton x.isLt, Nat.mul_one]
    rw [hterm a, hterm b]
  omega

/-- **Track 1 — Linear Lower Bound on Footrule Distance to `A_321`**:
    For every `m : Nat` and every 321-avoiding permutation `τ : Perm (2 * m + 3)`,
    `m + 2 ≤ footrule (sigmaPerm m) τ` (while `permK3 (sigmaPerm m) = 1`). -/
theorem sigmaPerm_footrule_lower_bound (m : Nat) (τ : Perm (2 * m + 3)) (hτ : permK3 τ = 0) :
    m + 2 ≤ footrule (sigmaPerm m) τ := by
  let i₁ : Fin (2 * m + 3) := ⟨m, by omega⟩
  let i₂ : Fin (2 * m + 3) := ⟨m + 1, by omega⟩
  let i₃ : Fin (2 * m + 3) := ⟨m + 2, by omega⟩
  have hσ1 : ((sigmaPerm m) i₁).val = 2 * m + 2 := by
    have h1 : ¬ (m < m) := Nat.lt_irrefl m
    simp [sigmaPerm, i₁, h1]
  have hσ2 : ((sigmaPerm m) i₂).val = m + 1 := by
    have h1 : ¬ (m + 1 < m) := by omega
    simp [sigmaPerm, i₂, h1]
  have hσ3 : ((sigmaPerm m) i₃).val = 0 := by
    have h1 : ¬ (m + 2 < m) := by omega
    simp [sigmaPerm, i₃, h1]
  -- Since `permK3 τ = 0`, we cannot have `τ i₁ > τ i₂ > τ i₃`
  have hnot : ¬ ((τ i₂).val < (τ i₁).val ∧ (τ i₃).val < (τ i₂).val) := by
    intro ⟨h1, h2⟩
    unfold permK3 k3Count at hτ
    rw [sumFin_eq_zero_iff] at hτ
    have hi := hτ i₁; rw [sumFin_eq_zero_iff] at hi
    have hj := hi i₂; rw [countFin_eq_zero_iff] at hj
    have hk := hj i₃
    simp only [Perm.id, decide_eq_false_iff_not] at hk
    exact hk ⟨h1, h2, by simp [i₁, i₂], by simp [i₂, i₃]⟩
  have hne12 : (τ i₁).val ≠ (τ i₂).val := fun h => by
    have : i₁ = i₂ := τ.injective (Fin.ext h)
    have := congrArg Fin.val this; simp [i₁, i₂] at this
  have hne23 : (τ i₂).val ≠ (τ i₃).val := fun h => by
    have : i₂ = i₃ := τ.injective (Fin.ext h)
    have := congrArg Fin.val this; simp [i₂, i₃] at this
  by_cases h12 : (τ i₁).val < (τ i₂).val
  · have hpair : m + 2 ≤ natDist ((sigmaPerm m) i₁).val (τ i₁).val +
        natDist ((sigmaPerm m) i₂).val (τ i₂).val := by
      rw [hσ1, hσ2]; unfold natDist; split <;> split <;> omega
    have hge := sumFin_ge_two (fun u => natDist ((sigmaPerm m) u).val (τ u).val)
      (a := i₁) (b := i₂) (by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this)
    exact Nat.le_trans hpair hge
  · have h23 : (τ i₂).val < (τ i₃).val := by omega
    have hpair : m + 2 ≤ natDist ((sigmaPerm m) i₂).val (τ i₂).val +
        natDist ((sigmaPerm m) i₃).val (τ i₃).val := by
      rw [hσ2, hσ3]; unfold natDist; split <;> split <;> omega
    have hge := sumFin_ge_two (fun u => natDist ((sigmaPerm m) u).val (τ u).val)
      (a := i₂) (b := i₃) (by intro h; have := congrArg Fin.val h; simp [i₂, i₃] at this)
    exact Nat.le_trans hpair hge

/-- **Track 1 — Linear Lower Bound on Kendall-Tau Distance to `A_321`**:
    For every `m : Nat` and every 321-avoiding permutation `τ : Perm (2 * m + 3)`,
    `m + 2 ≤ 2 * kendallTau (sigmaPerm m) τ` (while `permK3 (sigmaPerm m) = 1`). -/
theorem sigmaPerm_kendallTau_lower_bound (m : Nat) (τ : Perm (2 * m + 3)) (hτ : permK3 τ = 0) :
    m + 2 ≤ 2 * kendallTau (sigmaPerm m) τ :=
  Nat.le_trans (sigmaPerm_footrule_lower_bound m τ hτ) (diaconis_graham (sigmaPerm m) τ).2

/-- **Track 1 — No Constant-Factor Higher-Order Diaconis–Graham Inequality for `K_3`**:
    For every constant `C : Nat`, there exists `n` and `σ : Perm n` with `permK3 σ = 1`
    such that EVERY 321-avoiding permutation `τ : Perm n` satisfies
    `C * permK3 σ < kendallTau σ τ` and `C * permK3 σ < footrule σ τ`. -/
theorem no_diaconis_graham_for_k3 (C : Nat) :
    ∃ (n : Nat) (σ : Perm n), permK3 σ = 1 ∧
      ∀ τ : Perm n, permK3 τ = 0 → C * permK3 σ < kendallTau σ τ ∧ C * permK3 σ < footrule σ τ := by
  refine ⟨2 * (2 * C) + 3, sigmaPerm (2 * C), sigmaPerm_k3_eq_one (2 * C), ?_⟩
  intro τ hτ
  have hF := sigmaPerm_footrule_lower_bound (2 * C) τ hτ
  have hK := sigmaPerm_kendallTau_lower_bound (2 * C) τ hτ
  rw [sigmaPerm_k3_eq_one]
  omega

end CCReport
