import CCReport.Defs

/-!
# Section 4: Diaconis–Graham Theorem & Approximate Inversion Counting

Formalizes:
1. **Section 4.1 — Diaconis–Graham Theorem (1977) [7]** (proved unconditionally from scratch):
   - `kendallTau_le_footrule`: `K(σ, τ) ≤ F(σ, τ)`
   - `footrule_le_two_kendallTau`: `F(σ, τ) ≤ 2 * K(σ, τ)`
   - `diaconis_graham`: `K(σ, τ) ≤ F(σ, τ) ∧ F(σ, τ) ≤ 2 * K(σ, τ)`
   - Metric properties of `footrule` and `kendallTau` (`eq_zero_iff`, `symm`, `triangle` for `footrule`).
2. **Section 4 — Bucket Decomposition & Exact Global Inversion Streaming Counter**:
   - `permInversions σ = globalInv s σ + localInv s σ`
   - Exactness of the right-bucket streaming counter (repairing the paper's "buckets to the left of d" typo).
3. **Section 4.2 — Sliding-Window Buffer Approximation Guarantee**:
   - `approxInv s B σ ≤ permInversions σ`
   - `(c - 1) * missedLocalInv s (c * s) σ ≤ 4 * permInversions σ` (for `s > 0`, `c ≥ 2`).
   - Thus with `c ≥ 1 + 4 / ε`, the missed local inversions are at most `ε * K(σ)`.
-/

namespace CCReport

/-! ## 1. Helper Counting Lemmas on `Fin n` -/

theorem countFin_lt (n : Nat) (k : Fin n) :
    countFin n (fun j => decide (j.val < k.val)) = k.val := by
  unfold countFin finList
  -- Count elements `< k.val` in `List.finRange n`
  have aux : ∀ (m : Nat) (bound : Nat), bound ≤ m →
      ((List.finRange m).filter (fun j => decide (j.val < bound))).length = bound := by
    intro m bound hbm
    induction m generalizing bound with
    | zero =>
      have : bound = 0 := by omega
      subst this; simp [List.finRange]
    | succ m ih =>
      rw [List.finRange_succ, List.filter_cons]
      cases bound with
      | zero =>
        simp only [Fin.val_zero, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_map]
        simp
      | succ b =>
        simp only [Fin.val_zero, Nat.zero_lt_succ, decide_true, ↓reduceIte, List.length_cons]
        rw [List.filter_map, List.length_map]
        have hfilt : (List.finRange m).filter ((fun j : Fin (m + 1) => decide (j.val < b + 1)) ∘ Fin.succ) =
            (List.finRange m).filter (fun x : Fin m => decide (x.val < b)) := by
          apply List.filter_congr
          intro x _
          simp [Fin.succ]
        rw [hfilt, ih b (by omega)]
  exact aux n k.val (Nat.le_of_lt k.isLt)

/-- Count of elements `j : Fin n` with `a < j.val ∧ j.val ≤ b` is at most `b - a`. -/
theorem countFin_interval_le (n a b : Nat) :
    countFin n (fun j => decide (a < j.val ∧ j.val ≤ b)) ≤ b - a := by
  by_cases hab : b ≤ a
  · have hzero : countFin n (fun j => decide (a < j.val ∧ j.val ≤ b)) = 0 := by
      rw [countFin_eq_zero_iff]
      intro j
      simp only [decide_eq_false_iff_not]
      omega
    omega
  · -- Partition `{j : j ≤ b}` into `{j : j ≤ a}` and `{j : a < j ≤ b}`
    have hlt : a < b := by omega
    by_cases hbn : b < n
    · have h1 : countFin n (fun j => decide (j.val < a + 1)) = a + 1 :=
        countFin_lt n ⟨a + 1, by omega⟩
      have h2 : countFin n (fun j => decide (j.val < b + 1)) = b + 1 := by
        by_cases hbn1 : b + 1 < n
        · exact countFin_lt n ⟨b + 1, hbn1⟩
        · have heq : b + 1 = n := by omega
          rw [heq]
          have hall : (finList n).filter (fun j : Fin n => decide (j.val < n)) = finList n := by
            rw [List.filter_eq_self]
            intro j _
            simp [j.isLt]
          unfold countFin
          rw [hall, length_finList]
      have hunion : countFin n (fun j => decide (j.val < b + 1)) =
          countFin n (fun j => decide (j.val < a + 1)) +
          countFin n (fun j => decide (a < j.val ∧ j.val ≤ b)) := by
        rw [← countFin_disjoint_union]
        · apply countFin_congr; intro j
          by_cases hja : j.val < a + 1 <;> by_cases hjb : j.val < b + 1
          · simp [hja, hjb]
          · omega
          · have h1 : a < j.val := by omega
            have h2 : j.val ≤ b := by omega
            simp [hja, hjb, h1, h2]
          · have h2 : ¬ (j.val ≤ b) := by omega
            simp [hja, hjb, h2]
        · intro j ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2
          omega
      omega
    · -- `n ≤ b`: if `n ≤ a`, count is 0; else count ≤ n - (a + 1) ≤ b - a
      by_cases han : a + 1 < n
      · have h1 : countFin n (fun j => decide (j.val < a + 1)) = a + 1 :=
          countFin_lt n ⟨a + 1, han⟩
        have htot : countFin n (fun j => decide (j.val < n)) = n := by
          have hall : (finList n).filter (fun j : Fin n => decide (j.val < n)) = finList n := by
            rw [List.filter_eq_self]
            intro j _
            simp [j.isLt]
          unfold countFin
          rw [hall, length_finList]
        have hunion : countFin n (fun j => decide (j.val < n)) =
            countFin n (fun j => decide (j.val < a + 1)) +
            countFin n (fun j => decide (a < j.val ∧ j.val < n)) := by
          rw [← countFin_disjoint_union]
          · apply countFin_congr; intro j
            by_cases hja : j.val < a + 1 <;> simp [j.isLt, hja] <;> omega
          · intro j ⟨h1, h2⟩
            simp only [decide_eq_true_eq] at h1 h2
            omega
        have hle : countFin n (fun j => decide (a < j.val ∧ j.val ≤ b)) ≤
            countFin n (fun j => decide (a < j.val ∧ j.val < n)) := by
          apply countFin_le_countFin
          intro j hj
          simp only [decide_eq_true_eq] at hj ⊢
          exact ⟨hj.1, j.isLt⟩
        omega
      · have hzero : countFin n (fun j => decide (a < j.val ∧ j.val ≤ b)) = 0 := by
          rw [countFin_eq_zero_iff]
          intro j
          simp only [decide_eq_false_iff_not]
          have := j.isLt
          omega
        omega

/-! ## 2. Diaconis–Graham Theorem (Section 4.1) -/

/-- Upper bound for identity reference: `F(σ, I) ≤ 2 * K(σ)`.
    Proof: For each `i`, let `c_i = |{j < i : σ(j) < σ(i)}|`, `u_i = |{j < i : σ(j) > σ(i)}|`,
    `v_i = |{j > i : σ(j) < σ(i)}|`. Then `c_i + u_i = i` and `c_i + v_i = σ(i)`, so
    `|σ(i) - i| = |v_i - u_i| ≤ v_i + u_i`. Summing over `i` gives `F(σ) ≤ K(σ) + K(σ) = 2 K(σ)`. -/
theorem permFootrule_le_two_inversions (σ : Perm n) :
    permFootrule σ ≤ 2 * permInversions σ := by
  let u : Fin n → Nat := fun i => countFin n fun j => decide (j.val < i.val ∧ (σ i).val < (σ j).val)
  let v : Fin n → Nat := fun i => countFin n fun j => decide (i.val < j.val ∧ (σ j).val < (σ i).val)
  let c : Fin n → Nat := fun i => countFin n fun j => decide (j.val < i.val ∧ (σ j).val < (σ i).val)
  have hpoint : ∀ i : Fin n, natDist (σ i).val i.val ≤ u i + v i := by
    intro i
    have hci_u : c i + u i = i.val := by
      rw [← countFin_disjoint_union]
      · have hcongr : countFin n (fun j =>
            decide (j.val < i.val ∧ (σ j).val < (σ i).val) ||
            decide (j.val < i.val ∧ (σ i).val < (σ j).val)) =
            countFin n (fun j => decide (j.val < i.val)) := by
          apply countFin_congr; intro j
          by_cases hji : j.val < i.val
          · have hne : (σ j).val ≠ (σ i).val := fun h => by
              have : j = i := σ.injective (Fin.ext h)
              omega
            by_cases hlt : (σ j).val < (σ i).val
            · simp [hji, hlt]
            · have hgt : (σ i).val < (σ j).val := by omega
              simp [hji, hlt, hgt]
          · simp [hji]
        rw [hcongr, countFin_lt]
      · intro j ⟨h1, h2⟩
        simp only [decide_eq_true_eq] at h1 h2
        omega
    have hci_v : c i + v i = (σ i).val := by
      rw [← countFin_disjoint_union]
      · have hcongr : countFin n (fun j =>
            decide (j.val < i.val ∧ (σ j).val < (σ i).val) ||
            decide (i.val < j.val ∧ (σ j).val < (σ i).val)) =
            countFin n (fun j => decide ((σ j).val < (σ i).val)) := by
          apply countFin_congr; intro j
          by_cases hlt : (σ j).val < (σ i).val
          · have hne : j.val ≠ i.val := fun h => by
              have : j = i := Fin.ext h
              subst this; omega
            by_cases hji : j.val < i.val
            · simp [hlt, hji]
            · have hij : i.val < j.val := by omega
              simp [hlt, hji, hij]
          · simp [hlt]
        rw [hcongr]
        have hperm := countFin_perm σ (fun y => decide (y.val < (σ i).val))
        rw [hperm, countFin_lt]
      · intro j ⟨h1, h2⟩
        simp only [decide_eq_true_eq] at h1 h2
        omega
    unfold natDist
    split <;> omega
  have hsum_u : sumFin n u = permInversions σ := by
    unfold permInversions u
    simp only [countFin_eq_sumFin]
    rw [sumFin_swap]
  have hsum_v : sumFin n v = permInversions σ := rfl
  calc permFootrule σ
      = sumFin n (fun i => natDist (σ i).val i.val) := rfl
    _ ≤ sumFin n (fun i => u i + v i) := sumFin_le_sumFin hpoint
    _ = sumFin n u + sumFin n v := sumFin_add u v
    _ = permInversions σ + permInversions σ := by rw [hsum_u, hsum_v]
    _ = 2 * permInversions σ := by omega

/-- Lower bound for identity reference: `K(σ) ≤ F(σ)`.
    Proof: Split every inversion `(i, j)` (`i < j`, `σ(i) > σ(j)`) into two disjoint cases:
    - Case 1 (`j ≤ σ(i)`): for fixed `i`, `j ∈ (i, σ(i)]`, at most `σ(i) - i` choices.
    - Case 2 (`σ(i) < j`): for fixed `j`, `σ(i) ∈ (σ(j), j)`, at most `j - σ(j)` choices
      (by injectivity of `σ`).
    Summing Case 1 over `i` gives `≤ ∑_{σ(i) > i} (σ(i) - i)` and Case 2 over `j` gives
    `≤ ∑_{σ(j) < j} (j - σ(j))`, whose sum is exactly `∑_i |σ(i) - i| = F(σ)`. -/
theorem permInversions_le_footrule (σ : Perm n) :
    permInversions σ ≤ permFootrule σ := by
  let c1 : Fin n → Nat := fun i =>
    countFin n fun j => decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧ j.val ≤ (σ i).val)
  let c2 : Fin n → Nat := fun j =>
    countFin n fun i => decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧ (σ i).val < j.val)
  have hsplit : permInversions σ = sumFin n c1 + sumFin n c2 := by
    have hswap : sumFin n c2 =
        sumFin n (fun i => countFin n fun j =>
          decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧ (σ i).val < j.val)) := by
      unfold c2
      simp only [countFin_eq_sumFin]
      rw [sumFin_swap]
    rw [hswap, ← sumFin_add]
    unfold permInversions c1
    apply sumFin_congr; intro i
    rw [← countFin_disjoint_union]
    · apply countFin_congr; intro j
      by_cases h1 : i.val < j.val <;> by_cases h2 : (σ j).val < (σ i).val <;>
        by_cases h3 : j.val ≤ (σ i).val <;> simp [h1, h2, h3] <;> omega
    · intro j ⟨ha, hb⟩
      simp only [decide_eq_true_eq] at ha hb
      omega
  have hc1_le : ∀ i : Fin n, c1 i ≤ (σ i).val - i.val := by
    intro i
    calc c1 i
        ≤ countFin n (fun j => decide (i.val < j.val ∧ j.val ≤ (σ i).val)) := by
          apply countFin_le_countFin
          intro j hj
          simp only [decide_eq_true_eq] at hj ⊢
          exact ⟨hj.1, hj.2.2⟩
      _ ≤ (σ i).val - i.val := countFin_interval_le n i.val (σ i).val
  have hc2_le : ∀ j : Fin n, c2 j ≤ j.val - (σ j).val := by
    intro j
    calc c2 j
        ≤ countFin n (fun i => decide ((σ j).val < (σ i).val ∧ (σ i).val ≤ j.val)) := by
          apply countFin_le_countFin
          intro i hi
          simp only [decide_eq_true_eq] at hi ⊢
          exact ⟨hi.2.1, Nat.le_of_lt hi.2.2⟩
      _ = countFin n (fun y => decide ((σ j).val < y.val ∧ y.val ≤ j.val)) :=
          countFin_perm σ (fun y => decide ((σ j).val < y.val ∧ y.val ≤ j.val))
      _ ≤ j.val - (σ j).val := countFin_interval_le n (σ j).val j.val
  have hsum_le : sumFin n c1 + sumFin n c2 ≤ permFootrule σ := by
    rw [← sumFin_add]
    unfold permFootrule footrule Perm.id
    apply sumFin_le_sumFin
    intro i
    have h1 := hc1_le i
    have h2 := hc2_le i
    unfold natDist
    dsimp only
    split <;> omega
  omega

/-- **Diaconis–Graham Theorem (1977) [7] (Section 4.1)**:
    For any two permutations `σ` and `τ` of `Fin n`,
    `K(σ, τ) ≤ F(σ, τ) ≤ 2 * K(σ, τ)`. -/
theorem diaconis_graham (σ τ : Perm n) :
    kendallTau σ τ ≤ footrule σ τ ∧ footrule σ τ ≤ 2 * kendallTau σ τ := by
  have hK : kendallTau σ τ = permInversions (σ.comp τ.symm) := by
    have h1 := kendallTau_comp_right σ τ τ.symm
    have hτ : τ.comp τ.symm = Perm.id n := by
      rw [Perm.eq_iff]; intro i; exact τ.right_inv i
    rw [hτ, kendallTau_id_right] at h1
    exact h1.symm
  have hF : footrule σ τ = permFootrule (σ.comp τ.symm) := by
    have h1 := footrule_comp_right σ τ τ.symm
    have hτ : τ.comp τ.symm = Perm.id n := by
      rw [Perm.eq_iff]; intro i; exact τ.right_inv i
    rw [hτ] at h1
    exact h1.symm
  rw [hK, hF]
  exact ⟨permInversions_le_footrule _, permFootrule_le_two_inversions _⟩

/-! ## 3. Metric Properties of Spearman's Footrule and Kendall-Tau (Section 4.1 / 6.1) -/

theorem footrule_symm (σ τ : Perm n) : footrule σ τ = footrule τ σ := by
  unfold footrule
  apply sumFin_congr; intro u
  exact natDist_symm _ _

theorem footrule_eq_zero_iff (σ τ : Perm n) : footrule σ τ = 0 ↔ σ = τ := by
  unfold footrule
  rw [sumFin_eq_zero_iff, Perm.eq_iff]
  constructor
  · intro h i
    exact Fin.ext (natDist_eq_zero.mp (h i))
  · intro h i
    rw [h i, natDist_self]

theorem footrule_triangle (σ τ ρ : Perm n) :
    footrule σ ρ ≤ footrule σ τ + footrule τ ρ := by
  unfold footrule
  rw [← sumFin_add]
  apply sumFin_le_sumFin; intro u
  exact natDist_triangle _ _ _

theorem kendallTau_eq_zero_iff (σ τ : Perm n) : kendallTau σ τ = 0 ↔ σ = τ := by
  have ⟨h1, h2⟩ := diaconis_graham σ τ
  rw [← footrule_eq_zero_iff]
  omega

/-! ## 4. Section 4: Bucket Decomposition & Exact Global Inversion Counter -/

/-- Bucket index of value `v` when partitioning `[n]` into buckets of size `s`. -/
def bucketOf (s v : Nat) : Nat := v / s

/-- Global inversions of `σ`: inversions `(i, j)` (`i < j`, `σ(i) > σ(j)`) in different buckets. -/
def globalInv (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => countFin n fun j =>
    decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧ bucketOf s (σ j).val < bucketOf s (σ i).val)

/-- Local inversions of `σ`: inversions `(i, j)` (`i < j`, `σ(i) > σ(j)`) in the same bucket. -/
def localInv (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => countFin n fun j =>
    decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧ bucketOf s (σ j).val = bucketOf s (σ i).val)

/-- **Exact Partition of Inversions into Global and Local Inversions (Section 4)**:
    For every bucket size `s > 0` and permutation `σ`,
    `permInversions σ = globalInv s σ + localInv s σ`. -/
theorem permInversions_eq_global_add_local (s : Nat) (σ : Perm n) :
    permInversions σ = globalInv s σ + localInv s σ := by
  unfold permInversions globalInv localInv
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← countFin_disjoint_union]
  · apply countFin_congr; intro j
    by_cases h1 : i.val < j.val <;> by_cases h2 : (σ j).val < (σ i).val
    · have hle : bucketOf s (σ j).val ≤ bucketOf s (σ i).val := Nat.div_le_div_right (Nat.le_of_lt h2)
      by_cases hlt : bucketOf s (σ j).val < bucketOf s (σ i).val
      · simp [h1, h2, hlt]
      · have heq : bucketOf s (σ j).val = bucketOf s (σ i).val := by omega
        simp [h1, h2, heq]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · intro j ⟨ha, hb⟩
    simp only [decide_eq_true_eq] at ha hb
    omega

/-- **Exactness of the Right-Bucket Streaming Global Counter (Section 4, repairing the "left" typo)**:
    When element `σ(j)` arrives at time `j` in bucket `d = bucketOf s (σ j)`, the number of
    earlier elements `i < j` belonging to buckets strictly to the RIGHT of `d` (`bucketOf s (σ i) > d`)
    summed over all `j` equals `globalInv s σ` exactly! -/
theorem globalInv_eq_right_bucket_stream_sum (s : Nat) (σ : Perm n) :
    globalInv s σ =
      sumFin n fun j => countFin n fun i =>
        decide (i.val < j.val ∧ bucketOf s (σ j).val < bucketOf s (σ i).val) := by
  unfold globalInv
  simp only [countFin_eq_sumFin]
  rw [sumFin_swap]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  by_cases h1 : i.val < j.val
  · by_cases hb : bucketOf s (σ j).val < bucketOf s (σ i).val
    · have hlt : (σ j).val < (σ i).val := by
        unfold bucketOf at hb
        exact Nat.lt_of_not_le fun hge =>
          Nat.not_lt.mpr (Nat.div_le_div_right hge) hb
      simp [h1, hb, hlt]
    · simp [h1, hb]
  · simp [h1]

/-! ## 5. Section 4.2: Sliding-Window Buffer Approximation Bound -/

/-- Local inversions counted by a sliding-window buffer of size `B`:
    local inversions `(i, j)` with `j - i < B`. -/
def countedLocalInv (s B : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => countFin n fun j =>
    decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧
            bucketOf s (σ j).val = bucketOf s (σ i).val ∧ j.val - i.val < B)

/-- Local inversions missed by a sliding-window buffer of size `B`:
    local inversions `(i, j)` with `j - i ≥ B`. -/
def missedLocalInv (s B : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => countFin n fun j =>
    decide (i.val < j.val ∧ (σ j).val < (σ i).val ∧
            bucketOf s (σ j).val = bucketOf s (σ i).val ∧ B ≤ j.val - i.val)

/-- Output of the Section 4 approximate inversion algorithm: `globalInv + countedLocalInv`. -/
def approxInv (s B : Nat) (σ : Perm n) : Nat :=
  globalInv s σ + countedLocalInv s B σ

theorem localInv_eq_counted_add_missed (s B : Nat) (σ : Perm n) :
    localInv s σ = countedLocalInv s B σ + missedLocalInv s B σ := by
  unfold localInv countedLocalInv missedLocalInv
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← countFin_disjoint_union]
  · apply countFin_congr; intro j
    by_cases h1 : i.val < j.val <;> by_cases h2 : (σ j).val < (σ i).val <;>
      by_cases h3 : bucketOf s (σ j).val = bucketOf s (σ i).val <;>
      by_cases h4 : j.val - i.val < B <;> simp [h1, h2, h3, h4] <;> omega
  · intro j ⟨ha, hb⟩
    simp only [decide_eq_true_eq] at ha hb
    omega

theorem approxInv_add_missed (s B : Nat) (σ : Perm n) :
    approxInv s B σ + missedLocalInv s B σ = permInversions σ := by
  unfold approxInv
  rw [permInversions_eq_global_add_local s σ, localInv_eq_counted_add_missed s B σ]
  omega

theorem approxInv_le_permInversions (s B : Nat) (σ : Perm n) :
    approxInv s B σ ≤ permInversions σ := by
  have := approxInv_add_missed s B σ
  omega

/-- Each bucket of size `s > 0` contains at most `s` elements of `Fin n`. -/
theorem countFin_same_bucket_le {n s : Nat} (hs : 0 < s) (d : Nat) :
    countFin n (fun v => decide (bucketOf s v.val = d)) ≤ s := by
  unfold bucketOf
  cases d with
  | zero =>
    by_cases hsn : s < n
    · calc countFin n (fun v => decide (v.val / s = 0))
          ≤ countFin n (fun v => decide (v.val < s)) := by
            apply countFin_le_countFin; intro v hv
            simp only [decide_eq_true_eq] at hv ⊢
            exact (Nat.div_eq_zero_iff_lt hs).mp hv
        _ = s := countFin_lt n ⟨s, hsn⟩
    · calc countFin n (fun v => decide (v.val / s = 0))
          ≤ n := countFin_le_n _
        _ ≤ s := by omega
  | succ d' =>
    have hle : countFin n (fun v => decide (v.val / s = d' + 1)) ≤
        countFin n (fun v => decide ((d' + 1) * s - 1 < v.val ∧ v.val ≤ (d' + 2) * s - 1)) := by
      apply countFin_le_countFin; intro v hv
      simp only [decide_eq_true_eq] at hv ⊢
      have hlo : (d' + 1) * s ≤ v.val := by
        have := Nat.div_mul_le_self v.val s
        rw [hv] at this; exact this
      have hhi : v.val < (d' + 2) * s := by
        have hlt := Nat.lt_div_mul_add (a := v.val) hs
        rw [hv] at hlt
        have : (d' + 1) * s + s = (d' + 2) * s := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        omega
      have hpos : 0 < (d' + 1) * s := Nat.mul_pos (by omega) hs
      omega
    have hint := countFin_interval_le n ((d' + 1) * s - 1) ((d' + 2) * s - 1)
    have hdiff : (d' + 2) * s - 1 - ((d' + 1) * s - 1) = s := by
      have h1 : (d' + 2) * s = (d' + 1) * s + s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hpos : 0 < (d' + 1) * s := Nat.mul_pos (by omega) hs
      omega
    omega

/-- **Section 4.2 Approximation Guarantee (Ajtai et al. [1])**:
    For bucket size `s > 0` and buffer size `B = c * s` with `c ≥ 2`,
    `(c - 1) * missedLocalInv s (c * s) σ ≤ 4 * permInversions σ`.
    Equivalently, setting `c ≥ 1 + 4 / ε` guarantees `missedLocalInv ≤ ε * K(σ)`,
    so `(1 - ε) * K(σ) ≤ approxInv s (c * s) σ ≤ K(σ)`. -/
theorem missedLocalInv_bound {n s c : Nat} (hs : 0 < s) (hc : 2 ≤ c) (σ : Perm n) :
    (c - 1) * missedLocalInv s (c * s) σ ≤ 4 * permInversions σ := by
  let isFar : Fin n → Bool := fun x => decide ((c - 1) * s < 2 * natDist x.val (σ x).val)
  -- Step 1: Every missed local inversion `(i, j)` has `isFar i = true ∨ isFar j = true`.
  have hmissed_far : ∀ i j : Fin n,
      i.val < j.val → (σ j).val < (σ i).val →
      bucketOf s (σ j).val = bucketOf s (σ i).val → c * s ≤ j.val - i.val →
      isFar i = true ∨ isFar j = true := by
    intro i j hij hσ hbuck hdist
    -- Since `σ(i)` and `σ(j)` are in the same bucket of size `s`, `(σ i).val - (σ j).val < s`.
    have hσ_diff : (σ i).val - (σ j).val < s := by
      unfold bucketOf at hbuck
      have h1 := Nat.div_add_mod (σ i).val s
      have h2 := Nat.div_add_mod (σ j).val s
      rw [hbuck] at h2
      have hm1 := Nat.mod_lt (σ i).val hs
      have hm2 := Nat.mod_lt (σ j).val hs
      omega
    -- Triangle inequality: `natDist i (σ i) + natDist j (σ j) ≥ (j - i) - (σ i - σ j) > (c - 1) * s`.
    have htri : (c - 1) * s < natDist i.val (σ i).val + natDist j.val (σ j).val := by
      have hcs : c * s = (c - 1) * s + s := by
        have : c = (c - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul, Nat.one_mul]
      unfold natDist
      split <;> split <;> omega
    by_cases hfi : (c - 1) * s < 2 * natDist i.val (σ i).val
    · exact Or.inl (decide_eq_true hfi)
    · exact Or.inr (decide_eq_true (by omega))
  -- Step 2: `missedLocalInv ≤ s * countFin n isFar`
  -- Split each missed local inversion `(i, j)` into:
  --   Case A: `isFar i = true` (charged to `i`, with `j > i` in `i`'s bucket)
  --   Case B: `isFar j = true` (charged to `j`, with `i < j` in `j`'s bucket)
  -- For any fixed `x` with `isFar x = true`, Case A (indices `y > x` in `x`'s bucket)
  -- and Case B (indices `y < x` in `x`'s bucket) are DISJOINT subsets of `x`'s bucket,
  -- so their total is `≤ s`!
  have hmissed_le : missedLocalInv s (c * s) σ ≤ s * countFin n isFar := by
    let partA : Fin n → Nat := fun x =>
      if isFar x then
        countFin n fun y => decide (x.val < y.val ∧ bucketOf s (σ y).val = bucketOf s (σ x).val)
      else 0
    let partB : Fin n → Nat := fun x =>
      if isFar x then
        countFin n fun y => decide (y.val < x.val ∧ bucketOf s (σ y).val = bucketOf s (σ x).val)
      else 0
    have hle_AB : missedLocalInv s (c * s) σ ≤ sumFin n partA + sumFin n partB := by
      have hswapB : sumFin n partB =
          sumFin n (fun i => sumFin n fun j =>
            if isFar j && decide (i.val < j.val ∧ bucketOf s (σ i).val = bucketOf s (σ j).val)
            then 1 else 0) := by
        unfold partB
        rw [sumFin_swap]
        apply sumFin_congr; intro j
        cases hfj : isFar j
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          symm; rw [sumFin_eq_zero_iff]; intro i; rfl
        · simp only [↓reduceIte, Bool.true_and, countFin_eq_sumFin]
      have hrewriteA : sumFin n partA =
          sumFin n (fun i => sumFin n fun j =>
            if isFar i && decide (i.val < j.val ∧ bucketOf s (σ j).val = bucketOf s (σ i).val)
            then 1 else 0) := by
        unfold partA
        apply sumFin_congr; intro i
        cases hfi : isFar i
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          symm; rw [sumFin_eq_zero_iff]; intro j; rfl
        · simp only [↓reduceIte, Bool.true_and, countFin_eq_sumFin]
      rw [hrewriteA, hswapB, ← sumFin_add]
      unfold missedLocalInv
      apply sumFin_le_sumFin; intro i
      rw [countFin_eq_sumFin, ← sumFin_add]
      apply sumFin_le_sumFin; intro j
      by_cases hm : i.val < j.val ∧ (σ j).val < (σ i).val ∧
          bucketOf s (σ j).val = bucketOf s (σ i).val ∧ c * s ≤ j.val - i.val
      · simp only [hm, and_self, decide_true, ↓reduceIte]
        have hfar := hmissed_far i j hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
        have h1 : decide (i.val < j.val ∧ bucketOf s (σ j).val = bucketOf s (σ i).val) = true :=
          decide_eq_true ⟨hm.1, hm.2.2.1⟩
        have h2 : decide (i.val < j.val ∧ bucketOf s (σ i).val = bucketOf s (σ j).val) = true :=
          decide_eq_true ⟨hm.1, hm.2.2.1.symm⟩
        rcases hfar with hfi | hfj
        · simp [hfi]
        · simp [hfj]
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
    have hAB_le : sumFin n partA + sumFin n partB ≤ s * countFin n isFar := by
      rw [← sumFin_add, countFin_eq_sumFin, ← sumFin_mul_left]
      apply sumFin_le_sumFin; intro x
      unfold partA partB
      cases hfx : isFar x
      · simp
      · simp only [↓reduceIte, Nat.mul_one]
        rw [← countFin_disjoint_union]
        · calc countFin n (fun y =>
                decide (x.val < y.val ∧ bucketOf s (σ y).val = bucketOf s (σ x).val) ||
                decide (y.val < x.val ∧ bucketOf s (σ y).val = bucketOf s (σ x).val))
              ≤ countFin n (fun y => decide (bucketOf s (σ y).val = bucketOf s (σ x).val)) := by
                apply countFin_le_countFin; intro y hy
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hy ⊢
                rcases hy with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact hb
            _ = countFin n (fun v => decide (bucketOf s v.val = bucketOf s (σ x).val)) :=
                countFin_perm σ (fun v => decide (bucketOf s v.val = bucketOf s (σ x).val))
            _ ≤ s := countFin_same_bucket_le hs _
        · intro y ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2
          omega
    exact Nat.le_trans hle_AB hAB_le
  -- Step 3: Markov inequality on Spearman's footrule:
  -- `(c - 1) * s * countFin n isFar ≤ 2 * permFootrule σ`
  have hmarkov : (c - 1) * s * countFin n isFar ≤ 2 * permFootrule σ := by
    rw [countFin_eq_sumFin, ← sumFin_mul_left]
    unfold permFootrule footrule
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin; intro x
    by_cases hfx : (c - 1) * s < 2 * natDist x.val (σ x).val
    · have hfx' : isFar x = true := decide_eq_true hfx
      simp only [hfx', ↓reduceIte, Nat.mul_one, Perm.id]
      rw [natDist_symm]
      omega
    · have hfx' : isFar x = false := decide_eq_false hfx
      simp [hfx']
  -- Step 4: Combine with Diaconis–Graham `permFootrule σ ≤ 2 * permInversions σ`
  have hdg := permFootrule_le_two_inversions σ
  calc (c - 1) * missedLocalInv s (c * s) σ
      ≤ (c - 1) * (s * countFin n isFar) := Nat.mul_le_mul_left _ hmissed_le
    _ = (c - 1) * s * countFin n isFar := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2 * permFootrule σ := hmarkov
    _ ≤ 2 * (2 * permInversions σ) := Nat.mul_le_mul_left 2 hdg
    _ = 4 * permInversions σ := by omega

end CCReport
