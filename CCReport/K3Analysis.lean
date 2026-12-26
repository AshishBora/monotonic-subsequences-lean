import CCReport.Defs
import CCReport.MetricsAndApprox

/-!
# Sections 5 & 6: 3-dec-count Analysis, Counterexamples, Zero-or-Not DP, and Properties of K₃

Formalizes:
1. **Section 5 (4-way Bucket Classification of `K₃(σ)`)**:
   `permK3 σ = k3Type1 s σ + k3Type2 s σ + k3Type3 s σ + k3Type4 s σ`.
2. **Section 5.2 (Recursive Counting Space Lower Bound)**:
   Any `f : Nat → Nat` satisfying `f (q * s) ≥ q * f s` obeys `f (s^r * b) ≥ s^r * f b` (`Ω(n)`).
3. **Section 5.3 (Counterexample Permutation `σ_m = (m+1, ..., 2m, 1, ..., m)`)**:
   - `permK3 (halfShiftPerm m) = 0`
   - `permInversions (halfShiftPerm m) = m * m` (`= n² / 4`)
   - `permFootrule (halfShiftPerm m) = 2 * m * m` (`= n² / 2`)
4. **Section 5.4 ("Zero or Not" `O(k log n)`-Space Deterministic DP Algorithm)**:
   - Exact DP state `Fin k → Option Nat` (storing `k` values = `O(k log n)` bits).
   - Full DP invariant proof and `zeroOrNot_correct`:
     `zeroOrNotDecide k S = true ↔ decCount k S > 0` (for all `k ≥ 1`).
5. **Section 6.1 (`K₃` is NOT a Metric)**:
   - Counterexample `swap01Perm n hn` (`2, 1, 3, ..., n`): `σ ≠ id` yet `permK3 σ = 0`.
6. **Section 6.2 (Relation Between `K₃` and Kendall-Tau `K`)**:
   - `k3Count_le_n_mul_kendallTau`: `K₃(σ, τ) ≤ n * K(σ, τ)`.
   - `no_multiplicative_bound_K_by_K3`: no constant `C` satisfies `K(σ) ≤ C * K₃(σ)`.
-/

namespace CCReport

/-! ## 1. Section 5: 4-Way Bucket Classification of `K₃(σ)` -/

/-- Type 1 (Global): `I(σ(i)) > I(σ(j)) > I(σ(k))`. -/
def k3Type1 (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => sumFin n fun j => countFin n fun k =>
    decide (i.val < j.val ∧ j.val < k.val ∧
            (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
            (σ j).val / s < (σ i).val / s ∧ (σ k).val / s < (σ j).val / s)

/-- Type 2 (Semi-local): `I(σ(i)) = I(σ(j)) > I(σ(k))`. -/
def k3Type2 (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => sumFin n fun j => countFin n fun k =>
    decide (i.val < j.val ∧ j.val < k.val ∧
            (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
            (σ j).val / s = (σ i).val / s ∧ (σ k).val / s < (σ j).val / s)

/-- Type 3 (Semi-local): `I(σ(i)) > I(σ(j)) = I(σ(k))`. -/
def k3Type3 (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => sumFin n fun j => countFin n fun k =>
    decide (i.val < j.val ∧ j.val < k.val ∧
            (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
            (σ j).val / s < (σ i).val / s ∧ (σ k).val / s = (σ j).val / s)

/-- Type 4 (Local): `I(σ(i)) = I(σ(j)) = I(σ(k))`. -/
def k3Type4 (s : Nat) (σ : Perm n) : Nat :=
  sumFin n fun i => sumFin n fun j => countFin n fun k =>
    decide (i.val < j.val ∧ j.val < k.val ∧
            (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
            (σ j).val / s = (σ i).val / s ∧ (σ k).val / s = (σ j).val / s)

/-- **Section 5 Exact 4-Way Partition of `K₃(σ)`**:
    Every 3-decreasing subsequence falls into exactly one of Types 1, 2, 3, or 4. -/
theorem permK3_four_way_partition (s : Nat) (σ : Perm n) :
    permK3 σ = k3Type1 s σ + k3Type2 s σ + k3Type3 s σ + k3Type4 s σ := by
  unfold permK3 k3Count k3Type1 k3Type2 k3Type3 k3Type4
  simp only [Perm.id]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro j
  simp only [countFin_eq_sumFin]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro k
  by_cases hord : i.val < j.val ∧ j.val < k.val ∧ (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val
  · rcases hord with ⟨h1, h2, h3, h4⟩
    have hd1 : (σ j).val / s ≤ (σ i).val / s := Nat.div_le_div_right (Nat.le_of_lt h3)
    have hd2 : (σ k).val / s ≤ (σ j).val / s := Nat.div_le_div_right (Nat.le_of_lt h4)
    by_cases hlt1 : (σ j).val / s < (σ i).val / s <;>
      by_cases hlt2 : (σ k).val / s < (σ j).val / s
    · have hne1 : (σ j).val / s ≠ (σ i).val / s := by omega
      have hne2 : (σ k).val / s ≠ (σ j).val / s := by omega
      simp [h1, h2, h3, h4, hlt1, hlt2, hne1, hne2]
    · have hne1 : (σ j).val / s ≠ (σ i).val / s := by omega
      have heq2 : (σ k).val / s = (σ j).val / s := by omega
      simp [h1, h2, h3, h4, hlt1, hne1, heq2]
    · have heq1 : (σ j).val / s = (σ i).val / s := by omega
      have hlt2' : (σ k).val / s < (σ i).val / s := by omega
      have hne2' : (σ k).val / s ≠ (σ i).val / s := by omega
      simp [h1, h2, h3, h4, heq1, hlt2', hne2']
    · have heq1 : (σ j).val / s = (σ i).val / s := by omega
      have heq2 : (σ k).val / s = (σ j).val / s := by omega
      simp [h1, h2, h3, h4, heq1, heq2]
  · have hfalse : ¬ ((σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧ i.val < j.val ∧ j.val < k.val) :=
      fun ⟨a, b, c, d⟩ => hord ⟨c, d, a, b⟩
    have h1 : ¬ (i.val < j.val ∧ j.val < k.val ∧ (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
        (σ j).val / s < (σ i).val / s ∧ (σ k).val / s < (σ j).val / s) :=
      fun h => hord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have h2 : ¬ (i.val < j.val ∧ j.val < k.val ∧ (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
        (σ j).val / s = (σ i).val / s ∧ (σ k).val / s < (σ j).val / s) :=
      fun h => hord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have h3 : ¬ (i.val < j.val ∧ j.val < k.val ∧ (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
        (σ j).val / s < (σ i).val / s ∧ (σ k).val / s = (σ j).val / s) :=
      fun h => hord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have h4 : ¬ (i.val < j.val ∧ j.val < k.val ∧ (σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
        (σ j).val / s = (σ i).val / s ∧ (σ k).val / s = (σ j).val / s) :=
      fun h => hord ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [hfalse, h1, h2, h3, h4]

/-! ## 2. Section 5.2: Recursive Counting Space Lower Bound -/

/-- **Section 5.2 Recurrence Lower Bound**:
    If `f : Nat → Nat` satisfies the recursive bucket space inequality
    `f (q * s) ≥ q * f s` (from `f(n) = (n/s) log n + g(n/s, n/s) + (n/s) f(s)`),
    then `f (s^r * b) ≥ s^r * f b`, showing `f(n) = Ω(n)`. -/
theorem recursive_counting_omega_n (f : Nat → Nat) (q : Nat)
    (hstep : ∀ m, q * f m ≤ f (q * m)) :
    ∀ r b, q ^ r * f b ≤ f (q ^ r * b) := by
  intro r b
  induction r with
  | zero => simp
  | succ r ih =>
    calc q ^ (r + 1) * f b
        = q * (q ^ r * f b) := by rw [Nat.pow_succ, Nat.mul_comm (q ^ r) q, Nat.mul_assoc]
      _ ≤ q * f (q ^ r * b) := Nat.mul_le_mul_left q ih
      _ ≤ f (q * (q ^ r * b)) := hstep (q ^ r * b)
      _ = f (q ^ (r + 1) * b) := by
          rw [Nat.pow_succ, Nat.mul_comm (q ^ r) q, Nat.mul_assoc]

/-! ## 3. Section 5.3: Counterexample Permutation with `K₃ = 0`, `K = n²/4`, `F = n²/2` -/

/-- The half-shift permutation of `2 * m` elements:
    `(m, m+1, ..., 2m-1, 0, 1, ..., m-1)` (0-indexed; corresponds to `n/2+1, ..., n, 1, ..., n/2`). -/
def halfShiftPerm (m : Nat) : Perm (2 * m) where
  toFun i := ⟨if i.val < m then i.val + m else i.val - m, by split <;> omega⟩
  invFun i := ⟨if i.val < m then i.val + m else i.val - m, by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val < m
    · have h2 : ¬ (i.val + m < m) := by omega
      simp [h, h2]
    · have h2 : i.val - m < m := by omega
      simp [h, h2]; omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val < m
    · have h2 : ¬ (i.val + m < m) := by omega
      simp [h, h2]
    · have h2 : i.val - m < m := by omega
      simp [h, h2]; omega

/-- **Section 5.3**: `halfShiftPerm m` has ZERO length-3 decreasing subsequences (`K₃ = 0`). -/
theorem halfShiftPerm_k3_zero (m : Nat) : permK3 (halfShiftPerm m) = 0 := by
  unfold permK3 k3Count
  rw [sumFin_eq_zero_iff]; intro i
  rw [sumFin_eq_zero_iff]; intro j
  rw [countFin_eq_zero_iff]; intro k
  simp only [Perm.id, halfShiftPerm, decide_eq_false_iff_not]
  intro ⟨h1, h2, h3, h4⟩
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> by_cases hk : k.val < m <;>
    simp [hi, hj, hk] at h1 h2 <;> omega

/-- **Section 5.3**: `halfShiftPerm m` has exactly `m²` (`= n²/4`) inversions. -/
theorem halfShiftPerm_inversions (m : Nat) : permInversions (halfShiftPerm m) = m * m := by
  unfold permInversions halfShiftPerm
  have hrow : ∀ i : Fin (2 * m),
      countFin (2 * m) (fun j =>
        decide (i.val < j.val ∧
          (if j.val < m then j.val + m else j.val - m) <
          (if i.val < m then i.val + m else i.val - m))) =
      if i.val < m then m else 0 := by
    intro i
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceIte]
      have hcongr : countFin (2 * m) (fun j =>
          decide (i.val < j.val ∧
            (if j.val < m then j.val + m else j.val - m) < i.val + m)) =
          countFin (2 * m) (fun j => decide (m ≤ j.val)) := by
        apply countFin_congr; intro j
        by_cases hj : j.val < m
        · have hnot2 : ¬ (m ≤ j.val) := by omega
          simp [hj, hnot2]; omega
        · have h1 : i.val < j.val := by omega
          have h2 : j.val - m < i.val + m := by omega
          have h3 : m ≤ j.val := by omega
          simp [hj, h1, h2, h3]
      rw [hcongr]
      have htot : countFin (2 * m) (fun j => decide (j.val < m)) +
          countFin (2 * m) (fun j => decide (m ≤ j.val)) = 2 * m := by
        rw [← countFin_disjoint_union]
        · have hall : (finList (2 * m)).filter (fun j : Fin (2 * m) =>
              decide (j.val < m) || decide (m ≤ j.val)) = finList (2 * m) := by
            rw [List.filter_eq_self]; intro j _
            by_cases h : j.val < m <;> simp [h] <;> omega
          unfold countFin; rw [hall, length_finList]
        · intro j ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2; omega
      have hlt : countFin (2 * m) (fun j => decide (j.val < m)) = m := by
        by_cases hm : m = 0
        · subst hm; simp [countFin, finList]
        · exact countFin_lt (2 * m) ⟨m, by omega⟩
      omega
    · simp only [hi, ↓reduceIte]
      rw [countFin_eq_zero_iff]; intro j
      simp only [decide_eq_false_iff_not]
      intro ⟨hij, hval⟩
      have hj : ¬ (j.val < m) := by omega
      simp [hj] at hval
      omega
  rw [sumFin_congr hrow]
  -- `∑ i : Fin (2*m), (if i < m then m else 0) = m * m`
  have hsum : sumFin (2 * m) (fun i => if i.val < m then m else 0) =
      m * countFin (2 * m) (fun i => decide (i.val < m)) := by
    rw [countFin_eq_sumFin, ← sumFin_mul_left]
    apply sumFin_congr; intro i
    by_cases h : i.val < m <;> simp [h]
  rw [hsum]
  by_cases hm : m = 0
  · subst hm; simp [countFin, finList]
  · rw [countFin_lt (2 * m) ⟨m, by omega⟩]

/-- **Section 5.3**: `halfShiftPerm m` has Spearman's footrule distance `2 * m²` (`= n²/2`). -/
theorem halfShiftPerm_footrule (m : Nat) : permFootrule (halfShiftPerm m) = 2 * (m * m) := by
  unfold permFootrule footrule halfShiftPerm Perm.id
  have hpt : ∀ u : Fin (2 * m),
      natDist (if u.val < m then u.val + m else u.val - m) u.val = m := by
    intro u
    by_cases h : u.val < m <;> simp only [h, ↓reduceIte, natDist] <;> split <;> omega
  rw [sumFin_congr hpt, sumFin_const, Nat.mul_assoc]

/-! ## 4. Section 5.4: "Zero or Not" O(k log n)-Space Deterministic DP Algorithm -/

/-- Option maximum: `none` represents `-∞`. -/
def optMax : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

/-- Single-element DP update for the Section 5.4 "Zero or Not" algorithm.
    State `dp : Fin k → Option Nat` stores for each `i : Fin k` the largest ending value
    of a strictly decreasing subsequence of length `i + 1` seen so far (or `none` if none). -/
def zeroOrNotStep (k : Nat) (dp : Fin k → Option Nat) (x : Nat) : Fin k → Option Nat :=
  fun i =>
    if h0 : i.val = 0 then
      optMax (dp i) (some x)
    else
      match dp ⟨i.val - 1, by omega⟩ with
      | some v => if x < v then optMax (dp i) (some x) else dp i
      | none => dp i

/-- Run the Section 5.4 DP algorithm over a stream `s`. -/
def zeroOrNotRun (k : Nat) (s : List Nat) : Fin k → Option Nat :=
  s.foldl (zeroOrNotStep k) (fun _ => none)

/-- Decision output of the Section 5.4 algorithm: does `s` contain a strictly decreasing
    subsequence of length `k` (`k ≥ 1`)? -/
def zeroOrNotDecide (k : Nat) (hk : 1 ≤ k) (s : List Nat) : Bool :=
  (zeroOrNotRun k s ⟨k - 1, by omega⟩).isSome

/-- Right-append characterization of "there is a strictly decreasing subsequence of length `ℓ`
    in `s` ending at value `v`", matching streaming arrival order directly. -/
inductive DecEnd : Nat → List Nat → Nat → Prop where
  | one_last (s : List Nat) (x : Nat) : DecEnd 1 (s ++ [x]) x
  | step_last {ℓ : Nat} {s : List Nat} {u x : Nat}
      (h : DecEnd ℓ s u) (hlt : x < u) : DecEnd (ℓ + 1) (s ++ [x]) x
  | skip_last {ℓ : Nat} {s : List Nat} {v : Nat} (x : Nat)
      (h : DecEnd ℓ s v) : DecEnd ℓ (s ++ [x]) v

theorem list_reverse_rec {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons a t ih =>
      rw [List.reverse_cons]
      exact hsnoc t.reverse a ih
  have := hrev l.reverse
  simpa using this

theorem decEnd_nil_false {ℓ v : Nat} (h : DecEnd ℓ [] v) : False := by
  generalize hl : ([] : List Nat) = l at h
  cases h <;> simp at hl

theorem list_append_singleton_inj {α : Type} {s₁ s₂ : List α} {x₁ x₂ : α}
    (h : s₁ ++ [x₁] = s₂ ++ [x₂]) : s₁ = s₂ ∧ x₁ = x₂ := by
  have hlen : s₁.length = s₂.length := by
    have := congrArg List.length h
    simp at this
    exact this
  have ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨h1, List.singleton_inj.mp h2⟩

theorem decEnd_append_singleton_iff (ℓ : Nat) (s : List Nat) (x v : Nat) :
    DecEnd (ℓ + 1) (s ++ [x]) v ↔
      DecEnd (ℓ + 1) s v ∨
      (v = x ∧ (ℓ = 0 ∨ ∃ u, DecEnd ℓ s u ∧ x < u)) := by
  constructor
  · intro h
    generalize hst : s ++ [x] = st at h
    cases h with
    | one_last s' x' =>
      have ⟨hs', hx'⟩ := list_append_singleton_inj hst.symm
      subst hs'; subst hx'
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    | step_last hprev hlt =>
      have ⟨hs', hx'⟩ := list_append_singleton_inj hst.symm
      subst hs'; subst hx'
      exact Or.inr ⟨rfl, Or.inr ⟨_, hprev, hlt⟩⟩
    | skip_last x' hprev =>
      have ⟨hs', hx'⟩ := list_append_singleton_inj hst.symm
      subst hs'; subst hx'
      exact Or.inl hprev
  · intro h
    rcases h with hprev | ⟨rfl, h0 | ⟨u, hu, hlt⟩⟩
    · exact DecEnd.skip_last x hprev
    · subst h0; exact DecEnd.one_last s v
    · exact DecEnd.step_last hu hlt

/-- Exact DP Invariant for Section 5.4:
    For every stream `s` and every `i : Fin k`:
    1. If `dp i = some v`, then `DecEnd (i.val + 1) s v` and `∀ w, DecEnd (i.val + 1) s w → w ≤ v`.
    2. If `dp i = none`, then `∀ w, ¬ DecEnd (i.val + 1) s w`. -/
def DPInvariant (k : Nat) (s : List Nat) (dp : Fin k → Option Nat) : Prop :=
  ∀ i : Fin k,
    match dp i with
    | some v => DecEnd (i.val + 1) s v ∧ ∀ w, DecEnd (i.val + 1) s w → w ≤ v
    | none => ∀ w, ¬ DecEnd (i.val + 1) s w

theorem dpInvariant_nil (k : Nat) : DPInvariant k [] (fun _ => none) := by
  intro i w h
  exact decEnd_nil_false h

theorem dpInvariant_step {k : Nat} {s : List Nat} {dp : Fin k → Option Nat}
    (hinv : DPInvariant k s dp) (x : Nat) :
    DPInvariant k (s ++ [x]) (zeroOrNotStep k dp x) := by
  intro i
  unfold zeroOrNotStep
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have hi := hinv i
    rw [h0] at hi
    cases hdp : dp i with
    | none =>
      rw [hdp] at hi
      simp only [optMax]
      refine ⟨DecEnd.one_last s x, fun w hw => ?_⟩
      rw [decEnd_append_singleton_iff] at hw
      rcases hw with hprev | ⟨rfl, _⟩
      · exact False.elim (hi w hprev)
      · exact Nat.le_refl _
    | some v =>
      rw [hdp] at hi
      simp only [optMax]
      constructor
      · by_cases hxv : v ≤ x
        · rw [Nat.max_eq_right hxv]; exact DecEnd.one_last s x
        · rw [Nat.max_eq_left (by omega)]; exact DecEnd.skip_last x hi.1
      · intro w hw
        rw [decEnd_append_singleton_iff] at hw
        rcases hw with hprev | ⟨rfl, _⟩
        · exact Nat.le_trans (hi.2 w hprev) (Nat.le_max_left v x)
        · exact Nat.le_max_right v w
  · simp only [h0, ↓reduceDIte]
    have hprev_inv := hinv ⟨i.val - 1, by omega⟩
    have hcur_inv := hinv i
    have hsub : i.val - 1 + 1 = i.val := by omega
    rw [hsub] at hprev_inv
    cases hpm : dp ⟨i.val - 1, by omega⟩ with
    | none =>
      rw [hpm] at hprev_inv
      cases hcm : dp i with
      | none =>
        rw [hcm] at hcur_inv
        intro w hw
        have hstep : i.val + 1 = i.val + 1 := rfl
        rw [decEnd_append_singleton_iff] at hw
        rcases hw with hp | ⟨rfl, hz | ⟨u, hu, _⟩⟩
        · exact hcur_inv w hp
        · omega
        · exact hprev_inv u hu
      | some v =>
        rw [hcm] at hcur_inv
        refine ⟨DecEnd.skip_last x hcur_inv.1, fun w hw => ?_⟩
        rw [decEnd_append_singleton_iff] at hw
        rcases hw with hp | ⟨rfl, hz | ⟨u, hu, _⟩⟩
        · exact hcur_inv.2 w hp
        · omega
        · exact False.elim (hprev_inv u hu)
    | some u =>
      rw [hpm] at hprev_inv
      by_cases hxu : x < u
      · simp only [hxu, ↓reduceIte]
        have hnew : DecEnd (i.val + 1) (s ++ [x]) x := DecEnd.step_last hprev_inv.1 hxu
        cases hcm : dp i with
        | none =>
          rw [hcm] at hcur_inv
          simp only [optMax]
          refine ⟨hnew, fun w hw => ?_⟩
          rw [decEnd_append_singleton_iff] at hw
          rcases hw with hp | ⟨rfl, _⟩
          · exact False.elim (hcur_inv w hp)
          · exact Nat.le_refl _
        | some v =>
          rw [hcm] at hcur_inv
          simp only [optMax]
          constructor
          · by_cases hvx : v ≤ x
            · rw [Nat.max_eq_right hvx]; exact hnew
            · rw [Nat.max_eq_left (by omega)]; exact DecEnd.skip_last x hcur_inv.1
          · intro w hw
            rw [decEnd_append_singleton_iff] at hw
            rcases hw with hp | ⟨rfl, _⟩
            · exact Nat.le_trans (hcur_inv.2 w hp) (Nat.le_max_left v x)
            · exact Nat.le_max_right v w
      · simp only [hxu, ↓reduceIte]
        have hno_new : ∀ u', DecEnd i.val s u' → ¬ (x < u') := fun u' hu' hlt =>
          hxu (Nat.lt_of_lt_of_le hlt (hprev_inv.2 u' hu'))
        cases hcm : dp i with
        | none =>
          rw [hcm] at hcur_inv
          intro w hw
          rw [decEnd_append_singleton_iff] at hw
          rcases hw with hp | ⟨rfl, hz | ⟨u', hu', hlt⟩⟩
          · exact hcur_inv w hp
          · omega
          · exact hno_new u' hu' hlt
        | some v =>
          rw [hcm] at hcur_inv
          refine ⟨DecEnd.skip_last x hcur_inv.1, fun w hw => ?_⟩
          rw [decEnd_append_singleton_iff] at hw
          rcases hw with hp | ⟨rfl, hz | ⟨u', hu', hlt⟩⟩
          · exact hcur_inv.2 w hp
          · omega
          · exact False.elim (hno_new u' hu' hlt)

theorem zeroOrNotRun_invariant (k : Nat) (s : List Nat) :
    DPInvariant k s (zeroOrNotRun k s) := by
  induction s using list_reverse_rec with
  | hnil => exact dpInvariant_nil k
  | hsnoc s x ih =>
    unfold zeroOrNotRun at ih ⊢
    rw [List.foldl_append]
    exact dpInvariant_step ih x

theorem decEnd_cons_of_decEnd {ℓ v : Nat} {s : List Nat} (a : Nat) (h : DecEnd ℓ s v) :
    DecEnd ℓ (a :: s) v := by
  induction h with
  | one_last s' x => exact DecEnd.one_last (a :: s') x
  | step_last _ hlt ih => exact DecEnd.step_last ih hlt
  | skip_last x _ ih => exact DecEnd.skip_last x ih

theorem decEnd_one_head (a : Nat) (s : List Nat) : DecEnd 1 (a :: s) a := by
  induction s using list_reverse_rec with
  | hnil => exact DecEnd.one_last [] a
  | hsnoc s x ih =>
    rw [← List.cons_append]
    exact DecEnd.skip_last x ih

theorem decEnd_cons_of_filter {ℓ v a : Nat} {s : List Nat}
    (h : DecEnd ℓ (s.filter (· < a)) v) : DecEnd (ℓ + 1) (a :: s) v := by
  induction s using list_reverse_rec generalizing ℓ v with
  | hnil => exact False.elim (decEnd_nil_false h)
  | hsnoc s x ih =>
    rw [← List.cons_append]
    rw [List.filter_append] at h
    by_cases hxa : x < a
    · have hf : [x].filter (· < a) = [x] := by simp [hxa]
      rw [hf] at h
      cases ℓ with
      | zero =>
        generalize hst : s.filter (· < a) ++ [x] = st at h
        cases h with
        | skip_last _ hprev =>
          have ⟨hs', _⟩ := list_append_singleton_inj hst.symm
          subst hs'
          exact DecEnd.skip_last x (ih hprev)
      | succ ℓ' =>
        rw [decEnd_append_singleton_iff] at h
        rcases h with hprev | ⟨rfl, h0 | ⟨u, hu, hlt⟩⟩
        · exact DecEnd.skip_last x (ih hprev)
        · subst h0
          exact DecEnd.step_last (decEnd_one_head a s) hxa
        · exact DecEnd.step_last (ih hu) hlt
    · have hf : [x].filter (· < a) = [] := by simp [hxa]
      rw [hf, List.append_nil] at h
      exact DecEnd.skip_last x (ih h)

theorem decEnd_cons_iff (m a v : Nat) (s : List Nat) :
    DecEnd (m + 1) (a :: s) v ↔
      DecEnd (m + 1) s v ∨
      (m = 0 ∧ v = a) ∨
      (∃ m', m = m' + 1 ∧ DecEnd (m' + 1) (s.filter (· < a)) v) := by
  constructor
  · intro h
    induction s using list_reverse_rec generalizing m v with
    | hnil =>
      have h1 : [a] = [] ++ [a] := rfl
      rw [h1, decEnd_append_singleton_iff] at h
      rcases h with hnil | ⟨rfl, h0 | ⟨u, hu, _⟩⟩
      · exact False.elim (decEnd_nil_false hnil)
      · exact Or.inr (Or.inl ⟨h0, rfl⟩)
      · exact False.elim (decEnd_nil_false hu)
    | hsnoc s x ih =>
      rw [← List.cons_append, decEnd_append_singleton_iff] at h
      rcases h with hprev | ⟨rfl, h0 | ⟨u, hu, hlt⟩⟩
      · rcases ih m v hprev with hs | ⟨hm, rfl⟩ | ⟨m', hm, hf⟩
        · exact Or.inl (DecEnd.skip_last x hs)
        · exact Or.inr (Or.inl ⟨hm, rfl⟩)
        · refine Or.inr (Or.inr ⟨m', hm, ?_⟩)
          rw [List.filter_append]
          by_cases hxa : x < a
          · simp only [List.filter, hxa, decide_true]
            exact DecEnd.skip_last x hf
          · simp only [List.filter, hxa, decide_false, List.append_nil]
            exact hf
      · subst h0
        exact Or.inl (DecEnd.one_last s v)
      · cases m with
        | zero =>
          -- `DecEnd 0 (a :: s) u` is impossible
          exfalso
          have h0_false : ∀ {ℓ l w}, DecEnd ℓ l w → ℓ ≠ 0 := by
            intro ℓ l w hd
            induction hd with
            | one_last _ _ => omega
            | step_last _ _ => omega
            | skip_last _ _ ih0 => exact ih0
          exact h0_false hu rfl
        | succ m' =>
          rcases ih m' u hu with hs | ⟨hm', rfl⟩ | ⟨m'', hm', hf⟩
          · exact Or.inl (DecEnd.step_last hs hlt)
          · subst hm'
            refine Or.inr (Or.inr ⟨0, rfl, ?_⟩)
            rw [List.filter_append]
            have hf' : [v].filter (· < u) = [v] := by simp [hlt]
            rw [hf']
            exact DecEnd.one_last _ v
          · -- `u` is in `s.filter (· < a)`, so `u < a`, hence `v < u < a`!
            have hua : u < a := by
              have hmem : ∀ {ℓ w} {l : List Nat}, DecEnd ℓ l w → w ∈ l := by
                intro ℓ w l hd
                induction hd with
                | one_last _ _ => simp
                | step_last _ _ => simp
                | skip_last _ _ ihm => exact List.mem_append_left _ ihm
              exact of_decide_eq_true (List.mem_filter.mp (hmem hf)).2
            have hva : v < a := Nat.lt_trans hlt hua
            refine Or.inr (Or.inr ⟨m'' + 1, by omega, ?_⟩)
            rw [List.filter_append]
            have hf' : [v].filter (· < a) = [v] := by simp [hva]
            rw [hf']
            exact DecEnd.step_last hf hlt
  · intro h
    rcases h with hs | ⟨rfl, rfl⟩ | ⟨m', rfl, hf⟩
    · exact decEnd_cons_of_decEnd a hs
    · exact decEnd_one_head v s
    · exact decEnd_cons_of_filter hf

/-- Equivalence between `decCount (m + 1) s > 0` and `∃ v, DecEnd (m + 1) s v`. -/
theorem decCount_pos_iff_exists_decEnd (m : Nat) (s : List Nat) :
    0 < decCount (m + 1) s ↔ ∃ v, DecEnd (m + 1) s v := by
  induction m generalizing s with
  | zero =>
    rw [decCount_one]
    cases s with
    | nil =>
      simp only [List.length_nil, Nat.lt_irrefl, false_iff]
      rintro ⟨v, hv⟩; exact decEnd_nil_false hv
    | cons a t =>
      simp only [List.length_cons, Nat.zero_lt_succ, true_iff]
      exact ⟨a, decEnd_one_head a t⟩
  | succ m ihm =>
    induction s with
    | nil =>
      simp only [decCount_succ_nil, Nat.lt_irrefl, false_iff]
      rintro ⟨v, hv⟩; exact decEnd_nil_false hv
    | cons a t iht =>
      rw [decCount]
      constructor
      · intro hpos
        by_cases h1 : 0 < decCount (m + 2) t
        · rcases iht.mp h1 with ⟨v, hv⟩
          exact ⟨v, decEnd_cons_of_decEnd a hv⟩
        · have h2 : 0 < decCount (m + 1) (t.filter (· < a)) := by
            change 0 < decCount (m + 2) t + decCount (m + 1) (t.filter (· < a)) at hpos
            omega
          rcases (ihm (t.filter (· < a))).mp h2 with ⟨v, hv⟩
          exact ⟨v, decEnd_cons_of_filter hv⟩
      · rintro ⟨v, hv⟩
        rw [decEnd_cons_iff] at hv
        rcases hv with ht | ⟨h0, _⟩ | ⟨m', hm', hf⟩
        · have h1 := iht.mpr ⟨v, ht⟩
          omega
        · omega
        · have hmeq : m' = m := by omega
          subst hmeq
          have h2 := (ihm (t.filter (· < a))).mpr ⟨v, hf⟩
          omega

/-- **Section 5.4 Main Correctness Theorem ("Zero or Not")**:
    The deterministic `O(k log n)`-space DP algorithm `zeroOrNotDecide` returns `true`
    on stream `s` if and only if `decCount k s > 0` (for all `k ≥ 1`). -/
theorem zeroOrNot_correct (k : Nat) (hk : 1 ≤ k) (s : List Nat) :
    zeroOrNotDecide k hk s = true ↔ 0 < decCount k s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [decCount_pos_iff_exists_decEnd m s]
  unfold zeroOrNotDecide
  have hinv := zeroOrNotRun_invariant (m + 1) s ⟨m, Nat.lt_succ_self m⟩
  simp only [Nat.add_sub_cancel] at hinv ⊢
  cases hdp : zeroOrNotRun (m + 1) s ⟨m, Nat.lt_succ_self m⟩ with
  | none =>
    rw [hdp] at hinv
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨v, hv⟩
    exact hinv v hv
  | some v =>
    rw [hdp] at hinv
    simp only [Option.isSome_some, true_iff]
    exact ⟨v, hinv.1⟩

/-! ## 5. Section 6.1: `K₃` is NOT a Metric -/

/-- The adjacent transposition `(1, 0, 2, 3, ..., n - 1)` of `Fin n` (for `n ≥ 2`). -/
def swap01Perm (n : Nat) (hn : 2 ≤ n) : Perm n where
  toFun i :=
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else i
  invFun i :=
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨0, by omega⟩
    else i
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1]
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1]

theorem swap01Perm_ne_id (n : Nat) (hn : 2 ≤ n) : swap01Perm n hn ≠ Perm.id n := by
  intro h
  have h0 := congrArg (fun σ : Perm n => (σ ⟨0, by omega⟩).val) h
  simp [swap01Perm, Perm.id] at h0

theorem swap01Perm_k3_zero (n : Nat) (hn : 2 ≤ n) : permK3 (swap01Perm n hn) = 0 := by
  unfold permK3 k3Count
  rw [sumFin_eq_zero_iff]; intro i
  rw [sumFin_eq_zero_iff]; intro j
  rw [countFin_eq_zero_iff]; intro k
  simp only [Perm.id, swap01Perm, decide_eq_false_iff_not]
  intro ⟨h1, h2, h3, h4⟩
  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    by_cases hk0 : k.val = 0 <;> by_cases hk1 : k.val = 1 <;>
    simp [hi0, hi1, hj0, hj1, hk0, hk1] at h1 h2 <;> omega

/-- **Section 6.1**: `K₃` is not a metric on `Perm n` for any `n ≥ 2`
    (it violates the identity of indiscernibles: `K₃(σ, τ) = 0` does not imply `σ = τ`). -/
theorem k3Count_not_metric (n : Nat) (hn : 2 ≤ n) :
    ¬ (∀ σ τ : Perm n, k3Count σ τ = 0 → σ = τ) := by
  intro h
  exact swap01Perm_ne_id n hn (h (swap01Perm n hn) (Perm.id n) (swap01Perm_k3_zero n hn))

/-! ## 6. Section 6.2: Relation Between `K₃` and Kendall-Tau `K` -/

/-- **Section 6.2 Upper Bound**: `K₃(σ, τ) ≤ n * K(σ, τ)` for all permutations `σ, τ` of `Fin n`.
    Proof: Each 3-decreasing triple `(i, j, k)` determines an inversion `(i, j)` (since
    `τ(i) < τ(j)` and `σ(j) < σ(i)`) together with a third index `k ∈ Fin n` (at most `n` choices). -/
theorem k3Count_le_n_mul_kendallTau (σ τ : Perm n) :
    k3Count σ τ ≤ n * kendallTau σ τ := by
  rw [kendallTau_symm]
  unfold k3Count kendallTau
  rw [← sumFin_mul_left]
  apply sumFin_le_sumFin; intro i
  rw [countFin_eq_sumFin, ← sumFin_mul_left]
  apply sumFin_le_sumFin; intro j
  by_cases hij : (τ i).val < (τ j).val ∧ (σ j).val < (σ i).val
  · simp only [hij, and_self, decide_true, ↓reduceIte, Nat.mul_one]
    exact countFin_le_n _
  · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    have hz : countFin n (fun k =>
        decide ((σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
                (τ i).val < (τ j).val ∧ (τ j).val < (τ k).val)) = 0 := by
      rw [countFin_eq_zero_iff]; intro k
      simp only [decide_eq_false_iff_not]
      intro ⟨h1, _, h3, _⟩
      exact hij ⟨h3, h1⟩
    omega

/-- **Section 6.2 No Multiplicative Bound**:
    For every constant `C : Nat`, there exists a permutation `σ` with `K₃(σ) = 0` and
    `K(σ) > C * K₃(σ)` (in fact `K(σ) = m²` for any `m ≥ 1`). -/
theorem no_multiplicative_bound_K_by_K3 (C : Nat) :
    ∃ (m : Nat) (σ : Perm (2 * m)), 1 ≤ m ∧ permK3 σ = 0 ∧ C * permK3 σ < permInversions σ :=
  ⟨1, halfShiftPerm 1, Nat.le_refl 1, halfShiftPerm_k3_zero 1, by
    rw [halfShiftPerm_k3_zero, halfShiftPerm_inversions]; omega⟩

end CCReport
