import CCReport.Defs
import CCReport.Disjointness

/-!
# Theorem 2.2 & Appendix 7.2: Exact Binomial Inversion & Ω(n) Lower Bound for k-dec-count

Formalizes:
1. Binomial coefficients `binom n k`, Pascal's identity, alternating sum identity,
   and exact **Binomial Inversion** on `Int`.
2. Strictly decreasing tail `descTail m = [m-1, ..., 0]` and the exact expansion:
   `decCount k (S ++ descTail m) = ∑ j ≤ m, binom m j * decCount (k - j) S`.
3. Special case `k = 3` (Appendix 7.2):
   `decCount 3 (S ++ [0]) = decCount 3 S + invCount S`.
4. General case `k ≥ 2` (repairing Appendix 7.2's "follows along similar lines" sketch):
   `(invCount S : Int) = ∑ r ≤ k - 2, (-1)^(k - 2 - r) * binom (k - 2) r * decCount k (S ++ descTail r)`.
5. Theorem 2.2: `Ω(n)` space lower bound for exact `k`-dec-count for all `k ≥ 2`
   (both unconditional deterministic and zero-error randomized via Håstad–Wigderson).
-/

namespace CCReport

/-! ## 1. Binomial Coefficients and Binomial Inversion -/

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem binom_zero_left_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

@[simp] theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom_succ_succ]
      rw [ih (by omega), ih (by omega)]

@[simp] theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom_succ_succ, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

/-- Sum of `f 0 + f 1 + ... + f m` in `Nat`. -/
def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => f 0
  | m + 1 => sumRange m f + f (m + 1)

/-- Sum of `f 0 + f 1 + ... + f m` in `Int`. -/
def sumRangeInt (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => f 0
  | m + 1 => sumRangeInt m f + f (m + 1)

theorem sumRangeInt_add (m : Nat) (f g : Nat → Int) :
    sumRangeInt m (fun i => f i + g i) = sumRangeInt m f + sumRangeInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRangeInt, ih]
    omega

theorem sumRangeInt_congr (m : Nat) {f g : Nat → Int} (h : ∀ i ≤ m, f i = g i) :
    sumRangeInt m f = sumRangeInt m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRangeInt]
    rw [ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ m))), h (m + 1) (Nat.le_refl _)]

theorem sumRangeInt_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt m (fun i => c * f i) = c * sumRangeInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRangeInt, ih, Int.mul_add]

theorem sumRangeInt_mul_right (m : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt m (fun i => f i * c) = sumRangeInt m f * c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRangeInt, ih, Int.add_mul]

theorem sumRangeInt_zero (m : Nat) : sumRangeInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumRangeInt, ih]

theorem sumRangeInt_swap (m : Nat) (f : Nat → Nat → Int) :
    sumRangeInt m (fun r => sumRangeInt m (fun j => f r j)) =
    sumRangeInt m (fun j => sumRangeInt m (fun r => f r j)) := by
  have aux : ∀ a b : Nat,
      sumRangeInt a (fun r => sumRangeInt b (fun j => f r j)) =
      sumRangeInt b (fun j => sumRangeInt a (fun r => f r j)) := by
    intro a b
    induction a with
    | zero => rfl
    | succ a ih =>
      simp only [sumRangeInt, ih, sumRangeInt_add]
  exact aux m m

/-- Signed power `(-1)^n : Int`. -/
def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => - negOnePow n

@[simp] theorem negOnePow_zero : negOnePow 0 = 1 := rfl
@[simp] theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = - negOnePow n := rfl

theorem negOnePow_add (a b : Nat) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, negOnePow_succ, negOnePow_succ, ih, Int.mul_neg]

/-- Alternating binomial sum: `∑ r ≤ n, (-1)^(n - r) * C(n, r) = if n = 0 then 1 else 0`. -/
theorem alternating_binom_sum (n : Nat) :
    sumRangeInt n (fun r => negOnePow (n - r) * (binom n r : Int)) = if n = 0 then 1 else 0 := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    -- Split sum_{r=0}^{n+1} (-1)^{n+1-r} C(n+1, r) into
    -- r=0 term: (-1)^{n+1} * 1
    -- plus r=1..n+1: (-1)^{n+1-r} (C(n, r-1) + C(n, r))
    have hshift : ∀ m : Nat, (hm : m ≤ n) →
        sumRangeInt (m + 1) (fun r => negOnePow (n + 1 - r) * (binom (n + 1) r : Int)) =
        negOnePow (n - m) * (binom n (m + 1) : Int) +
        (if m = n then 0 else 0) := by
      intro m hm
      simp only [ite_self, Int.add_zero]
      induction m with
      | zero =>
        simp only [sumRangeInt, Nat.sub_zero, binom_zero_right, binom_succ_succ, Int.natCast_add]
        have h1 : n + 1 - 1 = n := by omega
        rw [h1, negOnePow_succ, Int.mul_add, Int.neg_mul]
        omega
      | succ m ihm =>
        rw [sumRangeInt]
        rw [ihm (by omega)]
        have hsub : n + 1 - (m + 2) = n - (m + 1) := by omega
        have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
        rw [hsub, binom_succ_succ, Int.natCast_add, Int.mul_add, hsub2, negOnePow_succ]
        have hneg : -negOnePow (n - (m + 1)) * (binom n (m + 1) : Int) =
            -(negOnePow (n - (m + 1)) * (binom n (m + 1) : Int)) := Int.neg_mul _ _
        rw [hneg]
        omega
    have hmain := hshift n (Nat.le_refl n)
    simp only [Nat.sub_self, binom_eq_zero_of_lt (Nat.lt_succ_self n), ite_self] at hmain
    simpa using hmain

/-- Subset-of-subset binomial identity: `C(m, r) * C(r, j) = C(m, j) * C(m - j, r - j)`
    for `j ≤ r ≤ m`. -/
theorem binom_mul_binom {m r j : Nat} (hjr : j ≤ r) (hrm : r ≤ m) :
    binom m r * binom r j = binom m j * binom (m - j) (r - j) := by
  induction m generalizing r j with
  | zero =>
    have : r = 0 := by omega
    have : j = 0 := by omega
    subst_vars; rfl
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases r with
      | zero => omega
      | succ r =>
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : r + 1 - (j + 1) = r - j := by omega
        rw [hsub1, hsub2]
        by_cases hrm' : r = m
        · subst hrm'
          simp [binom_self, binom_eq_zero_of_lt (Nat.lt_succ_self r)]
        · have hrm_lt : r ≤ m := by omega
          by_cases hjr' : j = r
          · subst hjr'
            simp [binom_self, binom_eq_zero_of_lt (Nat.lt_succ_self j)]
          · simp only [binom_succ_succ, Nat.add_mul, Nat.mul_add]
            have h1 := ih (r := r) (j := j) (by omega) (by omega)
            have h2' := ih (r := r) (j := j + 1) (by omega) (by omega)
            have h4 := ih (r := r + 1) (j := j + 1) (by omega) (by omega)
            have hsub_mj : m - j = (m - (j + 1)) + 1 := by omega
            have hsub_rj : r - j = (r - (j + 1)) + 1 := by omega
            have hsub_rj2 : r + 1 - (j + 1) = r - j := by omega
            rw [hsub_rj2] at h4
            have hpas : binom (m - j) (r - j) =
                binom (m - (j + 1)) (r - (j + 1)) + binom (m - (j + 1)) (r - j) := by
              rw [hsub_mj, hsub_rj, binom_succ_succ]
            have hlhs : binom m (r + 1) * binom r j + binom m (r + 1) * binom r (j + 1) =
                binom m (r + 1) * binom (r + 1) (j + 1) := by
              rw [binom_succ_succ, Nat.mul_add]
            have hrhs : binom m (j + 1) * binom (m - j) (r - j) =
                binom m (j + 1) * binom (m - (j + 1)) (r - (j + 1)) +
                binom m (j + 1) * binom (m - (j + 1)) (r - j) := by
              rw [hpas, Nat.mul_add]
            omega

/-- **Exact Binomial Inversion on `Int`**:
    If `d r = ∑ j ≤ r, C(r, j) * a j` for all `r ≤ m`, then
    `a m = ∑ r ≤ m, (-1)^(m - r) * C(m, r) * d r`. -/
theorem binomial_inversion (m : Nat) (a d : Nat → Int)
    (hd : ∀ r ≤ m, d r = sumRangeInt r (fun j => (binom r j : Int) * a j)) :
    sumRangeInt m (fun r => negOnePow (m - r) * (binom m r : Int) * d r) = a m := by
  have hexpand : sumRangeInt m (fun r => negOnePow (m - r) * (binom m r : Int) * d r) =
      sumRangeInt m (fun r => sumRangeInt m (fun j =>
        negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j))) := by
    apply sumRangeInt_congr
    intro r hr
    rw [hd r hr, ← sumRangeInt_mul_left]
    -- Extend inner sum from `r` to `m` because `binom r j = 0` for `j > r`
    have hext : ∀ k, r ≤ k →
        sumRangeInt k (fun j => negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j)) =
        sumRangeInt r (fun j => negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j)) := by
      intro k hk
      induction k with
      | zero =>
        have : r = 0 := by omega
        subst this; rfl
      | succ k ihk =>
        by_cases hkr : r = k + 1
        · subst hkr; rfl
        · simp only [sumRangeInt]
          have hr_lt : r < k + 1 := by omega
          rw [ihk (by omega), binom_eq_zero_of_lt hr_lt]
          simp
    exact (hext m hr).symm
  rw [hexpand, sumRangeInt_swap]
  -- For each `j ≤ m`, the inner sum over `r` is `a j * C(m, j) * ∑_{r=j}^m (-1)^{m-r} C(m-j, r-j)`
  -- which equals `a m` when `j = m` and `0` when `j < m`!
  have hinner : ∀ j ≤ m,
      sumRangeInt m (fun r => negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j)) =
      if j = m then a m else 0 := by
    intro j hj
    -- First show sum over r ∈ [0..m] equals sum over t ∈ [0..m-j] with r = j + t
    have hshift : ∀ t, t ≤ m - j →
        sumRangeInt (j + t) (fun r =>
          negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j)) =
        (binom m j : Int) * a j *
          sumRangeInt t (fun u => negOnePow ((m - j) - u) * (binom (m - j) u : Int)) := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.add_zero, sumRangeInt, Nat.sub_zero, binom_zero_right]
        -- For r < j, binom r j = 0, so sumRangeInt j f = f j
        have hpre : ∀ u, u < j →
            sumRangeInt u (fun r => negOnePow (m - r) * (binom m r : Int) * ((binom r j : Int) * a j)) = 0 := by
          intro u hu
          induction u with
          | zero =>
            simp only [sumRangeInt, binom_eq_zero_of_lt hu]
            simp
          | succ u ihu =>
            simp only [sumRangeInt, ihu (by omega), binom_eq_zero_of_lt hu]
            simp
        cases j with
        | zero =>
          simp only [sumRangeInt, Nat.sub_zero, binom_zero_right, binom_self]
          simp [Int.mul_comm]
        | succ j' =>
          simp only [sumRangeInt, hpre j' (Nat.lt_succ_self j'), Int.zero_add, binom_self]
          simp [Int.mul_comm, Int.mul_left_comm]
      | succ t iht =>
        have hjt : j + (t + 1) = (j + t) + 1 := by omega
        rw [hjt]
        simp only [sumRangeInt, iht (by omega), Int.mul_add]
        congr 1
        have hmul := binom_mul_binom (m := m) (r := j + t + 1) (j := j) (by omega) (by omega)
        have hsub1 : m - (j + t + 1) = m - j - (t + 1) := by omega
        have hsub2 : j + t + 1 - j = t + 1 := by omega
        rw [hsub2] at hmul
        rw [hsub1]
        have hmul_int : (binom m (j + t + 1) : Int) * (binom (j + t + 1) j : Int) =
            (binom m j : Int) * (binom (m - j) (t + 1) : Int) := by
          exact_mod_cast hmul
        calc negOnePow (m - j - (t + 1)) * (binom m (j + t + 1) : Int) *
                ((binom (j + t + 1) j : Int) * a j)
            = negOnePow (m - j - (t + 1)) *
                ((binom m (j + t + 1) : Int) * (binom (j + t + 1) j : Int)) * a j := by
              simp [Int.mul_assoc]
          _ = negOnePow (m - j - (t + 1)) *
                ((binom m j : Int) * (binom (m - j) (t + 1) : Int)) * a j := by
              rw [hmul_int]
          _ = (binom m j : Int) * a j *
                (negOnePow (m - j - (t + 1)) * (binom (m - j) (t + 1) : Int)) := by
              simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have hfull := hshift (m - j) (Nat.le_refl _)
    have hjm : j + (m - j) = m := by omega
    rw [hjm, alternating_binom_sum (m - j)] at hfull
    rw [hfull]
    by_cases hjeq : j = m
    · subst hjeq
      simp [Nat.sub_self]
    · have hne : m - j ≠ 0 := by omega
      simp [hjeq, hne]
  rw [sumRangeInt_congr m hinner]
  -- `sumRangeInt m (fun j => if j = m then a m else 0) = a m`
  cases m with
  | zero => simp [sumRangeInt]
  | succ m' =>
    simp only [sumRangeInt, ↓reduceIte]
    have hz : sumRangeInt m' (fun j => if j = m' + 1 then a (m' + 1) else 0) = 0 := by
      rw [sumRangeInt_congr m' (g := fun _ => 0) (fun j hj => by
        have : j ≠ m' + 1 := by omega
        simp [this])]
      exact sumRangeInt_zero m'
    rw [hz, Int.zero_add]

/-! ## 2. Appending a Strictly Decreasing Tail & Recovering `invCount` from `decCount k` -/

/-- Strictly decreasing tail of length `r` starting from `top`: `[top - 1, top - 2, ..., top - r]`.
    Specifically, `descTail top 0 = []` and `descTail top (r + 1) = descTail top r ++ [top - r - 1]`. -/
def descTail (top : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => descTail top r ++ [top - 1 - r]

theorem descTail_length (top r : Nat) : (descTail top r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [descTail, ih]

theorem descTail_mem_gt {top r : Nat} (hr : r ≤ top) :
    ∀ x ∈ descTail top r, top - r ≤ x ∧ x < top := by
  induction r with
  | zero => intro x hx; cases hx
  | succ r ih =>
    intro x hx
    simp only [descTail, List.mem_append, List.mem_singleton] at hx
    cases hx with
    | inl h =>
      have ⟨h1, h2⟩ := ih (by omega) x h
      omega
    | inr h =>
      subst h
      omega

/-- Exact binomial expansion for appending a strictly decreasing tail of length `r`
    whose elements are all strictly smaller than every element of `s`:
    `decCount k (s ++ descTail top r) = ∑ j ≤ r, C(r, j) * decCount (k - j) s`. -/
theorem decCount_append_descTail :
    ∀ (r top k : Nat) (s : List Nat),
      r ≤ top → r ≤ k → (∀ a ∈ s, top ≤ a) →
      (decCount k (s ++ descTail top r) : Int) =
        sumRangeInt r (fun j => (binom r j : Int) * (decCount (k - j) s : Int))
  | 0, top, k, s, _, _, _ => by
    simp [descTail, sumRangeInt]
  | r + 1, top, k, s, hrt, hrk, hs => by
    have hlt_all : ∀ a ∈ s ++ descTail top r, top - 1 - r < a := by
      intro a ha
      rw [List.mem_append] at ha
      cases ha with
      | inl has => have := hs a has; omega
      | inr hat => have := descTail_mem_gt (by omega) a hat; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [descTail, ← List.append_assoc]
    rw [decCount_append_lt k' (s ++ descTail top r) (top - 1 - r) hlt_all, Int.natCast_add]
    have ih1 := decCount_append_descTail r top (k' + 1) s (by omega) (by omega) hs
    have ih2 := decCount_append_descTail r top k' s (by omega) (by omega) hs
    rw [ih1, ih2]
    -- Show: ∑_{j=0}^r C(r, j) f(j) + ∑_{j=0}^r C(r, j) f(j+1) = ∑_{j=0}^{r+1} C(r+1, j) f(j)
    have hshift : ∀ (m : Nat) (f : Nat → Int),
        sumRangeInt m (fun j => (binom m j : Int) * f j) +
        sumRangeInt m (fun j => (binom m j : Int) * f (j + 1)) =
        sumRangeInt (m + 1) (fun j => (binom (m + 1) j : Int) * f j) := by
      intro m f
      -- Induction on `u ≤ m`
      have aux : ∀ u, u ≤ m →
          sumRangeInt u (fun j => (binom m j : Int) * f j) +
          (if u = 0 then 0 else sumRangeInt (u - 1) (fun j => (binom m j : Int) * f (j + 1))) =
          sumRangeInt u (fun j => (binom (m + 1) j : Int) * f j) := by
        intro u hu
        induction u with
        | zero => simp [sumRangeInt]
        | succ u ihu =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          cases u with
          | zero =>
            simp only [sumRangeInt, binom_zero_right, binom_succ_succ, Int.natCast_add,
              Int.add_mul, Int.ofNat_one, Int.one_mul]
            omega
          | succ u' =>
            have hprev := ihu (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev
            simp only [sumRangeInt, binom_succ_succ, Int.natCast_add, Int.add_mul] at hprev ⊢
            omega
      have hmain := aux m (Nat.le_refl m)
      cases m with
      | zero =>
        simp only [sumRangeInt, binom_zero_right, binom_self, Int.ofNat_one, Int.one_mul]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hmain
        simp only [sumRangeInt, binom_self] at hmain ⊢
        omega
    have hres := hshift r (fun j => (decCount (k' + 1 - j) s : Int))
    have hcongr : sumRangeInt r (fun j => (binom r j : Int) * (decCount (k' - j) s : Int)) =
        sumRangeInt r (fun j => (binom r j : Int) * (decCount (k' + 1 - (j + 1)) s : Int)) := by
      apply sumRangeInt_congr; intro j _; rw [Nat.succ_sub_succ]
    rw [hcongr, hres]

/-- **Appendix 7.2 (Special Case k = 3)**:
    For any stream `s` of positive elements (`∀ a ∈ s, 0 < a`),
    `decCount 3 (s ++ [0]) - decCount 3 s = invCount s`. -/
theorem appendix_7_2_k3 {s : List Nat} (hs : ∀ a ∈ s, 0 < a) :
    decCount 3 (s ++ [0]) = decCount 3 s + invCount s :=
  decCount_append_lt 2 s 0 hs

/-- **General Reduction from 2-dec-count to k-dec-count (All k ≥ 2)**:
    For any `k ≥ 2` and any stream `s` whose elements are all `≥ k - 2`,
    `invCount s` is recovered exactly as the order-`(k - 2)` finite difference of
    `decCount k (s ++ descTail (k - 2) r)` for `r = 0, ..., k - 2`. -/
theorem invCount_via_kDec {k : Nat} (hk : 2 ≤ k) {s : List Nat}
    (hs : ∀ a ∈ s, k - 2 ≤ a) :
    sumRangeInt (k - 2) (fun r =>
      negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
        (decCount k (s ++ descTail (k - 2) r) : Int)) = (invCount s : Int) := by
  have hinv := binomial_inversion (k - 2)
    (fun j => (decCount (k - j) s : Int))
    (fun r => (decCount k (s ++ descTail (k - 2) r) : Int))
    (fun r hr => decCount_append_descTail r (k - 2) k s hr (by omega) hs)
  have hsub : k - (k - 2) = 2 := by omega
  dsimp only at hinv
  rwa [hsub] at hinv

/-! ## 3. Theorem 2.2: Ω(n) Lower Bound for Exact k-dec-count (All k ≥ 2) -/

/-- **Theorem 2.2 (Unconditional Deterministic Version, All k ≥ 2)**:
    Any deterministic streaming algorithm that exactly computes `decCount k` on streams of
    length `t` over `Fin n` (with `k ≥ 2`) requires space `M` satisfying:
    `min ((t - (k - 2)) / 2) ((n - (k - 2)) / 2) ≤ 2 * alg.spaceBits`.

    Proof: Given an `M`-bit algorithm for `decCount k` on length-`t` streams over `Fin n`,
    we directly lower-bound `M` by reducing `invCount` on length-`(t - (k - 2))` streams
    over `Fin (n - (k - 2))`: shifting stream elements by `+(k - 2)`, any two prefixes
    reaching the same `k`-Alg state produce the same `decCount k` on every tail
    `descTail (k - 2) r ++ pad_r` (`r = 0, ..., k - 2`), hence by `invCount_via_kDec`
    they produce the exact same `invCount`!
    Thus the fooling-set map has the EXACT SAME `2 * M` bit budget with ZERO space overhead! -/
theorem theorem_2_2_deterministic {n t k : Nat} (hk : 2 ≤ k) (alg : DetStreamAlg n t k) :
    min ((t - (k - 2)) / 2) ((n - (k - 2)) / 2) ≤ 2 * alg.spaceBits := by
  -- Build a DetStreamAlg (n - (k - 2)) (t - (k - 2)) 2 with the EXACT SAME state space!
  let n' := n - (k - 2)
  let t' := t - (k - 2)
  by_cases h0 : min (t' / 2) (n' / 2) = 0
  · omega
  have hn' : 0 < n' := by omega
  have ht' : 0 < t' := by omega
  have hkn : k - 2 < n := by omega
  have hkt : k - 2 < t := by omega
  let shiftElem : Fin n' → Fin n := fun x => ⟨x.val + (k - 2), by omega⟩
  let maxElem : Fin n := ⟨n - 1, by omega⟩
  let descTailFin (r : Nat) (hr : r ≤ k - 2) : List (Fin n) :=
    (descTail (k - 2) r).attach.map fun ⟨v, hv⟩ =>
      ⟨v, by have := descTail_mem_gt hr v hv; omega⟩
  have hdesc_map : ∀ (r : Nat) (hr : r ≤ k - 2),
      (descTailFin r hr).map Fin.val = descTail (k - 2) r := by
    intro r hr
    unfold descTailFin
    rw [List.map_map]
    simp
  have hdesc_len : ∀ (r : Nat) (hr : r ≤ k - 2), (descTailFin r hr).length = r := by
    intro r hr
    have := congrArg List.length (hdesc_map r hr)
    simpa [descTail_length] using this
  -- Construct an exact 2-dec-count streaming algorithm with the EXACT same `spaceBits`!
  let alg2 : DetStreamAlg n' t' 2 :=
    { spaceBits := alg.spaceBits
      State := alg.State
      encode := alg.encode
      encode_inj := alg.encode_inj
      init := alg.init
      step := fun st x => alg.step st (shiftElem x)
      output := fun st =>
        (sumRangeInt (k - 2) fun r =>
          if hr : r ≤ k - 2 then
            let tail := descTailFin r hr ++ List.replicate (k - 2 - r) maxElem
            negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
              (alg.output (tail.foldl alg.step st) : Int)
          else 0).toNat
      correct := by
        intro s hs
        have hfold : s.foldl (fun st x => alg.step st (shiftElem x)) alg.init =
            (s.map shiftElem).foldl alg.step alg.init := by
          rw [List.foldl_map]
        rw [hfold]
        have hsum_eq :
            sumRangeInt (k - 2) (fun r =>
              if hr : r ≤ k - 2 then
                let tail := descTailFin r hr ++ List.replicate (k - 2 - r) maxElem
                negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
                  (alg.output (tail.foldl alg.step ((s.map shiftElem).foldl alg.step alg.init)) : Int)
              else 0) =
            sumRangeInt (k - 2) (fun r =>
              negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
                (decCount k ((s.map shiftElem).map Fin.val ++ descTail (k - 2) r) : Int)) := by
          apply sumRangeInt_congr
          intro r hr
          simp only [hr, ↓reduceDIte]
          congr 1
          have hcat : (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem).foldl alg.step
              ((s.map shiftElem).foldl alg.step alg.init) =
              (s.map shiftElem ++ (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem)).foldl
                alg.step alg.init := by
            simp only [List.foldl_append]
          rw [hcat]
          have hlen : (s.map shiftElem ++ (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem)).length = t := by
            simp [hs, hdesc_len r hr, t']; omega
          rw [alg.correct _ hlen]
          rw [List.map_append, List.map_append, hdesc_map r hr, ← List.append_assoc]
          have hrep : (List.replicate (k - 2 - r) maxElem).map Fin.val =
              List.replicate (k - 2 - r) (n - 1) := by simp [maxElem]
          rw [hrep]
          congr 1
          apply decCount_append_replicate_ge hk
          intro a ha
          rw [List.mem_append] at ha
          cases ha with
          | inl h1 =>
            rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
            omega
          | inr h2 =>
            have := descTail_mem_gt hr a h2
            omega
        rw [hsum_eq]
        have hshift_vals : (s.map shiftElem).map Fin.val = (s.map Fin.val).map (· + (k - 2)) := by
          rw [List.map_map, List.map_map]; rfl
        have hge : ∀ a ∈ (s.map shiftElem).map Fin.val, k - 2 ≤ a := by
          intro a ha
          rw [hshift_vals] at ha
          rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
          omega
        rw [invCount_via_kDec hk hge, hshift_vals]
        unfold invCount
        rw [decCount_map_add 2 (k - 2)]
        simp }
  exact theorem_2_1_deterministic alg2

/-- **Reduction of Zero-Error Randomized Streaming for `k`-dec-count to 2-dec-count**:
    Any `M`-bit zero-error randomized streaming algorithm for `decCount k` on streams of
    length `t` over `Fin n` (`k ≥ 2`, `k - 2 < n`, `k - 2 < t`) yields an `M`-bit
    zero-error randomized streaming algorithm for `invCount` (2-dec-count) on streams of
    length `t - (k - 2)` over `Fin (n - (k - 2))`. -/
def kDecToInvZeroErr {n t k : Nat} (hk : 2 ≤ k) (hkn : k - 2 < n) (hkt : k - 2 < t)
    (alg : ZeroErrStreamAlg n t k) :
    ZeroErrStreamAlg (n - (k - 2)) (t - (k - 2)) 2 :=
  let n' := n - (k - 2)
  let t' := t - (k - 2)
  let shiftElem : Fin n' → Fin n := fun x => ⟨x.val + (k - 2), by omega⟩
  let maxElem : Fin n := ⟨n - 1, by omega⟩
  let descTailFin (r : Nat) (hr : r ≤ k - 2) : List (Fin n) :=
    (descTail (k - 2) r).attach.map fun ⟨v, hv⟩ =>
      ⟨v, Nat.lt_trans (descTail_mem_gt hr v hv).2 hkn⟩
  { Rand := alg.Rand
    rand_inhabited := alg.rand_inhabited
    spaceBits := alg.spaceBits
    State := alg.State
    encode := alg.encode
    init := alg.init
    step := fun r st x => alg.step r st (shiftElem x)
    output := fun rand st =>
      (sumRangeInt (k - 2) fun r =>
        if hr : r ≤ k - 2 then
          let tail := descTailFin r hr ++ List.replicate (k - 2 - r) maxElem
          negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
            (alg.output rand (tail.foldl (alg.step rand) st) : Int)
        else 0).toNat
    correct := by
      intro rand s hs
      have hdesc_map : ∀ (r : Nat) (hr : r ≤ k - 2),
          (descTailFin r hr).map Fin.val = descTail (k - 2) r := by
        intro r hr
        unfold descTailFin
        rw [List.map_map]
        simp
      have hdesc_len : ∀ (r : Nat) (hr : r ≤ k - 2), (descTailFin r hr).length = r := by
        intro r hr
        have := congrArg List.length (hdesc_map r hr)
        simpa [descTail_length] using this
      have hfold : s.foldl (fun st x => alg.step rand st (shiftElem x)) (alg.init rand) =
          (s.map shiftElem).foldl (alg.step rand) (alg.init rand) := by
        rw [List.foldl_map]
      rw [hfold]
      have hsum_eq :
          sumRangeInt (k - 2) (fun r =>
            if hr : r ≤ k - 2 then
              let tail := descTailFin r hr ++ List.replicate (k - 2 - r) maxElem
              negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
                (alg.output rand (tail.foldl (alg.step rand)
                  ((s.map shiftElem).foldl (alg.step rand) (alg.init rand))) : Int)
            else 0) =
          sumRangeInt (k - 2) (fun r =>
            negOnePow (k - 2 - r) * (binom (k - 2) r : Int) *
              (decCount k ((s.map shiftElem).map Fin.val ++ descTail (k - 2) r) : Int)) := by
        apply sumRangeInt_congr
        intro r hr
        simp only [hr, ↓reduceDIte]
        congr 1
        have hcat : (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem).foldl (alg.step rand)
            ((s.map shiftElem).foldl (alg.step rand) (alg.init rand)) =
            (s.map shiftElem ++ (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem)).foldl
              (alg.step rand) (alg.init rand) := by
          simp only [List.foldl_append]
        rw [hcat]
        have hlen : (s.map shiftElem ++ (descTailFin r hr ++ List.replicate (k - 2 - r) maxElem)).length = t := by
          simp [hs, hdesc_len r hr]; omega
        rw [alg.correct rand _ hlen]
        rw [List.map_append, List.map_append, hdesc_map r hr, ← List.append_assoc]
        have hrep : (List.replicate (k - 2 - r) maxElem).map Fin.val =
            List.replicate (k - 2 - r) (n - 1) := by simp [maxElem]
        rw [hrep]
        congr 1
        apply decCount_append_replicate_ge hk
        intro a ha
        rw [List.mem_append] at ha
        cases ha with
        | inl h1 =>
          rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
          omega
        | inr h2 =>
          have := descTail_mem_gt hr a h2
          omega
      rw [hsum_eq]
      have hshift_vals : (s.map shiftElem).map Fin.val = (s.map Fin.val).map (· + (k - 2)) := by
        rw [List.map_map, List.map_map]; rfl
      have hge : ∀ a ∈ (s.map shiftElem).map Fin.val, k - 2 ≤ a := by
        intro a ha
        rw [hshift_vals] at ha
        rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
        omega
      rw [invCount_via_kDec hk hge, hshift_vals]
      unfold invCount
      rw [decCount_map_add 2 (k - 2)]
      simp }

/-- **Theorem 2.2 (Zero-Error Randomized Lower Bound, All k ≥ 2, with Håstad–Wigderson Bridge)**:
    Any zero-error randomized streaming algorithm for exact `k`-dec-count (`k ≥ 2`) on streams
    of length `t` over `Fin n` (with `k - 2 < n` and `k - 2 < t`) satisfies the `Ω(n)` space
    lower bound inherited from `theorem_2_1_randomized`. -/
theorem theorem_2_2_randomized {n t k C : Nat}
    (hk : 2 ≤ k) (hkn : k - 2 < n) (hkt : k - 2 < t)
    (alg : ZeroErrStreamAlg n t k)
    (hHW : ∀ P : ZeroErrDisjProtocol (n - (k - 2)) (min ((t - (k - 2)) / 2) ((n - (k - 2)) / 2)),
      min ((t - (k - 2)) / 2) ((n - (k - 2)) / 2) ≤ C * P.commBits) :
    let m := min ((t - (k - 2)) / 2) ((n - (k - 2)) / 2)
    m ≤ C * (2 * alg.spaceBits + (Nat.log2 (m * m) + 1)) :=
  theorem_2_1_randomized (kDecToInvZeroErr hk hkn hkt alg) hHW

end CCReport
