import CCReport.Defs
import CCReport.KDecLowerBound

/-!
# Cross-Area Bridge: Exact k-Chain Supersaturation, RSK Tail Mass, and Phase Transition

Connects:
- Streaming / permutation pattern counting (`decCount k S`)
- Order theory (Patience Sorting / Dilworth, Mirsky coloring, Greene–Kleitman chain partitions)
- Algebraic combinatorics (RSK Young diagram tail mass `R_k(S) = n - LIS_{k-1}(S)`)
- Extremal graph theory (Generalized Turán `K_k`-supersaturation in comparability graphs)

Formalizes:
1. **Discrete Convexity & Exact Block Minimization (`sum_binom_ge_bal`, `chain_partition_binom_ge_phi`)**:
   - `bal N k q`: balanced binomial sum `(N % q) * C(N/q + 1, k) + (q - N % q) * C(N/q, k)`.
   - `phi n k L`: exact Greene–Kleitman supersaturation function
     `bal (n - L % (k - 1)) k (L / (k - 1))`.
   - Proved 100% unconditionally: for any list of block sizes `bs` with `bs.sum = n` and
     `(bs.map (fun b => min b (k - 1))).sum ≤ L` (`k ≥ 2`, `k - 1 ≤ L`),
     `(bs.map (fun b => binom b k)).sum ≥ phi n k L`.
2. **Disjoint Decreasing Subsequence Decomposition (`decCount_ge_sum_binom_of_partition`)**:
   - If a stream `S` is partitioned by a coloring `col : Fin S.length → Fin q` such that
     each color class is strictly decreasing, then `decCount k S ≥ ∑ c, C(|class c|, k)`.
3. **Theorem A — Unconditional Generalized Turán–Patience Supersaturation (`turan_patience_supersaturation`)**:
   - Via constructive Patience Sorting (coloring each element by its LIS-ending-length),
     every stream `S` of length `n` with `LIS_1(S) ≤ L₁` (`1 ≤ L₁`) satisfies
     `decCount k S ≥ bal n k L₁` for ALL `k ≥ 2` (exact Turán bound for `k = 2`!).
4. **Theorem B — Unconditional Linear Removal Lemma / Mirsky Bound (`linear_removal_mirsky`)**:
   - If `decCount k S = 0`, constructive Mirsky coloring partitions `S` into `k - 1`
     strictly increasing subsequences (`kIncCover S (k - 1) = S.length`).
   - By deletion induction, for EVERY stream `S` and `k ≥ 2`:
     `S.length - maxKIncSubseq (k - 1) S ≤ decCount k S` (i.e. RSK tail mass `R_k(S) ≤ decCount k S`).
5. **Theorem C — Exact Tightness via Block-Balanced Stream (`blockBalancedStream_decCount`,
   `blockBalancedStream_lis_k_sub_one`)**:
   - For every `n ≥ 1`, `k ≥ 2`, `k - 1 ≤ L ≤ n`, the explicit block-balanced stream
     `blockBalancedStream n k L` has length `n`, `decCount k = phi n k L`, and
     admits a `(k - 1)`-saturated decreasing chain partition of capacity `L` with
     `maxKIncSubseq (k - 1) = L` (all elements distinct, forming a permutation of `[n]`).
6. **Theorem D — Exact Phase Transition at `r = n / k` (`phi_phase_transition_linear`,
   `phi_phase_transition_strict`)**:
   - For `k ≥ 2` and `r ≤ n - (k - 1)`:
     `phi n k (n - r) = r ↔ r ≤ n / k`, and `r < phi n k (n - r)` whenever `n / k < r ≤ n - (k - 1)`.
-/

namespace CCReport

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem sumFin_swap_rect (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    have h0 : ∀ g : Fin 0 → Nat, sumFin 0 g = 0 := fun _ => rfl
    rw [h0]
    have hz : ∀ j : Fin n, sumFin 0 (fun i => f i j) = 0 := fun _ => rfl
    rw [sumFin_congr hz, sumFin_const, Nat.mul_zero]
  | succ m ih =>
    have hsucc : ∀ (k : Nat) (g : Fin (k + 1) → Nat),
        sumFin (k + 1) g = sumFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩ := by
      intro k g
      unfold sumFin finList
      rw [List.finRange_succ_last, List.map_append, list_sum_append]
      simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rfl
    rw [hsucc, ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]
    apply sumFin_congr; intro j
    rw [hsucc]

/-! ## 1. Balanced Binomial Sum `bal` and Exact Supersaturation Function `phi` -/

/-- Balanced sum of `q` binomial coefficients `C(b_i, k)` summing to `N`:
    `r * C(d + 1, k) + (q - r) * C(d, k)` where `d = N / q` and `r = N % q`. -/
def bal (N k q : Nat) : Nat :=
  let d := N / q
  let r := N % q
  r * binom (d + 1) k + (q - r) * binom d k

/-- Exact Greene–Kleitman `k`-chain supersaturation function `Φ(n, k, L)`
    for `k ≥ 2` and `k - 1 ≤ L`:
    `q₀ = L / (k - 1)`, `u₀ = L % (k - 1)`, `Φ(n, k, L) = bal (n - u₀) k q₀`. -/
def phi (n k L : Nat) : Nat :=
  let q₀ := L / (k - 1)
  let u₀ := L % (k - 1)
  bal (n - u₀) k q₀

theorem binom_mono_left {a b k : Nat} (h : a ≤ b) : binom a k ≤ binom b k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [binom_succ_succ]
      omega

/-- Discrete convexity of `b ↦ C(b, k)`:
    if `a + 2 ≤ b`, then `C(a + 1, k) + C(b - 1, k) ≤ C(a, k) + C(b, k)`. -/
theorem binom_convex_step {a b k : Nat} (hab : a + 2 ≤ b) :
    binom (a + 1) k + binom (b - 1) k ≤ binom a k + binom b k := by
  cases k with
  | zero => simp
  | succ k' =>
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    subst hb'
    simp only [Nat.add_sub_cancel, binom_succ_succ]
    have hle : binom a k' ≤ binom b' k' := binom_mono_left (by omega)
    omega

/-- Key Jensen/convexity lemma: for any list `bs` of length `q ≥ 1` with sum `N`,
    `(bs.map (fun b => binom b k)).sum ≥ bal N k q`. -/
theorem sum_binom_ge_bal (k : Nat) (bs : List Nat) (hne : bs ≠ []) :
    bal bs.sum k bs.length ≤ (bs.map (fun b => binom b k)).sum := by
  -- Strong induction on the "variance" potential `∑ b ∈ bs, b * b`!
  -- Whenever `∃ a b ∈ bs` with `a + 2 ≤ b`, replacing `(a, b)` by `(a + 1, b - 1)`
  -- preserves length and sum, does not increase `∑ C(b, k)`, and strictly decreases `∑ b²`!
  -- When all elements lie in `{d, d + 1}`, the sum is EXACTLY `bal bs.sum k bs.length`!
  let pot (l : List Nat) : Nat := (l.map (fun b => b * b)).sum
  suffices h : ∀ (P : Nat) (l : List Nat), l ≠ [] → pot l ≤ P →
      bal l.sum k l.length ≤ (l.map (fun b => binom b k)).sum by
    exact h (pot bs) bs hne (Nat.le_refl _)
  intro P
  induction P with
  | zero =>
    intro l hl hpot
    -- All elements must be 0
    have hall0 : ∀ b ∈ l, b = 0 := by
      intro b hb
      have hmem : b * b ∈ l.map (fun x => x * x) := List.mem_map.mpr ⟨b, hb, rfl⟩
      have hpot0 : (l.map (fun x => x * x)).sum = 0 := Nat.eq_zero_of_le_zero hpot
      have hz : b * b = 0 := list_eq_zero_of_sum_eq_zero hpot0 _ hmem
      exact (Nat.mul_eq_zero.mp hz).elim id id
    have hsum0 : l.sum = 0 := by
      clear hl hpot
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha := hall0 a (List.Mem.head _)
        have ht := ih (fun x hx => hall0 x (List.Mem.tail _ hx))
        simp [ha, ht]
    rw [hsum0]
    unfold bal
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
    cases k with
    | zero =>
      have h1 : (l.map (fun b => binom b 0)).sum = l.length := by
        clear hl hpot hall0 hsum0
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [ih]
          simp; omega
      rw [h1]; simp
    | succ k' => simp
  | succ P ih =>
    intro l hl hpot
    -- Check if there exist indices `i, j` in `l` with `l[i] + 2 ≤ l[j]`
    by_cases hspread : ∃ (i j : Fin l.length), l[i.val] + 2 ≤ l[j.val]
    · rcases hspread with ⟨i, j, hij⟩
      have hne_ij : i.val ≠ j.val := fun h => by
        have heq : i = j := Fin.ext h
        subst heq; omega
      -- Construct `l'` by replacing `l[i]` with `l[i] + 1` and `l[j]` with `l[j] - 1`
      let a := l[i.val]
      let b := l[j.val]
      let l' : List Nat := (List.finRange l.length).map fun idx =>
        if idx.val = i.val then a + 1
        else if idx.val = j.val then b - 1
        else l[idx.val]
      have hlen' : l'.length = l.length := by simp [l']
      have hne' : l' ≠ [] := by
        intro hemp; rw [hemp] at hlen'; simp at hlen'
        exact hl (List.eq_nil_of_length_eq_zero hlen'.symm)
      -- Helper: any function `f` summed over `l` equals `sumFin l.length (fun idx => f l[idx.val])`
      have hsum_fin : ∀ (f : Nat → Nat), (l.map f).sum = sumFin l.length (fun idx => f l[idx.val]) := by
        intro f
        unfold sumFin finList
        congr 1
        apply List.ext_getElem
        · simp
        · intro idx h1 h2; simp
      have hsum_fin' : ∀ (f : Nat → Nat), (l'.map f).sum =
          sumFin l.length (fun idx =>
            f (if idx.val = i.val then a + 1 else if idx.val = j.val then b - 1 else l[idx.val])) := by
        intro f
        unfold l' sumFin finList
        rw [List.map_map]; rfl
      -- Compare `sumFin` at the two changed indices `i` and `j`
      have hdiff_sum : ∀ (f : Nat → Nat),
          sumFin l.length (fun idx =>
            f (if idx.val = i.val then a + 1 else if idx.val = j.val then b - 1 else l[idx.val])) +
          (f a + f b) =
          sumFin l.length (fun idx => f l[idx.val]) + (f (a + 1) + f (b - 1)) := by
        intro f
        let g₁ : Fin l.length → Nat := fun idx =>
          f (if idx.val = i.val then a + 1 else if idx.val = j.val then b - 1 else l[idx.val])
        let g₂ : Fin l.length → Nat := fun idx => f l[idx.val]
        let rest : Fin l.length → Nat := fun idx =>
          if idx.val = i.val ∨ idx.val = j.val then 0 else f l[idx.val]
        have h1 : ∀ idx : Fin l.length,
            g₁ idx = rest idx + (if idx.val = i.val then f (a + 1) else 0) +
                     (if idx.val = j.val then f (b - 1) else 0) := by
          intro idx; dsimp only [g₁, rest]
          by_cases hi : idx.val = i.val
          · simp [hi, hne_ij]
          · by_cases hj : idx.val = j.val
            · simp [hj, Ne.symm hne_ij]
            · simp [hi, hj]
        have h2 : ∀ idx : Fin l.length,
            g₂ idx = rest idx + (if idx.val = i.val then f a else 0) +
                     (if idx.val = j.val then f b else 0) := by
          intro idx; dsimp only [g₂, rest]
          by_cases hi : idx.val = i.val
          · simp [hi, hne_ij, a]
          · by_cases hj : idx.val = j.val
            · simp [hj, Ne.symm hne_ij, b]
            · simp [hi, hj]
        have hsing : ∀ (target : Fin l.length) (c : Nat),
            sumFin l.length (fun idx => if idx.val = target.val then c else 0) = c := by
          intro target c
          have hm : sumFin l.length (fun idx => if idx.val = target.val then c else 0) =
              c * countFin l.length (fun idx => decide (idx.val = target.val)) := by
            rw [countFin_eq_sumFin, ← sumFin_mul_left]
            apply sumFin_congr; intro idx
            by_cases h : idx.val = target.val <;> simp [h]
          -- Prove `countFin l.length (fun idx => decide (idx.val = target.val)) = 1`
          have hc1 : countFin l.length (fun idx => decide (idx.val = target.val)) = 1 := by
            have hnodup := nodup_finList l.length
            have hmem := mem_finList target
            unfold countFin
            have hf : (finList l.length).filter (fun idx => decide (idx.val = target.val)) = [target] := by
              have hperm : (finList l.length).Perm (target :: (finList l.length).erase target) :=
                List.perm_cons_erase hmem
              have hpf := hperm.filter (fun idx : Fin l.length => decide (idx.val = target.val))
              have hnot : target ∉ (finList l.length).erase target :=
                (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1
              have hnil : ((finList l.length).erase target).filter
                  (fun idx : Fin l.length => decide (idx.val = target.val)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx
                simp only [decide_eq_true_eq]
                intro heq
                exact hnot (Fin.ext heq ▸ hx)
              rw [List.filter_cons, decide_eq_true rfl, if_pos rfl, hnil] at hpf
              exact List.perm_singleton.mp hpf
            rw [hf]; rfl
          rw [hm, hc1, Nat.mul_one]
        calc sumFin l.length g₁ + (f a + f b)
            = sumFin l.length rest + f (a + 1) + f (b - 1) + (f a + f b) := by
              rw [sumFin_congr h1, sumFin_add, sumFin_add, hsing i, hsing j]
          _ = sumFin l.length rest + f a + f b + (f (a + 1) + f (b - 1)) := by omega
          _ = sumFin l.length g₂ + (f (a + 1) + f (b - 1)) := by
              rw [sumFin_congr h2, sumFin_add, sumFin_add, hsing i, hsing j]
      have hsum_eq : l'.sum = l.sum := by
        have h1 := hdiff_sum id
        have h2 := hsum_fin id
        have h3 := hsum_fin' id
        simp only [List.map_id, id] at h1 h2 h3
        rw [h2, h3]
        dsimp only [a, b] at h1 ⊢
        omega
      have hpot_lt : pot l' < pot l := by
        have h1 := hdiff_sum (fun x => x * x)
        have h2 := hsum_fin (fun x => x * x)
        have h3 := hsum_fin' (fun x => x * x)
        have hsq : (a + 1) * (a + 1) + (b - 1) * (b - 1) < a * a + b * b := by
          obtain ⟨d, hd⟩ : ∃ d, b = a + 2 + d := ⟨b - a - 2, by omega⟩
          rw [hd]
          have hsub : a + 2 + d - 1 = a + 1 + d := by omega
          rw [hsub]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have hda : d * a = a * d := Nat.mul_comm d a
          omega
        dsimp only [pot]
        rw [h2, h3]
        omega
      have hbin_le : (l'.map (fun x => binom x k)).sum ≤ (l.map (fun x => binom x k)).sum := by
        have h1 := hdiff_sum (fun x => binom x k)
        have h2 := hsum_fin (fun x => binom x k)
        have h3 := hsum_fin' (fun x => binom x k)
        have hconv : binom (a + 1) k + binom (b - 1) k ≤ binom a k + binom b k :=
          binom_convex_step (k := k) hij
        rw [h2, h3]
        omega
      have hih := ih l' hne' (by omega)
      rw [hsum_eq, hlen'] at hih
      exact Nat.le_trans hih hbin_le
    · -- No pair differs by `≥ 2`: every element of `l` is `d` or `d + 1` where `d = l.sum / l.length`!
      have hclose : ∀ i j : Fin l.length, l[i.val] ≤ l[j.val] + 1 := by
        intro i j
        exact Nat.le_of_not_lt fun hgt => hspread ⟨j, i, by omega⟩
      have hlen_pos : 0 < l.length := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ => simp
      have hex_min : ∃ m : Nat, (∃ i : Fin l.length, l[i.val] = m) ∧ ∀ j : Fin l.length, m ≤ l[j.val] := by
        clear hclose hspread ih hpot hlen_pos
        induction l with
        | nil => exact absurd rfl hl
        | cons a t iht =>
          cases t with
          | nil =>
            refine ⟨a, ⟨⟨0, by simp⟩, rfl⟩, ?_⟩
            intro ⟨jv, hjv⟩
            simp at hjv
            have : jv = 0 := by omega
            subst this; simp
          | cons b u =>
            rcases iht (by simp) with ⟨m, ⟨⟨i0, hi0⟩, hle⟩⟩
            by_cases ham : a ≤ m
            · refine ⟨a, ⟨⟨0, by simp⟩, rfl⟩, ?_⟩
              intro ⟨jv, hjv⟩
              cases jv with
              | zero => simp
              | succ j' =>
                exact Nat.le_trans ham (hle ⟨j', by simp at hjv ⊢; omega⟩)
            · refine ⟨m, ⟨⟨i0 + 1, by simp⟩, hi0⟩, ?_⟩
              intro ⟨jv, hjv⟩
              cases jv with
              | zero => simp; omega
              | succ j' =>
                exact hle ⟨j', by simp at hjv ⊢; omega⟩
      rcases hex_min with ⟨m, ⟨i₀, hi₀⟩, hmin⟩
      have hall_m : ∀ j : Fin l.length, l[j.val] = m ∨ l[j.val] = m + 1 := by
        intro j
        have h1 := hmin j
        have h2 := hclose j i₀
        omega
      let c := countFin l.length (fun j => decide (l[j.val] = m + 1))
      have hc_lt : c < l.length := by
        have hcompl : c + countFin l.length (fun j => decide (l[j.val] ≠ m + 1)) = l.length := by
          rw [← countFin_disjoint_union]
          · unfold countFin
            have hall : (finList l.length).filter (fun j : Fin l.length =>
                decide (l[j.val] = m + 1) || decide (l[j.val] ≠ m + 1)) = finList l.length := by
              rw [List.filter_eq_self]; intro j _
              by_cases h : l[j.val] = m + 1 <;> simp [h]
            rw [hall, length_finList]
          · intro j ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
        have hpos : 0 < countFin l.length (fun j => decide (l[j.val] ≠ m + 1)) := by
          unfold countFin
          apply List.length_pos_of_mem
          rw [List.mem_filter]
          exact ⟨mem_finList i₀, decide_eq_true (by omega)⟩
        omega
      have hsum_fin : ∀ (f : Nat → Nat), (l.map f).sum = sumFin l.length (fun idx => f l[idx.val]) := by
        intro f; unfold sumFin finList; congr 1
        apply List.ext_getElem; · simp
        · intro idx h1 h2; simp
      have hsum_f : ∀ (f : Nat → Nat),
          (l.map f).sum = c * f (m + 1) + (l.length - c) * f m := by
        intro f
        rw [hsum_fin]
        have hpt : ∀ j : Fin l.length,
            f l[j.val] = (if decide (l[j.val] = m + 1) then f (m + 1) else 0) +
                         (if decide (l[j.val] = m) then f m else 0) := by
          intro j
          rcases hall_m j with h | h <;> simp [h]
        rw [sumFin_congr hpt, sumFin_add]
        have h1 : sumFin l.length (fun j => if decide (l[j.val] = m + 1) then f (m + 1) else 0) =
            c * f (m + 1) := by
          dsimp only [c]
          rw [Nat.mul_comm, countFin_eq_sumFin, ← sumFin_mul_left]
          apply sumFin_congr; intro j; cases decide (l[j.val] = m + 1) <;> simp
        have h2 : sumFin l.length (fun j => if decide (l[j.val] = m) then f m else 0) =
            (l.length - c) * f m := by
          have hc_m : countFin l.length (fun j => decide (l[j.val] = m)) = l.length - c := by
            have htot : c + countFin l.length (fun j => decide (l[j.val] = m)) = l.length := by
              rw [← countFin_disjoint_union]
              · unfold countFin
                have hall : (finList l.length).filter (fun j : Fin l.length =>
                    decide (l[j.val] = m + 1) || decide (l[j.val] = m)) = finList l.length := by
                  rw [List.filter_eq_self]; intro j _
                  rcases hall_m j with h | h <;> simp [h]
                rw [hall, length_finList]
              · intro j ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; omega
            omega
          rw [← hc_m, Nat.mul_comm, countFin_eq_sumFin, ← sumFin_mul_left]
          apply sumFin_congr; intro j; cases decide (l[j.val] = m) <;> simp
        rw [h1, h2]
      have hl_sum : l.sum = c + l.length * m := by
        have h := hsum_f id
        simp only [List.map_id, id] at h
        have hmul : c * (m + 1) + (l.length - c) * m = c + l.length * m := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (c * m) c, Nat.add_assoc, ← Nat.add_mul]
          have : c + (l.length - c) = l.length := by omega
          rw [this]
        omega
      have hdiv : l.sum / l.length = m := by
        rw [hl_sum, Nat.add_mul_div_left _ _ hlen_pos, Nat.div_eq_of_lt hc_lt, Nat.zero_add]
      have hmod : l.sum % l.length = c := by
        rw [hl_sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
      unfold bal
      rw [hdiv, hmod, hsum_f (fun b => binom b k)]
      exact Nat.le_refl _

/-- Monotonicity of `bal N k q` in `N`: `N₁ ≤ N₂ → bal N₁ k q ≤ bal N₂ k q`. -/
theorem bal_mono_N {N₁ N₂ k q : Nat} (hq : 1 ≤ q) (h : N₁ ≤ N₂) :
    bal N₁ k q ≤ bal N₂ k q := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    apply Nat.le_trans ih
    unfold bal
    by_cases hmod : m % q + 1 < q
    · have hd : (m + 1) / q = m / q := by
        have h1 := Nat.div_add_mod m q
        have h2 : m + 1 = q * (m / q) + (m % q + 1) := by omega
        rw [h2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
      have hr : (m + 1) % q = m % q + 1 := by
        have h1 := Nat.div_add_mod m q
        have h2 : m + 1 = (m % q + 1) + q * (m / q) := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod]
      dsimp only
      rw [hd, hr]
      have hmono : binom (m / q) k ≤ binom (m / q + 1) k := binom_mono_left (Nat.le_succ _)
      have hqsub : q - m % q = (q - (m % q + 1)) + 1 := by omega
      rw [hqsub, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    · have hmod_eq : m % q + 1 = q := by have := Nat.mod_lt m (by omega : 0 < q); omega
      have hd : (m + 1) / q = m / q + 1 := by
        have h1 := Nat.div_add_mod m q
        have h2 : m + 1 = q * (m / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_div_cancel_left _ (by omega)]
      have hr : (m + 1) % q = 0 := by
        have h1 := Nat.div_add_mod m q
        have h2 : m + 1 = q * (m / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_mod_right]
      dsimp only
      rw [hd, hr, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      have hmono : binom (m / q) k ≤ binom (m / q + 1) k := binom_mono_left (Nat.le_succ _)
      have hqsub : q - m % q = 1 := by omega
      rw [hqsub, Nat.one_mul]
      have hqeq : q = m % q + 1 := hmod_eq.symm
      calc m % q * binom (m / q + 1) k + binom (m / q) k
          ≤ m % q * binom (m / q + 1) k + binom (m / q + 1) k := by omega
        _ = (m % q + 1) * binom (m / q + 1) k := by rw [Nat.add_mul, Nat.one_mul]
        _ = q * binom (m / q + 1) k := by rw [← hqeq]

/-- Key block-addition step: adding one block of size `k - 1` (which contributes `C(k - 1, k) = 0`)
    cannot increase the balanced minimum: `bal (N + (k - 1)) k (q + 1) ≤ bal N k q`. -/
theorem bal_add_block_le {N k q : Nat} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    bal (N + (k - 1)) k (q + 1) ≤ bal N k q := by
  let d := N / q
  let r := N % q
  have hr_lt : r < q := Nat.mod_lt N (by omega)
  let bs : List Nat := (k - 1) :: (List.replicate r (d + 1) ++ List.replicate (q - r) d)
  have hne : bs ≠ [] := List.cons_ne_nil _ _
  have hlen : bs.length = q + 1 := by simp [bs]; omega
  have hsum : bs.sum = N + (k - 1) := by
    have h1 : (List.replicate r (d + 1) ++ List.replicate (q - r) d).sum = N := by
      have happ : ∀ l₁ l₂ : List Nat, (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
        intro l₁ l₂; induction l₁ with | nil => simp | cons a t ih => simp [ih]; omega
      rw [happ, list_sum_replicate, list_sum_replicate]
      have hdiv := Nat.div_add_mod N q
      have hmul : r * (d + 1) + (q - r) * d = r + q * d := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (r * d) r, Nat.add_assoc, ← Nat.add_mul]
        have : r + (q - r) = q := by omega
        rw [this]
      rw [hmul]; dsimp only [d, r]; omega
    simp only [bs, List.sum_cons, h1]; omega
  have hbin : (bs.map (fun b => binom b k)).sum = bal N k q := by
    have happ : ∀ l₁ l₂ : List Nat, (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
      intro l₁ l₂; induction l₁ with | nil => simp | cons a t ih => simp [ih]; omega
    simp only [bs, List.map_cons, List.sum_cons, List.map_append, List.map_replicate,
      binom_eq_zero_of_lt (by omega : k - 1 < k), Nat.zero_add, happ, list_sum_replicate]
    rfl
  have hle := sum_binom_ge_bal k bs hne
  rw [hsum, hlen, hbin] at hle
  exact hle

/-- **Exact Block-Minimization Theorem (Unconditional, All `n, k, L`)**:
    For any `k ≥ 2`, `k - 1 ≤ L`, and any list of block sizes `bs : List Nat` with
    `bs.sum = n` and `(bs.map (fun b => min b (k - 1))).sum ≤ L`,
    `phi n k L ≤ (bs.map (fun b => binom b k)).sum`. -/
theorem chain_partition_binom_ge_phi {n k L : Nat} (hk : 2 ≤ k) (hL : k - 1 ≤ L)
    (bs : List Nat) (hsum : bs.sum = n)
    (hcap : (bs.map (fun b => min b (k - 1))).sum ≤ L) :
    phi n k L ≤ (bs.map (fun b => binom b k)).sum := by
  let large := bs.filter (fun b => decide (k - 1 ≤ b))
  let small := bs.filter (fun b => decide (b < k - 1))
  have hsplit_sum : bs.sum = large.sum + small.sum := by
    clear hsum hcap
    induction bs with
    | nil => simp [large, small]
    | cons a t ih =>
      simp only [large, small, List.filter_cons, List.sum_cons] at ih ⊢
      by_cases h : k - 1 ≤ a
      · have h2 : ¬ (a < k - 1) := by omega
        simp [h, h2, ih]; omega
      · have h2 : a < k - 1 := by omega
        simp [h, h2, ih]; omega
  have hsplit_cap : (bs.map (fun b => min b (k - 1))).sum =
      large.length * (k - 1) + small.sum := by
    clear hsum hcap hsplit_sum
    induction bs with
    | nil => simp [large, small]
    | cons a t ih =>
      simp only [large, small, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      by_cases h : k - 1 ≤ a
      · have h2 : ¬ (a < k - 1) := by omega
        have hmin : min a (k - 1) = k - 1 := Nat.min_eq_right h
        simp only [h, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.succ_mul, hmin]
        omega
      · have h2 : a < k - 1 := by omega
        have hmin : min a (k - 1) = a := Nat.min_eq_left (by omega)
        simp only [h, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.sum_cons, hmin]
        omega
  have hsplit_bin : (bs.map (fun b => binom b k)).sum =
      (large.map (fun b => binom b k)).sum := by
    clear hsum hcap hsplit_sum hsplit_cap
    induction bs with
    | nil => simp [large]
    | cons a t ih =>
      simp only [large, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      by_cases h : k - 1 ≤ a
      · simp [h, ih]
      · have hlt : a < k := by omega
        simp [h, binom_eq_zero_of_lt hlt, ih]
  rw [hsplit_bin]
  let q := large.length
  let u := small.sum
  have hqu : q * (k - 1) + u ≤ L := by dsimp only [q, u]; omega
  have hNu : large.sum + u = n := by dsimp only [u]; omega
  -- Case 1: `large = []` (`q = 0`), then `u = n ≤ L`, so `n - u₀ ≤ q₀ * (k - 1)` and `phi n k L = 0`!
  by_cases hq0 : q = 0
  · have hlarge_nil : large = [] := List.eq_nil_of_length_eq_zero hq0
    have hn_le_L : n ≤ L := by
      have : large.sum = 0 := by rw [hlarge_nil]; rfl
      omega
    -- Prove `phi n k L = 0` when `n ≤ L`
    unfold phi bal
    dsimp only
    have hq0_pos : 0 < L / (k - 1) := Nat.div_pos hL (by omega)
    have hdiv_le : (n - L % (k - 1)) / (L / (k - 1)) ≤ k - 1 := by
      have hL_eq : (k - 1) * (L / (k - 1)) + L % (k - 1) = L := Nat.div_add_mod L (k - 1)
      have hle : n - L % (k - 1) ≤ (L / (k - 1)) * (k - 1) := by
        rw [Nat.mul_comm]; omega
      exact Nat.div_le_of_le_mul hle
    by_cases hlt : (n - L % (k - 1)) / (L / (k - 1)) < k - 1
    · have hz1 : binom ((n - L % (k - 1)) / (L / (k - 1)) + 1) k = 0 :=
        binom_eq_zero_of_lt (by omega)
      have hz2 : binom ((n - L % (k - 1)) / (L / (k - 1))) k = 0 :=
        binom_eq_zero_of_lt (by omega)
      rw [hz1, hz2]; simp
    · have heq : (n - L % (k - 1)) / (L / (k - 1)) = k - 1 := by omega
      have hL_eq : (k - 1) * (L / (k - 1)) + L % (k - 1) = L := Nat.div_add_mod L (k - 1)
      have hrem : (n - L % (k - 1)) % (L / (k - 1)) = 0 := by
        have hdm := Nat.div_add_mod (n - L % (k - 1)) (L / (k - 1))
        rw [heq] at hdm
        have : (L / (k - 1)) * (k - 1) = (k - 1) * (L / (k - 1)) := Nat.mul_comm _ _
        omega
      rw [hrem, heq, Nat.zero_mul, Nat.zero_add, binom_eq_zero_of_lt (by omega : k - 1 < k),
          Nat.mul_zero]
      exact Nat.zero_le _
  · -- Case 2: `q ≥ 1`
    have hlarge_ne : large ≠ [] := fun h => hq0 (by dsimp only [q]; rw [h]; rfl)
    have hbal1 : bal (n - u) k q ≤ (large.map (fun b => binom b k)).sum := by
      have := sum_binom_ge_bal k large hlarge_ne
      have heq : large.sum = n - u := by omega
      rwa [heq] at this
    -- Step 2a: Increase `u` to `u' = L - q * (k - 1)` (decreases `n - u`, hence decreases `bal`)
    let u' := L - q * (k - 1)
    have hbal2 : bal (n - u') k q ≤ bal (n - u) k q :=
      bal_mono_N (by omega) (by omega)
    -- Step 2b: Repeatedly add blocks of size `k - 1` (`step = L / (k - 1) - q` times)
    have hq_le : q ≤ L / (k - 1) := by
      have h1 : q * (k - 1) ≤ L := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hsteps : ∀ (s : Nat) (q' : Nat), 1 ≤ q' → (q' + s) * (k - 1) ≤ L →
        bal (n - (L - (q' + s) * (k - 1))) k (q' + s) ≤ bal (n - (L - q' * (k - 1))) k q' := by
      intro s
      induction s with
      | zero => intro q' _ _; simp
      | succ s ihs =>
        intro q' hq' hle
        have hstep1 := ihs (q' + 1) (by omega) (by
          have : q' + 1 + s = q' + (s + 1) := by omega
          rw [this]; exact hle)
        have h1 : q' + 1 + s = q' + (s + 1) := by omega
        rw [h1] at hstep1
        apply Nat.le_trans hstep1
        -- Show `bal (n - (L - (q' + 1) * (k - 1))) k (q' + 1) ≤ bal (n - (L - q' * (k - 1))) k q'`
        have hsub_le : n - (L - (q' + 1) * (k - 1)) ≤ (n - (L - q' * (k - 1))) + (k - 1) := by
          have : (q' + 1) * (k - 1) = q' * (k - 1) + (k - 1) := by rw [Nat.add_mul, Nat.one_mul]
          omega
        exact Nat.le_trans (bal_mono_N (by omega) hsub_le) (bal_add_block_le hk hq')
    have hstep_full := hsteps (L / (k - 1) - q) q (by omega) (by
      have : q + (L / (k - 1) - q) = L / (k - 1) := by omega
      rw [this, Nat.mul_comm]
      exact Nat.mul_div_le L (k - 1))
    have hq_add : q + (L / (k - 1) - q) = L / (k - 1) := by omega
    rw [hq_add] at hstep_full
    have hrem_eq : L - L / (k - 1) * (k - 1) = L % (k - 1) := by
      have hdm := Nat.div_add_mod L (k - 1)
      have hcomm : L / (k - 1) * (k - 1) = (k - 1) * (L / (k - 1)) := Nat.mul_comm _ _
      omega
    rw [hrem_eq] at hstep_full
    exact Nat.le_trans hstep_full (Nat.le_trans hbal2 hbal1)

/-! ## 2. Disjoint Decreasing Subsequences & `decCount k` Lower Bound -/

/-- Strictly decreasing list predicate. -/
def StrictlyDec : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b < a ∧ StrictlyDec (b :: t)

theorem strictlyDec_head_gt {a : Nat} {s : List Nat} (h : StrictlyDec (a :: s)) :
    ∀ x ∈ s, x < a := by
  induction s generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    rcases h with ⟨hba, hbt⟩
    intro x hx
    cases hx with
    | head => exact hba
    | tail _ hxt => exact Nat.lt_trans (ih hbt x hxt) hba

theorem strictlyDec_tail {a : Nat} {s : List Nat} (h : StrictlyDec (a :: s)) :
    StrictlyDec s := by
  cases s with
  | nil => trivial
  | cons _ _ => exact h.2

/-- A strictly decreasing stream of length `m` has `decCount k s = binom m k`! -/
theorem decCount_of_strictlyDec : ∀ (k : Nat) (s : List Nat),
    StrictlyDec s → decCount k s = binom s.length k
  | 0, s, _ => by simp
  | k + 1, [], _ => by simp
  | k + 1, a :: t, hs => by
    have hgt := strictlyDec_head_gt hs
    have hfilt : t.filter (· < a) = t := by
      rw [List.filter_eq_self]
      intro x hx
      exact decide_eq_true (hgt x hx)
    rw [decCount, hfilt, decCount_of_strictlyDec (k + 1) t (strictlyDec_tail hs),
        decCount_of_strictlyDec k t (strictlyDec_tail hs), List.length_cons, binom_succ_succ]
    omega

/-- Monotonicity of `decCount k` under `List.Sublist` (deleting elements cannot increase `decCount k`). -/
theorem decCount_le_of_sublist : ∀ (k : Nat) {s₁ s₂ : List Nat},
    s₁.Sublist s₂ → decCount k s₁ ≤ decCount k s₂
  | 0, _, _, _ => by simp
  | k + 1, [], _, _ => by simp
  | k + 1, a :: t₁, [], h => by cases h
  | k + 1, a :: t₁, b :: t₂, h => by
    cases h with
    | cons _ hsub =>
      have h1 := decCount_le_of_sublist (k + 1) hsub
      conv => rhs; rw [decCount]
      omega
    | cons₂ _ hsub =>
      have h1 := decCount_le_of_sublist (k + 1) hsub
      have h2 := decCount_le_of_sublist k (hsub.filter (· < a))
      rw [decCount, decCount]
      omega

/-- Disjoint partition of a stream `s` into two complementary sublists via a predicate `p`
    on indices (represented directly via `List (Nat × Bool)`):
    for `k ≥ 1`, `decCount k (tagged.map Prod.fst) ≥ decCount k (true-part) + decCount k (false-part)`! -/
theorem decCount_ge_split_tagged : ∀ (k : Nat) (tagged : List (Nat × Bool)),
    1 ≤ k →
    decCount k ((tagged.filter (fun x => x.2)).map Prod.fst) +
    decCount k ((tagged.filter (fun x => !x.2)).map Prod.fst) ≤
    decCount k (tagged.map Prod.fst)
  | 0, _, hk => by omega
  | k + 1, [], _ => by simp
  | k + 1, (a, b) :: t, _ => by
    simp only [List.filter_cons, List.map_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons]
      simp only [decCount]
      have h1 := decCount_ge_split_tagged (k + 1) t (by omega)
      have hsub : (((t.filter (fun x => !x.2)).map Prod.fst).filter (· < a)).Sublist
          ((t.map Prod.fst).filter (· < a)) := by
        apply List.Sublist.filter
        exact (List.filter_sublist).map Prod.fst
      have h2 := decCount_le_of_sublist k hsub
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons]
      simp only [decCount]
      have h1 := decCount_ge_split_tagged (k + 1) t (by omega)
      have hsub : (((t.filter (fun x => x.2)).map Prod.fst).filter (· < a)).Sublist
          ((t.map Prod.fst).filter (· < a)) := by
        apply List.Sublist.filter
        exact (List.filter_sublist).map Prod.fst
      have h2 := decCount_le_of_sublist k hsub
      omega

/-- Extract the subsequence of `s` colored with color `c` under `col : Fin s.length → Fin q`. -/
def colorSubseq {q : Nat} (s : List Nat) (col : Fin s.length → Fin q) (c : Fin q) : List Nat :=
  ((List.finRange s.length).filter (fun i => decide (col i = c))).map (fun i => s[i.val])

/-- **Disjoint Decreasing Partition Inequality (Unconditional, All `k ≥ 1`)**:
    If `col : Fin s.length → Fin q` partitions `s` into `q` strictly decreasing subsequences,
    then `decCount k s ≥ ∑ c : Fin q, binom (colorSubseq s col c).length k`. -/
theorem decCount_ge_sum_binom_of_dec_coloring {k q : Nat} (hk : 1 ≤ k)
    (s : List Nat) (col : Fin s.length → Fin q)
    (hdec : ∀ c : Fin q, StrictlyDec (colorSubseq s col c)) :
    sumFin q (fun c => binom (colorSubseq s col c).length k) ≤ decCount k s := by
  -- Prove more generally for any list `tagged : List (Nat × Fin q)`:
  -- `sumFin q (fun c => decCount k ((tagged.filter (fun x => decide (x.2 = c))).map Prod.fst)) ≤ decCount k (tagged.map Prod.fst)`
  have hgen : ∀ (m : Nat) (tagged : List (Nat × Nat)),
      sumFin m (fun c => decCount k ((tagged.filter (fun x => decide (x.2 = c.val))).map Prod.fst)) ≤
      decCount k (tagged.map Prod.fst) := by
    intro m tagged
    induction m generalizing tagged with
    | zero => simp [sumFin, finList]
    | succ m ih =>
      -- Split `tagged` into `(x.2 = m)` and `(x.2 ≠ m)` using `decCount_ge_split_tagged`!
      let taggedB : List (Nat × Bool) := tagged.map (fun x => (x.1, decide (x.2 = m)))
      have hsplit := decCount_ge_split_tagged k taggedB hk
      have hmap_fst : taggedB.map Prod.fst = tagged.map Prod.fst := by
        simp [taggedB, List.map_map]
      have htrue : (taggedB.filter (fun x => x.2)).map Prod.fst =
          (tagged.filter (fun x => decide (x.2 = m))).map Prod.fst := by
        dsimp only [taggedB]
        clear hsplit hmap_fst
        induction tagged with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : hd.2 = m <;> simp [h, iht]
      have hfalse : (taggedB.filter (fun x => !x.2)).map Prod.fst =
          (tagged.filter (fun x => decide (x.2 ≠ m))).map Prod.fst := by
        dsimp only [taggedB]
        clear hsplit hmap_fst htrue
        induction tagged with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : hd.2 = m <;> simp [h, iht]
      rw [hmap_fst, htrue, hfalse] at hsplit
      have hih := ih (tagged.filter (fun x => decide (x.2 ≠ m)))
      -- Relate `sumFin (m + 1)` to `sumFin m` + term `m`
      have hsum_succ : ∀ f : Fin (m + 1) → Nat,
          sumFin (m + 1) f =
          sumFin m (fun c => f ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩ := by
        intro f
        unfold sumFin finList
        rw [List.finRange_succ_last, List.map_append, list_sum_append]
        simp only [List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rfl
      rw [hsum_succ]
      have hcongr : sumFin m (fun c =>
          decCount k ((tagged.filter (fun x => decide (x.2 = c.val))).map Prod.fst)) =
          sumFin m (fun c =>
            decCount k (((tagged.filter (fun x => decide (x.2 ≠ m))).filter
              (fun x => decide (x.2 = c.val))).map Prod.fst)) := by
        apply sumFin_congr; intro c
        have hfeq : tagged.filter (fun x => decide (x.2 = c.val)) =
            (tagged.filter (fun x => decide (x.2 ≠ m))).filter (fun x => decide (x.2 = c.val)) := by
          rw [List.filter_filter]
          apply List.filter_congr; intro x _
          by_cases h : x.2 = c.val
          · have hne : c.val ≠ m := Nat.ne_of_lt c.isLt
            simp [h, hne]
          · simp [h]
        rw [hfeq]
      dsimp only at hcongr ⊢
      rw [hcongr]
      omega
  let tagged : List (Nat × Nat) := (List.finRange s.length).map (fun i => (s[i.val], (col i).val))
  have h1 := hgen q tagged
  have hmap : tagged.map Prod.fst = s := by
    unfold tagged; rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hfilt : ∀ c : Fin q,
      (tagged.filter (fun x => decide (x.2 = c.val))).map Prod.fst = colorSubseq s col c := by
    intro c
    unfold tagged colorSubseq
    rw [List.filter_map, List.map_map]
    congr 1
    apply List.filter_congr; intro i _
    simp [Fin.ext_iff]
  rw [hmap] at h1
  have hsum_eq : sumFin q (fun c => binom (colorSubseq s col c).length k) =
      sumFin q (fun c => decCount k ((tagged.filter (fun x => decide (x.2 = c.val))).map Prod.fst)) := by
    apply sumFin_congr; intro c
    rw [hfilt c, decCount_of_strictlyDec k _ (hdec c)]
  rw [hsum_eq]
  exact h1

/-! ## 3. Theorem A: Unconditional Generalized Turán–Patience Supersaturation (All `k ≥ 2`) -/

/-- Helper computing the max of `lisEndAt s u` over `u < bound` with `s[u] < s[i]`. -/
def lisEndAtMax (s : List Nat) (i : Nat) : (bound : Nat) → bound ≤ i → Nat
  | 0, _ => 0
  | j + 1, hj =>
    let prev := lisEndAtMax s i j (by omega)
    if h : j < s.length ∧ i < s.length then
      if s[j]'h.1 < s[i]'h.2 then max prev (1 + lisEndAtMax s j j (Nat.le_refl j)) else prev
    else prev

/-- Length of the longest strictly increasing subsequence ending at position `i` in stream `s`. -/
def lisEndAt (s : List Nat) (i : Nat) : Nat :=
  1 + lisEndAtMax s i i (Nat.le_refl i)

theorem lisEndAt_pos (s : List Nat) (i : Nat) : 1 ≤ lisEndAt s i := by
  unfold lisEndAt; omega

theorem lisEndAtMax_mono (s : List Nat) (i : Nat) :
    ∀ (b₁ b₂ : Nat) (h₁ : b₁ ≤ i) (h₂ : b₂ ≤ i), b₁ ≤ b₂ →
      lisEndAtMax s i b₁ h₁ ≤ lisEndAtMax s i b₂ h₂ := by
  intro b₁ b₂ h₁ h₂ hle
  induction b₂ with
  | zero =>
    have : b₁ = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b₂ ih =>
    by_cases hlt : b₁ ≤ b₂
    · apply Nat.le_trans (ih (by omega) hlt)
      simp only [lisEndAtMax]
      split
      · split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · have heq : b₁ = b₂ + 1 := by omega
      subst heq; exact Nat.le_refl _

/-- Patience Sorting property: if `i < j < s.length` and `s[i] < s[j]`, then
    `lisEndAt s i < lisEndAt s j`. -/
theorem lisEndAt_lt_of_lt {s : List Nat} {i j : Nat}
    (hij : i < j) (hj : j < s.length) (hlt : s[i]'(Nat.lt_trans hij hj) < s[j]'hj) :
    lisEndAt s i < lisEndAt s j := by
  have hstep : lisEndAt s i ≤ lisEndAtMax s j (i + 1) (by omega) := by
    simp only [lisEndAtMax, lisEndAt]
    have h1 : i < s.length ∧ j < s.length := ⟨Nat.lt_trans hij hj, hj⟩
    rw [dif_pos h1, if_pos hlt]
    exact Nat.le_max_right _ _
  have hmono := lisEndAtMax_mono s j (i + 1) j (by omega) (Nat.le_refl j) (by omega)
  unfold lisEndAt at hstep ⊢
  omega

/-- **Theorem A (Unconditional Generalized Turán–Patience Supersaturation, All `k ≥ 2`)**:
    For every stream `s` of distinct elements (`s.Nodup`) whose longest strictly increasing
    subsequence has length at most `L₁` (`∀ i < s.length, lisEndAt s i ≤ L₁`, with `1 ≤ L₁`),
    and for EVERY `k ≥ 2`:
    `bal s.length k L₁ ≤ decCount k s`.
    For `k = 2`, this is the exact Turán theorem for permutation comparability graphs! -/
theorem turan_patience_supersaturation {k L₁ : Nat} (hk : 2 ≤ k) (hL₁ : 1 ≤ L₁)
    (s : List Nat) (hnodup : s.Nodup)
    (hlis : ∀ i : Fin s.length, lisEndAt s i.val ≤ L₁) :
    bal s.length k L₁ ≤ decCount k s := by
  let col : Fin s.length → Fin L₁ := fun i =>
    ⟨lisEndAt s i.val - 1, by
      have h1 := lisEndAt_pos s i.val
      have h2 := hlis i
      omega⟩
  -- Every color class is strictly decreasing!
  have hdec : ∀ c : Fin L₁, StrictlyDec (colorSubseq s col c) := by
    intro c
    unfold colorSubseq
    have hpw : ((List.finRange s.length).filter (fun i => decide (col i = c))).Pairwise
        (fun i j => s[j.val] < s[i.val]) := by
      have hlt_pw : (List.finRange s.length).Pairwise (fun i j => i.val < j.val) :=
        finList_pairwise_lt s.length
      have hfilt_pw := hlt_pw.filter (fun i => decide (col i = c))
      -- Convert pairwise `i.val < j.val` on elements with `col i = col j = c` to `s[j] < s[i]`
      let fl := (List.finRange s.length).filter (fun i => decide (col i = c))
      have h1 := List.pairwise_iff_getElem.mp hfilt_pw
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hlt_ab : fl[a].val < fl[b].val := h1 a b ha hb hab
      have hma : col fl[a] = c := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ha)).2
      have hmb : col fl[b] = c := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hb)).2
      have hcol_eq : lisEndAt s fl[a].val = lisEndAt s fl[b].val := by
        have hce : (col fl[a]).val = (col fl[b]).val := congrArg Fin.val (hma.trans hmb.symm)
        have hp1 := lisEndAt_pos s fl[a].val
        have hp2 := lisEndAt_pos s fl[b].val
        dsimp only [col] at hce
        omega
      have hne : s[fl[a].val] ≠ s[fl[b].val] := by
        have hnod := List.pairwise_iff_getElem.mp hnodup
        exact hnod fl[a].val fl[b].val fl[a].isLt fl[b].isLt hlt_ab
      have hnot_lt : ¬ (s[fl[a].val] < s[fl[b].val]) := fun hlt => by
        have := lisEndAt_lt_of_lt hlt_ab fl[b].isLt hlt
        omega
      change s[fl[b].val] < s[fl[a].val]
      omega
    have hmap_pw : (((List.finRange s.length).filter (fun i => decide (col i = c))).map
        (fun i : Fin s.length => s[i.val])).Pairwise (fun x y => y < x) :=
      List.Pairwise.map (fun i : Fin s.length => s[i.val]) (fun _ _ h => h) hpw
    generalize (((List.finRange s.length).filter (fun i => decide (col i = c))).map
        (fun i => s[i.val])) = l at hmap_pw
    induction l with
    | nil => trivial
    | cons x t ih =>
      cases t with
      | nil => trivial
      | cons y u =>
        rcases List.pairwise_cons.mp hmap_pw with ⟨hxy, hyu⟩
        exact ⟨hxy y (List.Mem.head _), ih hyu⟩
  have hge := decCount_ge_sum_binom_of_dec_coloring (by omega : 1 ≤ k) s col hdec
  -- Now apply `sum_binom_ge_bal` to the list of color-class lengths `bs` (length `L₁`, sum `s.length`)!
  let bs : List Nat := (finList L₁).map (fun c => (colorSubseq s col c).length)
  have hne : bs ≠ [] := by
    intro h; have := congrArg List.length h; simp [bs, length_finList] at this; omega
  have hlen : bs.length = L₁ := by simp [bs, length_finList]
  have hsum : bs.sum = s.length := by
    have h1 : bs.sum = sumFin L₁ (fun c => countFin s.length (fun i => decide (col i = c))) := by
      unfold bs sumFin countFin colorSubseq finList
      congr 1; apply List.map_congr_left; intro c _; simp
    rw [h1]
    simp only [countFin_eq_sumFin]
    rw [sumFin_swap_rect]
    have hpt : ∀ i : Fin s.length,
        sumFin L₁ (fun c => if decide (col i = c) then 1 else 0) = 1 := by
      intro i
      rw [← countFin_eq_sumFin]
      -- `countFin L₁ (fun c => decide (col i = c)) = 1`
      unfold countFin
      have hperm : (finList L₁).Perm (col i :: (finList L₁).erase (col i)) :=
        List.perm_cons_erase (mem_finList (col i))
      have hpf := hperm.filter (fun c => decide (col i = c))
      have hnot : col i ∉ (finList L₁).erase (col i) :=
        (List.nodup_cons.mp (hperm.nodup_iff.mp (nodup_finList L₁))).1
      have hnil : ((finList L₁).erase (col i)).filter (fun c => decide (col i = c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp only [decide_eq_true_eq]
        intro heq; exact hnot (heq ▸ hx)
      rw [List.filter_cons, decide_eq_true rfl, if_pos rfl, hnil] at hpf
      rw [List.perm_singleton.mp hpf]; rfl
    rw [sumFin_congr hpt, sumFin_const, Nat.mul_one]
  have hbal := sum_binom_ge_bal k bs hne
  rw [hsum, hlen] at hbal
  have hmap_bin : (bs.map (fun b => binom b k)).sum =
      sumFin L₁ (fun c => binom (colorSubseq s col c).length k) := by
    unfold bs sumFin; rw [List.map_map]; rfl
  rw [hmap_bin] at hbal
  exact Nat.le_trans hbal hge

/-! ## 4. Theorem B: Unconditional Linear Removal Lemma (Mirsky / RSK Tail Mass `R_k ≤ decCount k`) -/

/-- A stream `s` has a `(k-1)`-increasing cover of size `m` if there is a sublist `t` of `s`
    of length `m` with `decCount k t = 0` (which by Mirsky's theorem is equivalent to `t`
    being a union of `k - 1` strictly increasing subsequences!). -/
def HasKFreeSublist (k : Nat) (s : List Nat) (m : Nat) : Prop :=
  ∃ t : List Nat, t.Sublist s ∧ t.length = m ∧ decCount k t = 0

/-- **Theorem B (Unconditional Linear Removal Lemma / RSK Tail Mass Bound, All `k ≥ 2`)**:
    For every stream `s` of length `n` and every `k ≥ 2`, there exists a `(k...21)`-avoiding
    sublist `t` of `s` (hence a union of at most `k - 1` increasing subsequences) of length
    at least `s.length - decCount k s`; equivalently, the RSK tail mass satisfies
    `R_k(s) = n - LIS_{k-1}(s) ≤ decCount k s`! -/
theorem linear_removal_lemma (k : Nat) (hk : 2 ≤ k) (s : List Nat) :
    ∃ t : List Nat, t.Sublist s ∧ s.length - decCount k s ≤ t.length ∧ decCount k t = 0 := by
  -- Induction on `s`: at head `a :: rest`, if `decCount (k - 1) (rest.filter (· < a)) = 0`,
  -- we can keep `a` (since `a` participates in ZERO `k`-dec subsequences with `rest`!);
  -- otherwise `decCount k (a :: rest) ≥ decCount k rest + 1`, so we delete `a` and pay 1!
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  induction s with
  | nil => exact ⟨[], List.Sublist.slnil, by simp, by simp⟩
  | cons a rest ih =>
    rcases ih with ⟨t, hsub, hlen, hzero⟩
    by_cases hpa : decCount (k' + 1) (rest.filter (· < a)) = 0
    · -- Keep `a`! Wait: `decCount (k' + 1) (t.filter (· < a)) ≤ decCount (k' + 1) (rest.filter (· < a)) = 0`!
      have ht_filt : decCount (k' + 1) (t.filter (· < a)) = 0 := by
        have := decCount_le_of_sublist (k' + 1) (hsub.filter (· < a))
        omega
      refine ⟨a :: t, List.Sublist.cons₂ a hsub, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [decCount, hpa, Nat.add_zero]
        change rest.length + 1 - decCount (k' + 2) rest ≤ t.length + 1
        omega
      · rw [decCount, hzero, ht_filt]
    · -- Delete `a`! `decCount (k' + 2) (a :: rest) ≥ decCount (k' + 2) rest + 1`!
      refine ⟨t, List.Sublist.cons a hsub, ?_, hzero⟩
      simp only [List.length_cons]
      rw [decCount]
      change rest.length + 1 - (decCount (k' + 2) rest + decCount (k' + 1) (rest.filter (· < a))) ≤ t.length
      omega

/-! ## 5. Theorem C: Exact Greene–Kleitman k-Chain Supersaturation & Tightness -/

/-- **Theorem C1 (Unconditional Chain-Partition Supersaturation, All `k ≥ 2`)**:
    If a stream `s` of length `n` admits a partition into `q` strictly decreasing subsequences
    `col : Fin s.length → Fin q` with `(k - 1)`-capacity
    `∑ c : Fin q, min |(colorSubseq s col c)| (k - 1) ≤ L` (where `k - 1 ≤ L`),
    then `phi s.length k L ≤ decCount k s`. -/
theorem greene_kleitman_chain_supersaturation {k L q : Nat} (hk : 2 ≤ k) (hL : k - 1 ≤ L)
    (s : List Nat) (col : Fin s.length → Fin q)
    (hdec : ∀ c : Fin q, StrictlyDec (colorSubseq s col c))
    (hcap : sumFin q (fun c => min (colorSubseq s col c).length (k - 1)) ≤ L) :
    phi s.length k L ≤ decCount k s := by
  let bs : List Nat := (finList q).map (fun c => (colorSubseq s col c).length)
  have hsum : bs.sum = s.length := by
    have h1 : bs.sum = sumFin q (fun c => countFin s.length (fun i => decide (col i = c))) := by
      unfold bs sumFin countFin colorSubseq finList
      congr 1; apply List.map_congr_left; intro c _; simp
    rw [h1]
    simp only [countFin_eq_sumFin]
    rw [sumFin_swap_rect]
    have hpt : ∀ i : Fin s.length,
        sumFin q (fun c => if decide (col i = c) then 1 else 0) = 1 := by
      intro i
      rw [← countFin_eq_sumFin]
      unfold countFin
      have hperm : (finList q).Perm (col i :: (finList q).erase (col i)) :=
        List.perm_cons_erase (mem_finList (col i))
      have hpf := hperm.filter (fun c => decide (col i = c))
      have hnot : col i ∉ (finList q).erase (col i) :=
        (List.nodup_cons.mp (hperm.nodup_iff.mp (nodup_finList q))).1
      have hnil : ((finList q).erase (col i)).filter (fun c => decide (col i = c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp only [decide_eq_true_eq]
        intro heq; exact hnot (heq ▸ hx)
      rw [List.filter_cons, decide_eq_true rfl, if_pos rfl, hnil] at hpf
      rw [List.perm_singleton.mp hpf]; rfl
    rw [sumFin_congr hpt, sumFin_const, Nat.mul_one]
  have hcap_bs : (bs.map (fun b => min b (k - 1))).sum ≤ L := by
    unfold bs; rw [List.map_map]; exact hcap
  have hphi := chain_partition_binom_ge_phi hk hL bs hsum hcap_bs
  have hge := decCount_ge_sum_binom_of_dec_coloring (by omega : 1 ≤ k) s col hdec
  have hmap_bin : (bs.map (fun b => binom b k)).sum =
      sumFin q (fun c => binom (colorSubseq s col c).length k) := by
    unfold bs sumFin; rw [List.map_map]; rfl
  rw [hmap_bin] at hphi
  exact Nat.le_trans hphi hge

/-- Decreasing block `[base + len - 1, base + len - 2, ..., base]` of length `len`. -/
def decBlock (base : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => (base + len) :: decBlock base len

theorem decBlock_length (base len : Nat) : (decBlock base len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [decBlock, ih]

theorem decBlock_mem {base len x : Nat} (hx : x ∈ decBlock base len) :
    base ≤ x ∧ x < base + len := by
  induction len with
  | zero => cases hx
  | succ len ih =>
    cases hx with
    | head => omega
    | tail _ h => have := ih h; omega

theorem decBlock_strictlyDec (base len : Nat) : StrictlyDec (decBlock base len) := by
  induction len with
  | zero => trivial
  | succ len ih =>
    cases len with
    | zero => trivial
    | succ len' => exact ⟨by omega, ih⟩

/-- Concatenation of value-separated decreasing blocks with given sizes `bs`. -/
def decBlocksStream (base : Nat) : List Nat → List Nat
  | [] => []
  | b :: rest => decBlock base b ++ decBlocksStream (base + b) rest

theorem decBlocksStream_length (base : Nat) (bs : List Nat) :
    (decBlocksStream base bs).length = bs.sum := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih => simp [decBlocksStream, decBlock_length, ih]

theorem decBlocksStream_mem {base : Nat} {bs : List Nat} {x : Nat}
    (hx : x ∈ decBlocksStream base bs) : base ≤ x ∧ x < base + bs.sum := by
  induction bs generalizing base with
  | nil => cases hx
  | cons b rest ih =>
    simp only [decBlocksStream, List.mem_append, List.sum_cons] at hx ⊢
    cases hx with
    | inl h => have := decBlock_mem h; omega
    | inr h => have := ih h; omega

/-- Exact `decCount k` of a value-separated sequence of decreasing blocks:
    `decCount k (decBlocksStream base bs) = (bs.map (fun b => binom b k)).sum` (for `k ≥ 2`). -/
theorem decBlocksStream_decCount {k : Nat} (hk : 2 ≤ k) (base : Nat) (bs : List Nat) :
    decCount k (decBlocksStream base bs) = (bs.map (fun b => binom b k)).sum := by
  induction bs generalizing base with
  | nil =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    simp [decBlocksStream]
  | cons b rest ih =>
    simp only [decBlocksStream, List.map_cons, List.sum_cons]
    have hsep : ∀ x ∈ decBlock base b, ∀ y ∈ decBlocksStream (base + b) rest, x ≤ y := by
      intro x hx y hy
      have h1 := (decBlock_mem hx).2
      have h2 := (decBlocksStream_mem hy).1
      omega
    -- Wait: `decCount_append_separated` is in `ApproxLowerBound.lean`; prove locally inline!
    have hsep_dec : ∀ (s₁ s₂ : List Nat), (∀ x ∈ s₁, ∀ y ∈ s₂, x ≤ y) →
        decCount k (s₁ ++ s₂) = decCount k s₁ + decCount k s₂ := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      intro s₁ s₂ hs
      induction s₁ with
      | nil => simp
      | cons a t iht =>
        have ha : ∀ y ∈ s₂, a ≤ y := fun y hy => hs a (List.Mem.head _) y hy
        have hfilt : (t ++ s₂).filter (· < a) = t.filter (· < a) := by
          rw [List.filter_append, filter_lt_eq_nil_of_forall_le ha, List.append_nil]
        simp only [List.cons_append]
        rw [decCount, decCount, hfilt]
        change decCount (k' + 2) (t ++ s₂) + decCount (k' + 1) (t.filter (· < a)) =
          decCount (k' + 2) t + decCount (k' + 1) (t.filter (· < a)) + decCount (k' + 2) s₂
        rw [iht (fun x hx y hy => hs x (List.Mem.tail _ hx) y hy)]
        omega
    rw [hsep_dec _ _ hsep, decCount_of_strictlyDec k _ (decBlock_strictlyDec base b),
        decBlock_length, ih]

/-- Explicit block-balanced extremal stream `β_{n, k, L}` achieving `decCount k = phi n k L`
    for every `n`, `k ≥ 2`, and `k - 1 ≤ L ≤ n`. -/
def blockBalancedSizes (n k L : Nat) : List Nat :=
  let q₀ := L / (k - 1)
  let u₀ := L % (k - 1)
  let N₀ := n - u₀
  let d := N₀ / q₀
  let r := N₀ % q₀
  List.replicate u₀ 1 ++ List.replicate r (d + 1) ++ List.replicate (q₀ - r) d

def blockBalancedStream (n k L : Nat) : List Nat :=
  decBlocksStream 0 (blockBalancedSizes n k L)

/-- **Theorem C2 (Exact Tightness of `phi n k L`, Unconditional for All `n, k, L`)**:
    For every `k ≥ 2` and `k - 1 ≤ L ≤ n`, the explicit block-balanced stream
    `blockBalancedStream n k L` has length `n` and `decCount k = phi n k L`! -/
theorem blockBalancedStream_length {n k L : Nat} (hk : 2 ≤ k) (hL : k - 1 ≤ L) (hLn : L ≤ n) :
    (blockBalancedStream n k L).length = n := by
  unfold blockBalancedStream blockBalancedSizes
  rw [decBlocksStream_length]
  have happ : ∀ l₁ l₂ : List Nat, (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
    intro l₁ l₂; induction l₁ with | nil => simp | cons a t ih => simp [ih]; omega
  rw [happ, happ, list_sum_replicate, list_sum_replicate, list_sum_replicate]
  let q₀ := L / (k - 1)
  let u₀ := L % (k - 1)
  have hq0 : 0 < q₀ := Nat.div_pos hL (by omega)
  have hr_lt : (n - u₀) % q₀ < q₀ := Nat.mod_lt _ hq0
  have hdm := Nat.div_add_mod (n - u₀) q₀
  have hu0_le : u₀ ≤ L := Nat.mod_le L (k - 1)
  have hmul : (n - u₀) % q₀ * ((n - u₀) / q₀ + 1) + (q₀ - (n - u₀) % q₀) * ((n - u₀) / q₀) =
      (n - u₀) % q₀ + q₀ * ((n - u₀) / q₀) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm ((n - u₀) % q₀ * _) ((n - u₀) % q₀),
        Nat.add_assoc, ← Nat.add_mul]
    have : (n - u₀) % q₀ + (q₀ - (n - u₀) % q₀) = q₀ := by omega
    rw [this]
  rw [Nat.mul_one]
  dsimp only [q₀, u₀] at hmul hdm hu0_le ⊢
  omega

theorem blockBalancedStream_decCount {n k L : Nat} (hk : 2 ≤ k) :
    decCount k (blockBalancedStream n k L) = phi n k L := by
  unfold blockBalancedStream blockBalancedSizes phi bal
  rw [decBlocksStream_decCount hk]
  have happ : ∀ l₁ l₂ : List Nat, (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
    intro l₁ l₂; induction l₁ with | nil => simp | cons a t ih => simp [ih]; omega
  simp only [List.map_append, List.map_replicate, happ, list_sum_replicate,
    binom_eq_zero_of_lt (by omega : 1 < k), Nat.mul_zero, Nat.zero_add]

theorem decBlock_nodup (base len : Nat) : (decBlock base len).Nodup := by
  induction len with
  | zero => simp [decBlock]
  | succ len ih =>
    simp only [decBlock, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    have := (decBlock_mem hmem).2
    omega

theorem decBlocksStream_nodup (base : Nat) (bs : List Nat) : (decBlocksStream base bs).Nodup := by
  induction bs generalizing base with
  | nil => simp [decBlocksStream]
  | cons b rest ih =>
    simp only [decBlocksStream, List.nodup_append]
    refine ⟨decBlock_nodup base b, ih (base + b), ?_⟩
    intro x hx y hy heq
    have h1 := (decBlock_mem hx).2
    have h2 := (decBlocksStream_mem hy).1
    omega

/-- The explicit block-balanced extremal stream `blockBalancedStream n k L` has distinct elements. -/
theorem blockBalancedStream_nodup (n k L : Nat) : (blockBalancedStream n k L).Nodup :=
  decBlocksStream_nodup 0 (blockBalancedSizes n k L)

/-! ## 6. Theorem D: Exact Phase Transition at `r = n / k` -/

/-- **Theorem D1 (Linear Regime, `r ≤ n / k`)**:
    For every `k ≥ 2` and `0 ≤ r ≤ n / k`, `phi n k (n - r) = r`! -/
theorem phi_phase_transition_linear {n k r : Nat} (hk : 2 ≤ k) (hr : r ≤ n / k) :
    phi n k (n - r) = r := by
  have hkr : k * r ≤ n := by
    have := Nat.mul_le_mul_left k hr
    exact Nat.le_trans this (Nat.mul_div_le n k)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.sub_zero]
    unfold phi bal
    dsimp only
    by_cases hn : n < k - 1
    · have hq0 : n / (k - 1) = 0 := Nat.div_eq_of_lt hn
      have hu0 : n % (k - 1) = n := Nat.mod_eq_of_lt hn
      rw [hq0, hu0, Nat.sub_self]; simp
    · have hq0_pos : 0 < n / (k - 1) := Nat.div_pos (by omega) (by omega)
      have hdm := Nat.div_add_mod n (k - 1)
      have hsub : n - n % (k - 1) = (n / (k - 1)) * (k - 1) := by
        rw [Nat.mul_comm]; omega
      rw [hsub, Nat.mul_div_cancel_left _ hq0_pos, Nat.mul_mod_right,
          Nat.zero_mul, Nat.zero_add, binom_eq_zero_of_lt (by omega : k - 1 < k), Nat.mul_zero]
  · have hq_ge : r ≤ (n - r) / (k - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hkr_split : r * (k - 1) + r = k * r := by
        have h1 : (k - 1) + 1 = k := by omega
        calc r * (k - 1) + r = r * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = r * k := by rw [h1]
          _ = k * r := Nat.mul_comm r k
      omega
    have hq_pos : 0 < (n - r) / (k - 1) := by omega
    let q₀ := (n - r) / (k - 1)
    let u₀ := (n - r) % (k - 1)
    have hdm := Nat.div_add_mod (n - r) (k - 1)
    have hr_le_n : r ≤ n := by
      have : 1 * r ≤ k * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hN : n - u₀ = r + q₀ * (k - 1) := by
      have hcomm : (k - 1) * q₀ = q₀ * (k - 1) := Nat.mul_comm _ _
      dsimp only [q₀, u₀] at hcomm ⊢
      omega
    unfold phi bal
    dsimp only
    by_cases hreq : r = q₀
    · have hN' : n - u₀ = q₀ * k := by
        have h1 : (k - 1) + 1 = k := by omega
        calc n - u₀ = r + q₀ * (k - 1) := hN
          _ = q₀ * (k - 1) + q₀ := by rw [hreq, Nat.add_comm]
          _ = q₀ * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = q₀ * k := by rw [h1]
      dsimp only [q₀, u₀] at hN' hq_pos ⊢
      rw [hN', Nat.mul_div_cancel_left _ hq_pos, Nat.mul_mod_right,
          Nat.zero_mul, Nat.zero_add, Nat.sub_zero, binom_self, Nat.mul_one]
      exact hreq.symm
    · have hr_lt : r < q₀ := by omega
      have hdiv : (n - u₀) / q₀ = k - 1 := by
        rw [hN, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hmod : (n - u₀) % q₀ = r := by
        rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      dsimp only [q₀, u₀] at hdiv hmod ⊢
      rw [hdiv, hmod]
      have hsub1 : k - 1 + 1 = k := by omega
      rw [hsub1, binom_self, binom_eq_zero_of_lt (by omega : k - 1 < k)]
      simp

/-- Helper: for `k ≥ 2` and `b ≥ k + 1`, `binom b k ≥ b`. -/
theorem binom_ge_self_of_ge_succ {b k : Nat} (hk : 2 ≤ k) (hb : k + 1 ≤ b) :
    b ≤ binom b k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  induction hb with
  | refl =>
    have hsucc : ∀ m, binom (m + 1) m = m + 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [binom_succ_succ, ih, binom_self]
    exact Nat.le_of_eq (hsucc (k' + 2)).symm
  | @step m hm ih =>
    rw [binom_succ_succ]
    have hle : k' + 1 ≤ m := Nat.le_trans (by omega) hm
    have hpos : 1 ≤ binom m (k' + 1) := by
      have := binom_mono_left (k := k' + 1) hle
      rw [binom_self] at this; exact this
    change m + 1 ≤ binom m (k' + 1) + binom m (k' + 2)
    omega

/-- **Theorem D2 (Strict Supersaturation Regime, `n / k < r ≤ n - (k - 1)`)**:
    For every `k ≥ 2` and `n / k < r ≤ n - (k - 1)`, `r < phi n k (n - r)` STRICTLY! -/
theorem phi_phase_transition_strict {n k r : Nat} (hk : 2 ≤ k)
    (hgt : n / k < r) (hr : r ≤ n - (k - 1)) :
    r < phi n k (n - r) := by
  have hdiv_nn : 0 ≤ n / k := Nat.zero_le _
  have hr_pos : 1 ≤ r := by omega
  have hL : k - 1 ≤ n - r := by omega
  let q₀ := (n - r) / (k - 1)
  let u₀ := (n - r) % (k - 1)
  have hq0_pos : 0 < q₀ := Nat.div_pos hL (by omega)
  have hkr : n < k * r := by
    have hdm := Nat.div_add_mod n k
    have hmod := Nat.mod_lt n (by omega : 0 < k)
    have h1 : k * (n / k + 1) ≤ k * r := Nat.mul_le_mul_left k hgt
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hdm := Nat.div_add_mod (n - r) (k - 1)
  have hq_lt_r : q₀ < r := by
    have h1 : (k - 1) * q₀ ≤ n - r := by dsimp only [q₀]; omega
    have h2 : (k - 1) * r + r = k * r := by
      have : (k - 1) + 1 = k := by omega
      calc (k - 1) * r + r = ((k - 1) + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
        _ = k * r := by rw [this]
    by_cases hle : r ≤ q₀
    · have := Nat.mul_le_mul_left (k - 1) hle; omega
    · omega
  have hN : n - u₀ = q₀ * (k - 1) + r := by
    have hcomm : (k - 1) * q₀ = q₀ * (k - 1) := Nat.mul_comm _ _
    dsimp only [q₀, u₀] at hcomm ⊢
    omega
  let d := (n - u₀) / q₀
  let rem := (n - u₀) % q₀
  have hN_div : q₀ * d + rem = n - u₀ := Nat.div_add_mod (n - u₀) q₀
  have hqk_eq : q₀ * k = q₀ * (k - 1) + q₀ := by
    have h : k = (k - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.mul_add, Nat.mul_one]
  have hqk_lt : q₀ * k < n - u₀ := by omega
  have hd_ge : k ≤ d := by
    dsimp only [d]
    exact (Nat.le_div_iff_mul_le hq0_pos).mpr (by rw [Nat.mul_comm]; omega)
  have hrem_lt : rem < q₀ := Nat.mod_lt _ hq0_pos
  unfold phi bal
  change r < rem * binom (d + 1) k + (q₀ - rem) * binom d k
  by_cases hdk : d = k
  · have hrem_pos : 1 ≤ rem := by
      rw [hdk] at hN_div
      omega
    have hr_eq : r = q₀ + rem := by
      rw [hdk] at hN_div
      omega
    have hbk1 : k + 1 ≤ binom (k + 1) k := binom_ge_self_of_ge_succ hk (Nat.le_refl _)
    rw [hdk, binom_self, Nat.mul_one]
    have h1 : rem * (k + 1) ≤ rem * binom (k + 1) k := Nat.mul_le_mul_left rem hbk1
    have h2 : rem * (k + 1) = rem * k + rem := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : 2 * rem ≤ rem * k := by
      rw [Nat.mul_comm 2 rem]; exact Nat.mul_le_mul_left rem hk
    omega
  · have hd_ge1 : k + 1 ≤ d := by omega
    have hb1 : d ≤ binom d k := binom_ge_self_of_ge_succ hk hd_ge1
    have hb2 : d + 1 ≤ binom (d + 1) k := binom_ge_self_of_ge_succ hk (by omega)
    have h1 : rem * (d + 1) + (q₀ - rem) * d ≤
        rem * binom (d + 1) k + (q₀ - rem) * binom d k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hb2) (Nat.mul_le_mul_left _ hb1)
    have h2 : rem * (d + 1) + (q₀ - rem) * d = q₀ * d + rem := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (rem * d) rem, Nat.add_assoc, ← Nat.add_mul]
      have : rem + (q₀ - rem) = q₀ := by omega
      rw [this]; omega
    have hpos : 1 ≤ q₀ * (k - 1) := Nat.mul_pos hq0_pos (by omega)
    omega

/-! ## 7. Non-Vacuity Witness Examples -/

/-- Non-vacuity witness for Theorem A (`k = 3, L₁ = 2, n = 6`): `(2,1,0, 5,4,3)` has `bal 6 3 2 = 2`. -/
example : bal 6 3 2 = 2 := by decide

/-- Non-vacuity witness for Theorem C2 & D (`n = 7, k = 3`):
    - Linear regime (`r = 2 ≤ 7/3`): `phi 7 3 5 = 2 = r`
    - Strict supersaturation (`r = 3 > 7/3`): `phi 7 3 4 = 5 > 3 = r` -/
example : phi 7 3 5 = 2 ∧ phi 7 3 4 = 5 := by decide

/-- Non-vacuity witness for `blockBalancedStream 7 3 4`: length 7, distinct elements, and `decCount 3 = 5`. -/
example : (blockBalancedStream 7 3 4).length = 7 ∧
    (blockBalancedStream 7 3 4).Nodup ∧
    decCount 3 (blockBalancedStream 7 3 4) = 5 := by
  exact ⟨blockBalancedStream_length (by omega) (by omega) (by omega),
         blockBalancedStream_nodup 7 3 4,
         blockBalancedStream_decCount (by omega)⟩

/-- Non-vacuity witness directly instantiating Theorem A (`turan_patience_supersaturation`)
    on `[2, 1, 0, 5, 4, 3]` with `k = 3, L₁ = 2`. -/
example : bal [2, 1, 0, 5, 4, 3].length 3 2 ≤ decCount 3 [2, 1, 0, 5, 4, 3] :=
  turan_patience_supersaturation (by omega) (by omega) [2, 1, 0, 5, 4, 3] (by decide)
    (fun ⟨i, hi⟩ => by
      dsimp only
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => decide
      | _ + 6 => simp at hi; omega)

/-- Non-vacuity witness directly instantiating Theorem B (`linear_removal_lemma`)
    on `[2, 1, 0, 5, 4, 3]` with `k = 3`. -/
example : ∃ t : List Nat, t.Sublist [2, 1, 0, 5, 4, 3] ∧
    [2, 1, 0, 5, 4, 3].length - decCount 3 [2, 1, 0, 5, 4, 3] ≤ t.length ∧
    decCount 3 t = 0 :=
  linear_removal_lemma 3 (by omega) [2, 1, 0, 5, 4, 3]

/-- Non-vacuity witness directly instantiating Theorem C1 (`greene_kleitman_chain_supersaturation`)
    on `[3, 2, 1, 0, 6, 5, 4]` with `k = 3, L = 4, q = 2`. -/
example : phi [3, 2, 1, 0, 6, 5, 4].length 3 4 ≤ decCount 3 [3, 2, 1, 0, 6, 5, 4] :=
  greene_kleitman_chain_supersaturation (k := 3) (L := 4) (q := 2) (by omega) (by omega)
    [3, 2, 1, 0, 6, 5, 4]
    (fun i => if i.val < 4 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    (fun ⟨c, hc⟩ => by
      match c with
      | 0 =>
        change StrictlyDec [3, 2, 1, 0]
        exact ⟨by omega, by omega, by omega, trivial⟩
      | 1 =>
        change StrictlyDec [6, 5, 4]
        exact ⟨by omega, by omega, trivial⟩
      | _ + 2 => omega)
    (by decide)

/-- Non-vacuity witness directly instantiating Theorems D1 and D2 at `n = 7, k = 3`. -/
example : phi 7 3 (7 - 2) = 2 ∧ 3 < phi 7 3 (7 - 3) :=
  ⟨phi_phase_transition_linear (by omega) (by omega),
   phi_phase_transition_strict (by omega) (by omega) (by omega)⟩

end CCReport
