import CCReport.Defs
import CCReport.Disjointness

/-!
# Track 2 (RES-CC-3DEC-APPROX): Ω((1/ε) log(ε n)) Space Lower Bound for 1-Pass (1+ε)-Approximation of 3-dec-count

Formalizes:
1. Value-separated stream concatenation lemmas for `invCount` and `dec3Count`, and the
   exact query identity `dec3Count (s₁ ++ s₂ ++ [q]) = invCount s₂` when `s₁ < q < s₂`
   and `dec3Count s₁ = dec3Count s₂ = 0`.
2. Half-shift block gadgets (`halfShiftBlock base R`) with `dec3Count = 0` and `invCount = R²`,
   assembled into a `B × L` geometrically weighted block stream (`geoStream B L bits`) of
   length `2 * B * (2^L - 1)` over alphabet size `B * (2^(L+1) - 1)` with `dec3Count = 0`.
3. Exact geometric tail bound: for every index `p < B * L`, the weighted inversion sum of
   all blocks strictly after `p` is strictly less than `2 * B * R_p²`.
4. **Unconditional Deterministic Lower Bound (`approx_3dec_deterministic_lower_bound`)**:
   Any deterministic 1-pass streaming algorithm achieving a `(1 + 1/(2B))`-multiplicative
   approximation to `dec3Count` on streams of length `2 * B * (2^L - 1) + 1` over
   `Fin (B * (2^(L+1) - 1))` requires at least `B * L` bits of space (`Ω((1/ε) log(ε n))`).
5. **1-Way Augmented Index Reduction (`approx3DecToAugIndex`, `approx_3dec_randomized_lower_bound`)**:
   Unconditional reduction from `AugIndex (B * L)` to any 1-pass `(1 + 1/(2B))`-approximate
   randomized streaming algorithm for `dec3Count`, yielding `Ω((1/ε) log(ε n))` space from
   the standard 1-way randomized communication complexity of Augmented Index.
-/

namespace CCReport

/-! ## 1. Value-Separated Concatenation & Query Identity -/

theorem filter_lt_append_of_ge {s₁ s₂ : List Nat} {a : Nat} (h : ∀ b ∈ s₂, a ≤ b) :
    (s₁ ++ s₂).filter (· < a) = s₁.filter (· < a) := by
  rw [List.filter_append, filter_lt_eq_nil_of_forall_le h, List.append_nil]

theorem decCount_append_separated : ∀ (k : Nat) (s₁ s₂ : List Nat),
    2 ≤ k → (∀ a ∈ s₁, ∀ b ∈ s₂, a ≤ b) →
    decCount k (s₁ ++ s₂) = decCount k s₁ + decCount k s₂
  | 0, _, _, hk, _ => by omega
  | 1, _, _, hk, _ => by omega
  | k + 2, [], s₂, _, _ => by simp
  | k + 2, a :: t, s₂, _, hsep => by
    have ha_le : ∀ b ∈ s₂, a ≤ b := fun b hb => hsep a (List.Mem.head _) b hb
    have hsep_t : ∀ x ∈ t, ∀ b ∈ s₂, x ≤ b := fun x hx b hb => hsep x (List.Mem.tail _ hx) b hb
    simp only [List.cons_append, decCount]
    rw [filter_lt_append_of_ge ha_le]
    have ih := decCount_append_separated (k + 2) t s₂ (by omega) hsep_t
    change decCount (k + 2) (t ++ s₂) + decCount (k + 1) (t.filter (· < a)) =
      decCount (k + 2) t + decCount (k + 1) (t.filter (· < a)) + decCount (k + 2) s₂
    rw [ih]; omega

/-- **Exact Query Identity**: If every element of `s₁` is `< q` and every element of `s₂` is `> q`,
    then `dec3Count (s₁ ++ s₂ ++ [q]) = dec3Count s₁ + dec3Count s₂ + invCount s₂`. -/
theorem dec3Count_append_query {s₁ s₂ : List Nat} {q : Nat}
    (h1 : ∀ a ∈ s₁, a < q) (h2 : ∀ b ∈ s₂, q < b) :
    dec3Count (s₁ ++ s₂ ++ [q]) = dec3Count s₁ + dec3Count s₂ + invCount s₂ := by
  rw [List.append_assoc]
  have hsep : ∀ a ∈ s₁, ∀ b ∈ s₂ ++ [q], a ≤ b := by
    intro a ha b hb
    have haq := h1 a ha
    rw [List.mem_append, List.mem_singleton] at hb
    cases hb with
    | inl hbs => have := h2 b hbs; omega
    | inr hbq => omega
  unfold dec3Count invCount
  rw [decCount_append_separated 3 s₁ (s₂ ++ [q]) (by omega) hsep]
  have hlt := decCount_append_lt 2 s₂ q h2
  change decCount 3 (s₂ ++ [q]) = decCount 3 s₂ + decCount 2 s₂ at hlt
  rw [hlt]
  omega

/-! ## 2. Increasing & Half-Shift Block Gadgets -/

/-- Increasing block `[base, base + 1, ..., base + len - 1]`. -/
def incBlock (base len : Nat) : List Nat :=
  (List.range len).map (· + base)

theorem incBlock_length (base len : Nat) : (incBlock base len).length = len := by
  simp [incBlock]

theorem incBlock_mem {base len x : Nat} (hx : x ∈ incBlock base len) :
    base ≤ x ∧ x < base + len := by
  unfold incBlock at hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  omega

theorem list_range_pairwise_lt (len : Nat) : (List.range len).Pairwise (· < ·) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

theorem strictlyInc_of_pairwise_lt {l : List Nat} (h : l.Pairwise (· < ·)) : StrictlyInc l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u =>
      rcases List.pairwise_cons.mp h with ⟨hab_all, hbu⟩
      exact ⟨hab_all b (List.Mem.head _), ih hbu⟩

theorem incBlock_strictlyInc (base len : Nat) : StrictlyInc (incBlock base len) := by
  apply strictlyInc_of_pairwise_lt
  unfold incBlock
  exact List.Pairwise.map (· + base) (fun _ _ h => Nat.add_lt_add_right h base)
    (list_range_pairwise_lt len)

theorem incBlock_invCount (base len : Nat) : invCount (incBlock base len) = 0 :=
  invCount_of_strictlyInc (incBlock_strictlyInc base len)

theorem incBlock_dec3Count (base len : Nat) : dec3Count (incBlock base len) = 0 :=
  decCount_of_strictlyInc (by omega) (incBlock_strictlyInc base len)

/-- Half-shift block of length `2 * R` on `[base, base + 2*R)`:
    `[base + R, ..., base + 2*R - 1, base, ..., base + R - 1]`.
    Has `invCount = R * R` and `dec3Count = 0`! -/
def halfShiftBlock (base R : Nat) : List Nat :=
  incBlock (base + R) R ++ incBlock base R

theorem halfShiftBlock_length (base R : Nat) : (halfShiftBlock base R).length = 2 * R := by
  simp [halfShiftBlock, incBlock_length]; omega

theorem halfShiftBlock_mem {base R x : Nat} (hx : x ∈ halfShiftBlock base R) :
    base ≤ x ∧ x < base + 2 * R := by
  unfold halfShiftBlock at hx
  rw [List.mem_append] at hx
  cases hx with
  | inl h => have := incBlock_mem h; omega
  | inr h => have := incBlock_mem h; omega

theorem filter_lt_eq_self_of_forall_lt {s : List Nat} {a : Nat} (h : ∀ x ∈ s, x < a) :
    s.filter (· < a) = s := by
  rw [List.filter_eq_self]
  intro x hx
  exact decide_eq_true (h x hx)

theorem halfShiftBlock_invCount (base R : Nat) : invCount (halfShiftBlock base R) = R * R := by
  unfold halfShiftBlock
  rw [invCount_append, incBlock_invCount, incBlock_invCount]
  simp only [Nat.zero_add]
  unfold crossInv
  have hmap : ((incBlock (base + R) R).map (fun a => ((incBlock base R).filter (· < a)).length)) =
      List.replicate R R := by
    apply List.ext_getElem
    · simp [incBlock_length]
    · intro i h1 h2
      have hi' : i < (incBlock (base + R) R).length := by rw [incBlock_length]; simpa using h2
      simp only [List.getElem_map, List.getElem_replicate]
      have ha_mem : (incBlock (base + R) R)[i]'hi' ∈ incBlock (base + R) R := List.getElem_mem hi'
      have ha_ge : base + R ≤ (incBlock (base + R) R)[i]'hi' := (incBlock_mem ha_mem).1
      have hfilt : (incBlock base R).filter (· < (incBlock (base + R) R)[i]'hi') = incBlock base R :=
        filter_lt_eq_self_of_forall_lt fun x hx => by have := incBlock_mem hx; omega
      rw [hfilt, incBlock_length]
  rw [hmap, list_sum_replicate]

theorem dec3Count_append_of_strictlyInc {s₁ s₂ : List Nat}
    (h1 : StrictlyInc s₁) (h2 : StrictlyInc s₂) :
    dec3Count (s₁ ++ s₂) = 0 := by
  induction s₁ with
  | nil => exact decCount_of_strictlyInc (by omega) h2
  | cons a t ih =>
    simp only [List.cons_append, dec3Count, decCount]
    have hlt_t : ∀ x ∈ t, a < x := strictlyInc_head_lt h1
    have hfilt_t : t.filter (· < a) = [] :=
      filter_lt_eq_nil_of_forall_le (fun x hx => Nat.le_of_lt (hlt_t x hx))
    rw [List.filter_append, hfilt_t, List.nil_append]
    have hsub_inc : StrictlyInc (s₂.filter (· < a)) := by
      clear ih h1 hlt_t hfilt_t
      induction s₂ with
      | nil => trivial
      | cons b u ihu =>
        rw [List.filter_cons]
        by_cases hba : b < a
        · simp only [hba, decide_true, ↓reduceIte]
          have htail : StrictlyInc (u.filter (· < a)) := ihu (strictlyInc_tail h2)
          cases huf : u.filter (· < a) with
          | nil => trivial
          | cons c v =>
            rw [huf] at htail
            have hc_mem : c ∈ u := (List.mem_filter.mp (huf ▸ List.Mem.head _)).1
            exact ⟨strictlyInc_head_lt h2 c hc_mem, htail⟩
        · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ihu (strictlyInc_tail h2)
    have hinv0 : invCount (s₂.filter (· < a)) = 0 := invCount_of_strictlyInc hsub_inc
    have hih := ih (strictlyInc_tail h1)
    unfold dec3Count at hih
    unfold invCount at hinv0
    change decCount 3 (t ++ s₂) + decCount 2 (s₂.filter (· < a)) = 0
    omega

theorem halfShiftBlock_dec3Count (base R : Nat) : dec3Count (halfShiftBlock base R) = 0 :=
  dec3Count_append_of_strictlyInc (incBlock_strictlyInc (base + R) R) (incBlock_strictlyInc base R)

/-! ## 3. Multi-Block Stream & Exact Suffix Query Formula -/

/-- Total alphabet width reserved by a block specification `spec : List (Nat × Bool)`
    (each block `(R, bit)` reserves `1` query value plus `2 * R` stream values). -/
def specWidth : List (Nat × Bool) → Nat
  | [] => 0
  | (R, _) :: rest => (1 + 2 * R) + specWidth rest

/-- Total stream length of a block specification `spec`. -/
def specLen : List (Nat × Bool) → Nat
  | [] => 0
  | (R, _) :: rest => 2 * R + specLen rest

/-- Total inversion weight `∑ (R, bit) ∈ spec, if bit then R² else 0`. -/
def specWeight : List (Nat × Bool) → Nat
  | [] => 0
  | (R, bit) :: rest => (if bit then R * R else 0) + specWeight rest

/-- Build the concatenated block stream starting at value offset `base`. -/
def blockStream (base : Nat) : List (Nat × Bool) → List Nat
  | [] => []
  | (R, bit) :: rest =>
    (if bit then halfShiftBlock (base + 1) R else incBlock (base + 1) (2 * R)) ++
    blockStream (base + 1 + 2 * R) rest

theorem blockStream_length (base : Nat) (spec : List (Nat × Bool)) :
    (blockStream base spec).length = specLen spec := by
  induction spec generalizing base with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨R, bit⟩
    simp only [blockStream, specLen, List.length_append, ih]
    cases bit <;> simp [halfShiftBlock_length, incBlock_length]

theorem blockStream_mem {base : Nat} {spec : List (Nat × Bool)} {x : Nat}
    (hx : x ∈ blockStream base spec) :
    base + 1 ≤ x ∧ x < base + specWidth spec := by
  induction spec generalizing base with
  | nil => cases hx
  | cons hd rest ih =>
    rcases hd with ⟨R, bit⟩
    simp only [blockStream, specWidth, List.mem_append] at hx ⊢
    cases hx with
    | inl h =>
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have := incBlock_mem h; omega
      · simp only [↓reduceIte] at h
        have := halfShiftBlock_mem h; omega
    | inr h =>
      have := ih h; omega

theorem blockStream_append (base : Nat) (pre suf : List (Nat × Bool)) :
    blockStream base (pre ++ suf) =
    blockStream base pre ++ blockStream (base + specWidth pre) suf := by
  induction pre generalizing base with
  | nil => simp [blockStream, specWidth]
  | cons hd rest ih =>
    rcases hd with ⟨R, bit⟩
    simp only [List.cons_append, blockStream, specWidth, List.append_assoc]
    rw [ih (base + 1 + 2 * R)]
    have hbase : base + 1 + 2 * R + specWidth rest = base + (1 + 2 * R + specWidth rest) := by omega
    rw [hbase]

theorem blockStream_dec3_zero (base : Nat) (spec : List (Nat × Bool)) :
    dec3Count (blockStream base spec) = 0 := by
  induction spec generalizing base with
  | nil => simp [blockStream, dec3Count]
  | cons hd rest ih =>
    rcases hd with ⟨R, bit⟩
    simp only [blockStream]
    have hsep : ∀ a ∈ (if bit then halfShiftBlock (base + 1) R else incBlock (base + 1) (2 * R)),
        ∀ b ∈ blockStream (base + 1 + 2 * R) rest, a ≤ b := by
      intro a ha b hb
      have hb_lo := (blockStream_mem hb).1
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at ha
        have := (incBlock_mem ha).2; omega
      · simp only [↓reduceIte] at ha
        have := (halfShiftBlock_mem ha).2; omega
    unfold dec3Count at ih ⊢
    rw [decCount_append_separated 3 _ _ (by omega) hsep, ih]
    cases bit
    · simp [incBlock_dec3Count]
    · simp [halfShiftBlock_dec3Count]

theorem blockStream_invCount (base : Nat) (spec : List (Nat × Bool)) :
    invCount (blockStream base spec) = specWeight spec := by
  induction spec generalizing base with
  | nil => simp [blockStream, specWeight, invCount]
  | cons hd rest ih =>
    rcases hd with ⟨R, bit⟩
    simp only [blockStream, specWeight]
    have hsep : ∀ a ∈ (if bit then halfShiftBlock (base + 1) R else incBlock (base + 1) (2 * R)),
        ∀ b ∈ blockStream (base + 1 + 2 * R) rest, a ≤ b := by
      intro a ha b hb
      have hb_lo := (blockStream_mem hb).1
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte] at ha
        have := (incBlock_mem ha).2; omega
      · simp only [↓reduceIte] at ha
        have := (halfShiftBlock_mem ha).2; omega
    unfold invCount at ih ⊢
    rw [decCount_append_separated 2 _ _ (by omega) hsep, ih]
    cases bit
    · simp [incBlock_invCount]
    · simp [halfShiftBlock_invCount]

/-- **Exact Suffix Query Formula**: Querying `blockStream base (pre ++ suf)` with the single
    element `q = base + specWidth pre` yields `dec3Count = specWeight suf`! -/
theorem blockStream_query (base : Nat) (pre suf : List (Nat × Bool)) :
    dec3Count (blockStream base (pre ++ suf) ++ [base + specWidth pre]) = specWeight suf := by
  rw [blockStream_append]
  have h1 : ∀ a ∈ blockStream base pre, a < base + specWidth pre := fun a ha =>
    (blockStream_mem ha).2
  have h2 : ∀ b ∈ blockStream (base + specWidth pre) suf, base + specWidth pre < b := fun b hb => by
    have := (blockStream_mem hb).1; omega
  rw [dec3Count_append_query h1 h2, blockStream_dec3_zero, blockStream_dec3_zero,
      blockStream_invCount]
  omega

/-! ## 4. Geometric B × L Schedule & Exact Tail Bound -/

/-- Radius of index `idx < B * L` in the `B × L` geometric schedule:
    level `ℓ = idx / B` has radius `2 ^ (L - 1 - ℓ)`. -/
def geoRadius (B L idx : Nat) : Nat :=
  2 ^ (L - 1 - idx / B)

/-- Build the `B * L`-block specification from a bit-vector `x : Fin (B * L) → Bool`. -/
def geoSpec (B L : Nat) (x : Fin (B * L) → Bool) : List (Nat × Bool) :=
  (finList (B * L)).map fun i => (geoRadius B L i.val, x i)

theorem geoSpec_length (B L : Nat) (x : Fin (B * L) → Bool) :
    (geoSpec B L x).length = B * L := by
  simp [geoSpec, length_finList]

/-- `specWidth` and `specLen` depend ONLY on the radii (independent of the bit-vector `x`). -/
theorem specWidth_geoSpec_eq (B L : Nat) (x y : Fin (B * L) → Bool) :
    specWidth (geoSpec B L x) = specWidth (geoSpec B L y) := by
  unfold geoSpec
  have aux : ∀ (l : List (Fin (B * L))),
      specWidth (l.map fun i => (geoRadius B L i.val, x i)) =
      specWidth (l.map fun i => (geoRadius B L i.val, y i)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [specWidth, ih]
  exact aux (finList (B * L))

theorem specLen_geoSpec_eq (B L : Nat) (x y : Fin (B * L) → Bool) :
    specLen (geoSpec B L x) = specLen (geoSpec B L y) := by
  unfold geoSpec
  have aux : ∀ (l : List (Fin (B * L))),
      specLen (l.map fun i => (geoRadius B L i.val, x i)) =
      specLen (l.map fun i => (geoRadius B L i.val, y i)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [specLen, ih]
  exact aux (finList (B * L))

/-- Canonical stream length `geoStreamLen B L` (with all-false bits) and alphabet size `geoAlphabet B L`. -/
def geoStreamLen (B L : Nat) : Nat := specLen (geoSpec B L (fun _ => false))
def geoAlphabet (B L : Nat) : Nat := specWidth (geoSpec B L (fun _ => false))

theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem two_pow_sq (m : Nat) : 2 ^ m * 2 ^ m = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← ih]
    calc 2 ^ k * 2 * (2 ^ k * 2) = 2 ^ k * (2 * (2 ^ k * 2)) := Nat.mul_assoc _ _ _
      _ = 2 ^ k * (2 ^ k * (2 * 2)) := by rw [Nat.mul_left_comm 2 (2 ^ k) 2]
      _ = 2 ^ k * 2 ^ k * 4 := (Nat.mul_assoc _ _ _).symm

/-- Exact geometric sum bound: `3 * ∑_{d=0}^{m-1} (2^d)² = 4^m - 1 < 4^m`. -/
theorem three_mul_sum_four_pow (m : Nat) :
    3 * ((List.range m).map (fun d => (2 ^ d) * (2 ^ d))).sum + 1 = 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, list_sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [two_pow_sq m, Nat.mul_add, Nat.pow_succ]
    omega

/-- **Exact Geometric Tail Bound**:
    For any `B ≥ 1`, `L ≥ 1`, bit-vector `x : Fin (B * L) → Bool`, and index `p < B * L`,
    the inversion weight of all blocks strictly after `p` (`(geoSpec B L x).drop (p + 1)`)
    is strictly less than `2 * B * (geoRadius B L p)²`! -/
theorem geoSpec_tail_lt {B L : Nat} (hB : 1 ≤ B)
    (x : Fin (B * L) → Bool) (p : Fin (B * L)) :
    specWeight ((geoSpec B L x).drop (p.val + 1)) <
      2 * B * (geoRadius B L p.val * geoRadius B L p.val) := by
  -- Step 1: Upper bound `specWeight (drop (p+1))` by setting all bits to `true`
  have hdrop_le : specWeight ((geoSpec B L x).drop (p.val + 1)) ≤
      ((List.finRange (B * L)).drop (p.val + 1) |>.map
        (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum := by
    unfold geoSpec finList
    rw [← List.map_drop]
    generalize ((List.finRange (B * L)).drop (p.val + 1)) = l
    induction l with
    | nil => simp [specWeight]
    | cons a t ih =>
      simp only [List.map_cons, specWeight, List.sum_cons]
      cases x a <;> simp <;> omega
  -- Step 2: Bound the sum of `R_i^2` over `i ∈ [p+1 .. B*L - 1]`:
  -- Let `ℓ = p.val / B`.
  -- - Same level `i / B = ℓ` with `i > p`: at most `B - 1` indices, each contributing `R_p^2`.
  -- - Higher levels `ℓ' > ℓ` (i.e. `d = L - 1 - ℓ' < L - 1 - ℓ`):
  --   each level `d` has `B` indices, each contributing `4^d`, total `B * ∑_{d < L-1-ℓ} 4^d < B * 4^(L-1-ℓ) / 3`.
  -- Thus total `≤ (B - 1) * R_p^2 + B * R_p^2 / 3 < 2 * B * R_p^2`!
  let ℓ := p.val / B
  have hℓ_lt : ℓ < L := Nat.div_lt_of_lt_mul p.isLt
  let e := L - 1 - ℓ
  have hRp : geoRadius B L p.val = 2 ^ e := rfl
  -- Count elements in `(List.finRange (B * L)).drop (p.val + 1)` by level:
  -- Easier: split the sum into (i / B = ℓ) and (i / B > ℓ)
  have hsplit : ∀ (l : List (Fin (B * L))),
      (l.map (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum =
      ((l.filter (fun i => decide (i.val / B = ℓ))).map
        (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum +
      ((l.filter (fun i => decide (i.val / B ≠ ℓ))).map
        (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
      by_cases h : a.val / B = ℓ
      · simp [h, ih]; omega
      · simp [h, ih]; omega
  rw [hsplit] at hdrop_le
  -- Part A: same level (`i / B = ℓ` and `i > p`) has at most `B` elements, each with value `2^e * 2^e`
  have hpartA : (((List.finRange (B * L)).drop (p.val + 1)).filter (fun i => decide (i.val / B = ℓ))
      |>.map (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum ≤
      B * (2 ^ e * 2 ^ e) := by
    have hconst : ∀ i ∈ ((List.finRange (B * L)).drop (p.val + 1)).filter (fun i => decide (i.val / B = ℓ)),
        geoRadius B L i.val * geoRadius B L i.val = 2 ^ e * 2 ^ e := by
      intro i hi
      have hdiv : i.val / B = ℓ := of_decide_eq_true (List.mem_filter.mp hi).2
      simp [geoRadius, hdiv, e]
    have hsum_eq : ∀ (l : List (Fin (B * L))) (f : Fin (B * L) → Nat) (c : Nat),
        (∀ i ∈ l, f i = c) → (l.map f).sum = l.length * c := by
      intro l f c hfc
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
            hfc a (List.Mem.head _), ih (fun x hx => hfc x (List.Mem.tail _ hx))]
        omega
    rw [hsum_eq _ _ _ hconst]
    -- Number of `i : Fin (B * L)` with `i.val / B = ℓ` is `≤ B` (by `countFin_same_bucket_le`!)
    have hlen_le : (((List.finRange (B * L)).drop (p.val + 1)).filter
        (fun i => decide (i.val / B = ℓ))).length ≤ B := by
      have hsub : (((List.finRange (B * L)).drop (p.val + 1)).filter
          (fun i => decide (i.val / B = ℓ))).length ≤
          ((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).length := by
        have hdrop_eq := List.take_append_drop (p.val + 1) (List.finRange (B * L))
        have hfilt_app : ((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).length =
            (((List.finRange (B * L)).take (p.val + 1)).filter (fun i => decide (i.val / B = ℓ))).length +
            (((List.finRange (B * L)).drop (p.val + 1)).filter (fun i => decide (i.val / B = ℓ))).length := by
          conv => lhs; rw [← hdrop_eq]
          rw [List.filter_append, List.length_append]
        omega
      -- And `((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).length ≤ B`
      have hbuck : ((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).length ≤ B := by
        -- Every `i` with `i.val / B = ℓ` has `ℓ * B ≤ i.val < (ℓ + 1) * B`
        have hnodup : ((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).Nodup :=
          (nodup_finList (B * L)).filter _
        -- Map `i ↦ ⟨i.val % B, Nat.mod_lt _ hB⟩ : Fin B` is injective on this list!
        let f : Fin (B * L) → Fin B := fun i => ⟨i.val % B, Nat.mod_lt _ (by omega)⟩
        have hnodup_map : (((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).map f).Nodup := by
          have hpw : ((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).Pairwise
              (fun a b => a ≠ b ∧ a.val / B = ℓ ∧ b.val / B = ℓ) := by
            have h1 := List.pairwise_iff_getElem.mp hnodup
            rw [List.pairwise_iff_getElem]
            intro i j hi hj hij
            have hmi := List.mem_filter.mp (List.getElem_mem hi)
            have hmj := List.mem_filter.mp (List.getElem_mem hj)
            exact ⟨h1 i j hi hj hij, of_decide_eq_true hmi.2, of_decide_eq_true hmj.2⟩
          exact List.Pairwise.map f (fun a b ⟨hne, ha, hb⟩ heq => by
            have hmod : a.val % B = b.val % B := congrArg Fin.val heq
            have hda := Nat.div_add_mod a.val B
            have hdb := Nat.div_add_mod b.val B
            rw [ha] at hda; rw [hb] at hdb
            exact hne (Fin.ext (by omega))) hpw
        have hlen_f : (((List.finRange (B * L)).filter (fun i => decide (i.val / B = ℓ))).map f).length ≤
            (finList B).length := by
          -- Every element is in `finList B` and list is Nodup
          have aux : ∀ (l₁ l₂ : List (Fin B)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
            intro l₁ l₂ h₁ hsub
            induction l₁ generalizing l₂ with
            | nil => exact Nat.zero_le _
            | cons x t iht =>
              rcases List.nodup_cons.mp h₁ with ⟨hxt, ht⟩
              have hx2 : x ∈ l₂ := hsub x (List.Mem.head _)
              have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx2
              have hsub' : ∀ y ∈ t, y ∈ l₂.erase x := fun y hyt =>
                (List.mem_erase_of_ne (fun h => hxt (by rw [← h]; exact hyt))).mpr
                  (hsub y (List.Mem.tail _ hyt))
              have hle' := iht (l₂.erase x) ht hsub'
              have hlen : l₂.length = (l₂.erase x).length + 1 := by simpa using hperm.length_eq
              simp only [List.length_cons]; omega
          exact aux _ (finList B) hnodup_map (fun z _ => mem_finList z)
        simpa [length_finList] using hlen_f
      omega
    exact Nat.mul_le_mul_right _ hlen_le
  -- Part B: strictly higher levels (`i / B > ℓ`, since `i > p` implies `i / B ≥ ℓ`)
  -- Each such `i` has `d = L - 1 - i / B < e`.
  -- Sum over all `i ∈ finRange (B * L)` with `L - 1 - i / B < e` is `B * ∑_{d=0}^{e-1} 4^d < B * 4^e / 3 < B * 4^e`!
  have hpartB : (((List.finRange (B * L)).drop (p.val + 1)).filter (fun i => decide (i.val / B ≠ ℓ))
      |>.map (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum <
      B * (2 ^ e * 2 ^ e) := by
    -- Every element in `drop (p.val + 1)` has `i.val > p.val`, so `i.val / B ≥ ℓ`,
    -- hence `i.val / B ≠ ℓ` implies `i.val / B > ℓ`, i.e., `L - 1 - i.val / B < e`.
    have hgt : ∀ i ∈ ((List.finRange (B * L)).drop (p.val + 1)).filter (fun i => decide (i.val / B ≠ ℓ)),
        L - 1 - i.val / B < e := by
      intro i hi
      rcases List.mem_filter.mp hi with ⟨hmem, hne⟩
      have hne' : i.val / B ≠ ℓ := of_decide_eq_true hne
      have hidx : p.val < i.val := by
        rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, List.getElem_finRange, Fin.cast]
        omega
      have hi_lt : i.val / B < L := Nat.div_lt_of_lt_mul i.isLt
      have hge : ℓ ≤ i.val / B := Nat.div_le_div_right (Nat.le_of_lt hidx)
      have hlt : ℓ < i.val / B := by omega
      dsimp only [e]
      omega
    -- Upper bound by grouping by `d ∈ List.range e`:
    -- For each `d < e`, there are at most `B` indices `i` with `L - 1 - i.val / B = d`.
    have hsum_by_d : ∀ (m : Nat) (l : List (Fin (B * L))),
        l.Nodup → (∀ i ∈ l, L - 1 - i.val / B < m) →
        (l.map (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum ≤
        B * ((List.range m).map (fun d => 2 ^ d * 2 ^ d)).sum := by
      intro m l hnodup hlt_m
      induction m generalizing l with
      | zero =>
        cases l with
        | nil => simp
        | cons a _ => have := hlt_m a (List.Mem.head _); omega
      | succ m ihm =>
        rw [List.range_succ, List.map_append, list_sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_add]
        have hpart : (l.map (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum =
            ((l.filter (fun i => decide (L - 1 - i.val / B < m))).map
              (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum +
            ((l.filter (fun i => decide (L - 1 - i.val / B = m))).map
              (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum := by
          clear ihm hnodup
          induction l with
          | nil => simp
          | cons a t ih =>
            have ha := hlt_m a (List.Mem.head _)
            rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
            have iht := ih (fun x hx => hlt_m x (List.Mem.tail _ hx))
            by_cases h : L - 1 - a.val / B < m
            · have hne : L - 1 - a.val / B ≠ m := by omega
              simp [h, hne, iht]; omega
            · have heq : L - 1 - a.val / B = m := by omega
              simp [heq, iht]; omega
        rw [hpart]
        have h1 := ihm (l.filter (fun i => decide (L - 1 - i.val / B < m))) (hnodup.filter _)
          (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
        have h2 : ((l.filter (fun i => decide (L - 1 - i.val / B = m))).map
            (fun i => geoRadius B L i.val * geoRadius B L i.val)).sum ≤ B * (2 ^ m * 2 ^ m) := by
          have hconst : ∀ i ∈ l.filter (fun i => decide (L - 1 - i.val / B = m)),
              geoRadius B L i.val * geoRadius B L i.val = 2 ^ m * 2 ^ m := by
            intro i hi
            have hm : L - 1 - i.val / B = m := of_decide_eq_true (List.mem_filter.mp hi).2
            simp [geoRadius, hm]
          have hsum_eq : ∀ (u : List (Fin (B * L))) (f : Fin (B * L) → Nat) (c : Nat),
              (∀ i ∈ u, f i = c) → (u.map f).sum = u.length * c := by
            intro u f c hfc
            induction u with
            | nil => simp
            | cons a t ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
                  hfc a (List.Mem.head _), ih (fun x hx => hfc x (List.Mem.tail _ hx))]
              omega
          rw [hsum_eq _ _ _ hconst]
          -- All `i` in this filter have `i.val / B = L - 1 - m` (since `i.val / B < L`), so at most `B` elements!
          have hlen_le : (l.filter (fun i => decide (L - 1 - i.val / B = m))).length ≤ B := by
            let f : Fin (B * L) → Fin B := fun i => ⟨i.val % B, Nat.mod_lt _ (by omega)⟩
            have hnodup_f : ((l.filter (fun i => decide (L - 1 - i.val / B = m))).map f).Nodup := by
              have hpw : (l.filter (fun i => decide (L - 1 - i.val / B = m))).Pairwise
                  (fun a b => a ≠ b ∧ L - 1 - a.val / B = m ∧ L - 1 - b.val / B = m) := by
                have h1 := List.pairwise_iff_getElem.mp (hnodup.filter (fun i => decide (L - 1 - i.val / B = m)))
                rw [List.pairwise_iff_getElem]
                intro i j hi hj hij
                have hmi := List.mem_filter.mp (List.getElem_mem hi)
                have hmj := List.mem_filter.mp (List.getElem_mem hj)
                exact ⟨h1 i j hi hj hij, of_decide_eq_true hmi.2, of_decide_eq_true hmj.2⟩
              exact List.Pairwise.map f (fun a b ⟨hne, ha, hb⟩ heq => by
                have hmod : a.val % B = b.val % B := congrArg Fin.val heq
                have ha_lt : a.val / B < L := Nat.div_lt_of_lt_mul a.isLt
                have hb_lt : b.val / B < L := Nat.div_lt_of_lt_mul b.isLt
                have hdiv : a.val / B = b.val / B := by omega
                have hda := Nat.div_add_mod a.val B
                have hdb := Nat.div_add_mod b.val B
                rw [hdiv] at hda
                exact hne (Fin.ext (by omega))) hpw
            have aux : ∀ (l₁ l₂ : List (Fin B)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
              intro l₁ l₂ h₁ hsub
              induction l₁ generalizing l₂ with
              | nil => exact Nat.zero_le _
              | cons x t iht =>
                rcases List.nodup_cons.mp h₁ with ⟨hxt, ht⟩
                have hx2 : x ∈ l₂ := hsub x (List.Mem.head _)
                have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx2
                have hsub' : ∀ y ∈ t, y ∈ l₂.erase x := fun y hyt =>
                  (List.mem_erase_of_ne (fun h => hxt (by rw [← h]; exact hyt))).mpr
                    (hsub y (List.Mem.tail _ hyt))
                have hle' := iht (l₂.erase x) ht hsub'
                have hlen : l₂.length = (l₂.erase x).length + 1 := by simpa using hperm.length_eq
                simp only [List.length_cons]; omega
            have hle := aux _ (finList B) hnodup_f (fun z _ => mem_finList z)
            simpa [length_finList] using hle
          exact Nat.mul_le_mul_right _ hlen_le
        omega
    have hnodup_drop : ((List.finRange (B * L)).drop (p.val + 1)).Nodup := by
      have hfull := nodup_finList (B * L)
      unfold finList at hfull
      have heq := List.take_append_drop (p.val + 1) (List.finRange (B * L))
      rw [← heq] at hfull
      exact (List.nodup_append.mp hfull).2.1
    have hB_le := hsum_by_d e _ (hnodup_drop.filter _) hgt
    have h4 := three_mul_sum_four_pow e
    have h4eq : 4 ^ e = 2 ^ e * 2 ^ e := (two_pow_sq e).symm
    have hsum_lt : ((List.range e).map (fun d => 2 ^ d * 2 ^ d)).sum < 2 ^ e * 2 ^ e := by
      omega
    have hmul_lt : B * ((List.range e).map (fun d => 2 ^ d * 2 ^ d)).sum < B * (2 ^ e * 2 ^ e) :=
      Nat.mul_lt_mul_of_pos_left hsum_lt (by omega)
    omega
  rw [hRp]
  have : 2 * B * (2 ^ e * 2 ^ e) = B * (2 ^ e * 2 ^ e) + B * (2 ^ e * 2 ^ e) := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

/-! ## 5. Unconditional Deterministic Ω((1/ε) log(ε n)) Lower Bound for 1-Pass (1+ε)-Approx 3-dec-count -/

/-- A deterministic 1-pass streaming algorithm achieving a `(1 + 1 / (2 * B))`-multiplicative
    approximation to `dec3Count` on streams of length `t` over `Fin n`:
    for every stream `s` of length `t`, `dec3Count s ≤ out ≤ (1 + 1/(2B)) * dec3Count s`
    (expressed in exact integer arithmetic as `2 * B * out ≤ (2 * B + 1) * dec3Count s`). -/
structure ApproxDet3DecAlg (n t B : Nat) where
  spaceBits : Nat
  State : Type
  encode : State → Fin (2 ^ spaceBits)
  encode_inj : ∀ s₁ s₂, encode s₁ = encode s₂ → s₁ = s₂
  init : State
  step : State → Fin n → State
  output : State → Nat
  approx : ∀ s : List (Fin n), s.length = t →
    let K := dec3Count (s.map Fin.val)
    let est := output (s.foldl step init)
    K ≤ est ∧ 2 * B * est ≤ (2 * B + 1) * K

/-- Convert `blockStream 0 (geoSpec B L x)` into `List (Fin (geoAlphabet B L))`. -/
def geoStreamFin (B L : Nat) (x : Fin (B * L) → Bool) : List (Fin (geoAlphabet B L)) :=
  (blockStream 0 (geoSpec B L x)).attach.map fun ⟨v, hv⟩ =>
    ⟨v, by
      have hlt := (blockStream_mem hv).2
      have hw := specWidth_geoSpec_eq B L x (fun _ => false)
      unfold geoAlphabet
      omega⟩

theorem geoStreamFin_map_val (B L : Nat) (x : Fin (B * L) → Bool) :
    (geoStreamFin B L x).map Fin.val = blockStream 0 (geoSpec B L x) := by
  unfold geoStreamFin
  rw [List.map_map]
  simp

theorem geoStreamFin_length (B L : Nat) (x : Fin (B * L) → Bool) :
    (geoStreamFin B L x).length = geoStreamLen B L := by
  have := congrArg List.length (geoStreamFin_map_val B L x)
  rw [List.length_map, blockStream_length, specLen_geoSpec_eq B L x (fun _ => false)] at this
  exact this

/-- Find the largest index `p : Fin m` where two distinct bit-vectors `x, y : Fin m → Bool` differ. -/
theorem exists_max_diff {m : Nat} {x y : Fin m → Bool} (hne : x ≠ y) :
    ∃ p : Fin m, x p ≠ y p ∧ ∀ q : Fin m, p.val < q.val → x q = y q := by
  induction m with
  | zero =>
    exfalso; apply hne; funext i; exact Fin.elim0 i
  | succ m ih =>
    by_cases hlast : x ⟨m, Nat.lt_succ_self m⟩ ≠ y ⟨m, Nat.lt_succ_self m⟩
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, fun q hq => by dsimp only at hq; have := q.isLt; omega⟩
    · have hlast_eq : x ⟨m, Nat.lt_succ_self m⟩ = y ⟨m, Nat.lt_succ_self m⟩ :=
        Classical.byContradiction hlast
      let x' : Fin m → Bool := fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y' : Fin m → Bool := fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne' : x' ≠ y' := by
        intro heq; apply hne; funext i
        by_cases him : i.val < m
        · exact congrFun heq ⟨i.val, him⟩
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
          rw [this]; exact hlast_eq
      rcases ih hne' with ⟨p', hp'_ne, hp'_max⟩
      refine ⟨⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩, hp'_ne, fun q hq => ?_⟩
      by_cases hqm : q.val < m
      · exact hp'_max ⟨q.val, hqm⟩ hq
      · have : q = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := q.isLt; omega)
        rw [this]; exact hlast_eq

/-- **Track 2 — Unconditional Deterministic Space Lower Bound (`Ω((1/ε) log(ε n))`)**:
    For every `B ≥ 1` (`ε = 1 / (2 * B)`) and `L ≥ 1`, any deterministic 1-pass streaming
    algorithm achieving a `(1 + 1/(2B))`-multiplicative approximation to `dec3Count` on
    streams of length `geoStreamLen B L + 1` over `Fin (geoAlphabet B L)` must use at least
    `B * L` bits of space! -/
theorem approx_3dec_deterministic_lower_bound {B L : Nat} (hB : 1 ≤ B)
    (alg : ApproxDet3DecAlg (geoAlphabet B L) (geoStreamLen B L + 1) B) :
    B * L ≤ alg.spaceBits := by
  let φ : Fin (2 ^ (B * L)) → Fin (2 ^ alg.spaceBits) := fun idx =>
    alg.encode ((geoStreamFin B L (finToBits (B * L) idx)).foldl alg.step alg.init)
  have hφ_inj : ∀ i j : Fin (2 ^ (B * L)), φ i = φ j → i = j := by
    intro i j hij
    have hst : (geoStreamFin B L (finToBits (B * L) i)).foldl alg.step alg.init =
        (geoStreamFin B L (finToBits (B * L) j)).foldl alg.step alg.init :=
      alg.encode_inj _ _ hij
    apply finToBits_injective (B * L) i j
    apply Classical.byContradiction
    intro hne
    let x := finToBits (B * L) i
    let y := finToBits (B * L) j
    rcases exists_max_diff hne with ⟨p, hp_ne, hp_max⟩
    -- Query value `q = specWidth ((geoSpec B L x).take p.val)`
    let pre_x := (geoSpec B L x).take p.val
    let suf_x := (geoSpec B L x).drop p.val
    let pre_y := (geoSpec B L y).take p.val
    let suf_y := (geoSpec B L y).drop p.val
    have hpre_w : specWidth pre_x = specWidth pre_y := by
      unfold pre_x pre_y geoSpec
      rw [← List.map_take, ← List.map_take]
      generalize ((finList (B * L)).take p.val) = l
      induction l with
      | nil => rfl
      | cons a t ih => simp [specWidth, ih]
    have hq_lt : specWidth pre_x < geoAlphabet B L := by
      have hsplit_w : specWidth (pre_x ++ suf_x) = specWidth pre_x + specWidth suf_x := by
        clear hpre_w
        induction pre_x with
        | nil => simp [specWidth]
        | cons hd t ih => rcases hd with ⟨R, b⟩; simp [specWidth, ih]; omega
      have hcat : pre_x ++ suf_x = geoSpec B L x := List.take_append_drop p.val _
      rw [hcat] at hsplit_w
      have hpos : 0 < specWidth suf_x := by
        have hlen : p.val < (geoSpec B L x).length := by rw [geoSpec_length]; exact p.isLt
        have hsuf_cons : suf_x = (geoRadius B L p.val, x p) :: (geoSpec B L x).drop (p.val + 1) := by
          unfold suf_x
          rw [List.drop_eq_getElem_cons hlen]
          congr 1
          simp [geoSpec, finList]
        rw [hsuf_cons, specWidth]
        omega
      have hw_eq := specWidth_geoSpec_eq B L x (fun _ => false)
      unfold geoAlphabet
      omega
    let qElem : Fin (geoAlphabet B L) := ⟨specWidth pre_x, hq_lt⟩
    -- Feeding `qElem` to both streams produces the SAME final state & output `est`!
    have hsame_out :
        alg.output ((geoStreamFin B L x ++ [qElem]).foldl alg.step alg.init) =
        alg.output ((geoStreamFin B L y ++ [qElem]).foldl alg.step alg.init) := by
      simp only [List.foldl_append]
      exact congrArg (fun st => alg.output ([qElem].foldl alg.step st)) hst
    have hlen_x : (geoStreamFin B L x ++ [qElem]).length = geoStreamLen B L + 1 := by
      simp [geoStreamFin_length]
    have hlen_y : (geoStreamFin B L y ++ [qElem]).length = geoStreamLen B L + 1 := by
      simp [geoStreamFin_length]
    have hax := alg.approx (geoStreamFin B L x ++ [qElem]) hlen_x
    have hay := alg.approx (geoStreamFin B L y ++ [qElem]) hlen_y
    -- Compute exact `dec3Count` for both `x` and `y` at query `qElem`
    have hkx : dec3Count ((geoStreamFin B L x ++ [qElem]).map Fin.val) = specWeight suf_x := by
      rw [List.map_append, geoStreamFin_map_val]
      simp only [List.map_cons, List.map_nil, qElem]
      have hcat : geoSpec B L x = pre_x ++ suf_x := (List.take_append_drop p.val _).symm
      conv => lhs; rw [hcat]
      simpa using blockStream_query 0 pre_x suf_x
    have hky : dec3Count ((geoStreamFin B L y ++ [qElem]).map Fin.val) = specWeight suf_y := by
      rw [List.map_append, geoStreamFin_map_val]
      simp only [List.map_cons, List.map_nil, qElem]
      rw [hpre_w]
      have hcat : geoSpec B L y = pre_y ++ suf_y := (List.take_append_drop p.val _).symm
      conv => lhs; rw [hcat]
      simpa using blockStream_query 0 pre_y suf_y
    -- Since `x` and `y` agree on all indices `> p`, their tails `drop (p + 1)` are IDENTICAL!
    have htail_eq : (geoSpec B L x).drop (p.val + 1) = (geoSpec B L y).drop (p.val + 1) := by
      unfold geoSpec finList
      rw [← List.map_drop, ← List.map_drop]
      apply List.map_congr_left
      intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
      simp only [List.getElem_drop, List.getElem_finRange]
      have hgt : p.val < p.val + 1 + k := by omega
      have hxy := hp_max ⟨p.val + 1 + k, by simp at hk; omega⟩ hgt
      exact congrArg (Prod.mk (geoRadius B L (p.val + 1 + k))) hxy
    have hsuf_x_eq : specWeight suf_x =
        (if x p then geoRadius B L p.val * geoRadius B L p.val else 0) +
        specWeight ((geoSpec B L x).drop (p.val + 1)) := by
      have hlen : p.val < (geoSpec B L x).length := by rw [geoSpec_length]; exact p.isLt
      have hs : suf_x = (geoRadius B L p.val, x p) :: (geoSpec B L x).drop (p.val + 1) := by
        unfold suf_x
        rw [List.drop_eq_getElem_cons hlen]
        congr 1; simp [geoSpec, finList]
      rw [hs, specWeight]
    have hsuf_y_eq : specWeight suf_y =
        (if y p then geoRadius B L p.val * geoRadius B L p.val else 0) +
        specWeight ((geoSpec B L x).drop (p.val + 1)) := by
      have hlen : p.val < (geoSpec B L y).length := by rw [geoSpec_length]; exact p.isLt
      have hs : suf_y = (geoRadius B L p.val, y p) :: (geoSpec B L y).drop (p.val + 1) := by
        unfold suf_y
        rw [List.drop_eq_getElem_cons hlen]
        congr 1; simp [geoSpec, finList]
      rw [hs, specWeight, htail_eq]
    have htail_lt := geoSpec_tail_lt hB x p
    rw [hkx] at hax
    rw [hky, ← hsame_out] at hay
    cases hxp : x p <;> cases hyp : y p
    · exact hp_ne (hxp.trans hyp.symm)
    · -- `x p = false`, `y p = true`: `specWeight suf_y = tail + R²`, `specWeight suf_x = tail`
      simp only [hxp, hyp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsuf_x_eq hsuf_y_eq
      rw [hsuf_x_eq] at hax
      rw [hsuf_y_eq] at hay
      -- `tail + R² ≤ est` and `2*B * est ≤ (2*B + 1) * tail`, contradiction with `tail < 2*B * R²`!
      have hmul : 2 * B * (geoRadius B L p.val * geoRadius B L p.val +
          specWeight ((geoSpec B L x).drop (p.val + 1))) ≤
          2 * B * alg.output ((geoStreamFin B L x ++ [qElem]).foldl alg.step alg.init) :=
        Nat.mul_le_mul_left (2 * B) hay.1
      have h1 := hax.2
      rw [Nat.mul_add] at hmul
      have h2 : (2 * B + 1) * specWeight ((geoSpec B L x).drop (p.val + 1)) =
          2 * B * specWeight ((geoSpec B L x).drop (p.val + 1)) +
          specWeight ((geoSpec B L x).drop (p.val + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · -- `x p = true`, `y p = false`: symmetric
      simp only [hxp, hyp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsuf_x_eq hsuf_y_eq
      rw [hsuf_x_eq] at hax
      rw [hsuf_y_eq] at hay
      have hmul : 2 * B * (geoRadius B L p.val * geoRadius B L p.val +
          specWeight ((geoSpec B L x).drop (p.val + 1))) ≤
          2 * B * alg.output ((geoStreamFin B L x ++ [qElem]).foldl alg.step alg.init) :=
        Nat.mul_le_mul_left (2 * B) hax.1
      have h1 := hay.2
      rw [Nat.mul_add] at hmul
      have h2 : (2 * B + 1) * specWeight ((geoSpec B L x).drop (p.val + 1)) =
          2 * B * specWeight ((geoSpec B L x).drop (p.val + 1)) +
          specWeight ((geoSpec B L x).drop (p.val + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · exact hp_ne (hxp.trans hyp.symm)
  have hpow_le : 2 ^ (B * L) ≤ 2 ^ alg.spaceBits := le_of_fin_injective φ hφ_inj
  exact Nat.le_of_not_lt fun hgt =>
    Nat.not_lt.mpr hpow_le (Nat.pow_lt_pow_right (by omega) hgt)

/-! ## 6. 1-Way Randomized Reduction from Augmented Index (`AugIndex (B * L)`) -/

/-- A 1-pass randomized streaming algorithm achieving a `(1 + 1 / (2 * B))`-multiplicative
    approximation to `dec3Count` with failure probability at most `δ` (abstracted over
    a probability space / good-event predicate `Good r s` on random tapes `r : Rand`). -/
structure ApproxRand3DecAlg (n t B : Nat) where
  Rand : Type
  spaceBits : Nat
  State : Type
  encode : State → Fin (2 ^ spaceBits)
  encode_inj : ∀ s₁ s₂, encode s₁ = encode s₂ → s₁ = s₂
  init : Rand → State
  step : Rand → State → Fin n → State
  output : Rand → State → Nat
  /-- Good event for tape `r` on stream `s`: approximation holds. -/
  good : Rand → List (Fin n) → Prop
  good_approx : ∀ r s, s.length = t → good r s →
    let K := dec3Count (s.map Fin.val)
    let est := output r (s.foldl (step r) (init r))
    K ≤ est ∧ 2 * B * est ≤ (2 * B + 1) * K

/-- A 1-way randomized protocol for Augmented Index on `M` bits:
    Alice holds `x : Fin M → Bool` and sends a message of `commBits` bits to Bob;
    Bob holds an index `p : Fin M` and the suffix `suf : ∀ q, p.val < q.val → Bool`
    agreeing with `x`, and outputs a guess for `x p`. -/
structure OneWayAugIndexProtocol (M : Nat) where
  Rand : Type
  commBits : Nat
  aliceMsg : Rand → (Fin M → Bool) → Fin (2 ^ commBits)
  bobDecide : Rand → Fin (2 ^ commBits) → (p : Fin M) → (Fin M → Bool) → Bool
  /-- Event on which Bob's output is guaranteed to equal `x p`. -/
  good : Rand → (Fin M → Bool) → Fin M → Prop
  correct : ∀ r x p y,
    (∀ q : Fin M, p.val < q.val → y q = x q) →
    good r x p →
    bobDecide r (aliceMsg r x) p y = x p

/-- **Track 2 — Unconditional 1-Way Augmented Index Reduction**:
    Any `M`-bit 1-pass randomized `(1 + 1/(2B))`-approximation streaming algorithm for
    `dec3Count` on streams of length `geoStreamLen B L + 1` over `Fin (geoAlphabet B L)`
    yields a 1-way randomized protocol for `AugIndex (B * L)` with the EXACT SAME
    communication cost `alg.spaceBits` bits! -/
noncomputable def approx3DecToAugIndex {B L : Nat} (hB : 1 ≤ B)
    (alg : ApproxRand3DecAlg (geoAlphabet B L) (geoStreamLen B L + 1) B) :
    OneWayAugIndexProtocol (B * L) :=
  -- Helper: canonical query element for index `p` (independent of `x`!)
  let qVal (p : Fin (B * L)) : Nat := specWidth ((geoSpec B L (fun _ => false)).take p.val)
  have hqVal_eq : ∀ (x : Fin (B * L) → Bool) (p : Fin (B * L)),
      specWidth ((geoSpec B L x).take p.val) = qVal p := by
    intro x p
    unfold qVal geoSpec
    rw [← List.map_take, ← List.map_take]
    generalize ((finList (B * L)).take p.val) = l
    induction l with
    | nil => rfl
    | cons a t ih => simp [specWidth, ih]
  have hqVal_lt : ∀ p : Fin (B * L), qVal p < geoAlphabet B L := by
    intro p
    let x0 : Fin (B * L) → Bool := fun _ => false
    have hsplit_w : specWidth ((geoSpec B L x0).take p.val ++ (geoSpec B L x0).drop p.val) =
        specWidth ((geoSpec B L x0).take p.val) + specWidth ((geoSpec B L x0).drop p.val) := by
      generalize ((geoSpec B L x0).take p.val) = pre
      induction pre with
      | nil => simp [specWidth]
      | cons hd t ih => rcases hd with ⟨R, b⟩; simp [specWidth, ih]; omega
    rw [List.take_append_drop] at hsplit_w
    have hpos : 0 < specWidth ((geoSpec B L x0).drop p.val) := by
      have hlen : p.val < (geoSpec B L x0).length := by rw [geoSpec_length]; exact p.isLt
      rw [List.drop_eq_getElem_cons hlen]
      simp only [geoSpec, finList, specWidth]
      omega
    unfold geoAlphabet qVal
    change specWidth ((geoSpec B L x0).take p.val) < specWidth (geoSpec B L x0)
    omega
  -- Decode `State` from `Fin (2 ^ alg.spaceBits)` using `Classical.choice` on `encode_inj`
  let decodeState (msg : Fin (2 ^ alg.spaceBits)) (r : alg.Rand) : alg.State :=
    @dite _ (∃ st, alg.encode st = msg) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => alg.init r)
  have hdecode_encode : ∀ (r : alg.Rand) (st : alg.State),
      decodeState (alg.encode st) r = st := by
    intro r st
    have hex : ∃ st', alg.encode st' = alg.encode st := ⟨st, rfl⟩
    dsimp only [decodeState]
    rw [dif_pos hex]
    exact alg.encode_inj _ _ (Classical.choose_spec hex)
  { Rand := alg.Rand
    commBits := alg.spaceBits
    aliceMsg := fun r x => alg.encode ((geoStreamFin B L x).foldl (alg.step r) (alg.init r))
    bobDecide := fun r msg p y =>
      let st := decodeState msg r
      let qElem : Fin (geoAlphabet B L) := ⟨qVal p, hqVal_lt p⟩
      let est := alg.output r (alg.step r st qElem)
      let tailW := specWeight ((geoSpec B L y).drop (p.val + 1))
      -- If `x p = false`, `2 * B * est ≤ (2 * B + 1) * tailW`;
      -- if `x p = true`, `2 * B * est ≥ 2 * B * (tailW + R_p²) > (2 * B + 1) * tailW`!
      decide ((2 * B + 1) * tailW < 2 * B * est)
    good := fun r x p =>
      alg.good r (geoStreamFin B L x ++ [⟨qVal p, hqVal_lt p⟩])
    correct := by
      intro r x p y hy hgood
      dsimp only
      rw [hdecode_encode r ((geoStreamFin B L x).foldl (alg.step r) (alg.init r))]
      let qElem : Fin (geoAlphabet B L) := ⟨qVal p, hqVal_lt p⟩
      have hlen : (geoStreamFin B L x ++ [qElem]).length = geoStreamLen B L + 1 := by
        simp [geoStreamFin_length]
      have happrox := alg.good_approx r _ hlen hgood
      have hfold : (geoStreamFin B L x ++ [qElem]).foldl (alg.step r) (alg.init r) =
          alg.step r ((geoStreamFin B L x).foldl (alg.step r) (alg.init r)) qElem := by
        simp [List.foldl_append]
      rw [hfold] at happrox
      -- Exact `dec3Count` of `geoStreamFin B L x ++ [qElem]`
      have hk : dec3Count ((geoStreamFin B L x ++ [qElem]).map Fin.val) =
          (if x p then geoRadius B L p.val * geoRadius B L p.val else 0) +
          specWeight ((geoSpec B L x).drop (p.val + 1)) := by
        rw [List.map_append, geoStreamFin_map_val]
        simp only [List.map_cons, List.map_nil, qElem]
        rw [← hqVal_eq x p]
        have hq := blockStream_query 0 ((geoSpec B L x).take p.val) ((geoSpec B L x).drop p.val)
        rw [List.take_append_drop, Nat.zero_add] at hq
        rw [hq]
        have hlt : p.val < (geoSpec B L x).length := by rw [geoSpec_length]; exact p.isLt
        rw [List.drop_eq_getElem_cons hlt]
        simp [geoSpec, finList, specWeight]
      -- Tail of `y` equals tail of `x`
      have htail_eq : (geoSpec B L y).drop (p.val + 1) = (geoSpec B L x).drop (p.val + 1) := by
        unfold geoSpec finList
        rw [← List.map_drop, ← List.map_drop]
        apply List.map_congr_left
        intro q hq
        rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
        simp only [List.getElem_drop, List.getElem_finRange]
        have hgt : p.val < p.val + 1 + k := by omega
        have hxy := hy ⟨p.val + 1 + k, by simp at hk; omega⟩ hgt
        simp [hxy]
      rw [htail_eq]
      rw [hk] at happrox
      dsimp only [qElem] at happrox
      have htail_lt := geoSpec_tail_lt hB x p
      cases hxp : x p
      · simp only [hxp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at happrox
        simp only [decide_eq_false_iff_not]
        omega
      · simp only [hxp, ↓reduceIte] at happrox
        simp only [decide_eq_true_eq]
        have hmul := Nat.mul_le_mul_left (2 * B) happrox.1
        rw [Nat.mul_add] at hmul
        have h2 : (2 * B + 1) * specWeight ((geoSpec B L x).drop (p.val + 1)) =
            2 * B * specWeight ((geoSpec B L x).drop (p.val + 1)) +
            specWeight ((geoSpec B L x).drop (p.val + 1)) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega }

/-- **Track 2 — Randomized Space Lower Bound (via Augmented Index Bridge)**:
    Given any 1-way randomized communication lower bound `B * L ≤ C * P.commBits`
    for `AugIndex (B * L)` (e.g., Miltersen–Nisan–Safra–Wigderson 1998), any 1-pass
    randomized `(1 + 1/(2B))`-approximation streaming algorithm for `dec3Count` satisfies
    `B * L ≤ C * alg.spaceBits` (`Ω((1/ε) log(ε n))`). -/
theorem approx_3dec_randomized_lower_bound {B L C : Nat} (hB : 1 ≤ B)
    (alg : ApproxRand3DecAlg (geoAlphabet B L) (geoStreamLen B L + 1) B)
    (hAugIdx : ∀ P : OneWayAugIndexProtocol (B * L), B * L ≤ C * P.commBits) :
    B * L ≤ C * alg.spaceBits :=
  hAugIdx (approx3DecToAugIndex hB alg)

end CCReport
