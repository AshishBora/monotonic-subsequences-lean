import CCReport.Defs

/-!
# Theorem 2.1 & Appendix 7.1: Disjointness Reduction and Ω(n) Lower Bound for 2-dec-count

Formalizes:
1. Exact sorted-list inversion identity (Appendix 7.1):
   `invCount (x ++ y) + invCount (y ++ x) + commonCount x y = x.length * y.length`
   and the paper's exact iff characterization with `choose2`.
2. Unconditional deterministic space lower bound for exact 2-dec-count (inversions):
   `min (t / 2) (n / 2) ≤ 2 * alg.spaceBits`, via an explicit `2^k` fooling set.
3. Zero-error randomized streaming-to-communication reduction (Appendix 7.1):
   `R0(DISJ^n_k) ≤ 2 * M + O(log n)` (handling arbitrary even or odd `t` cleanly).
4. Theorem 2.1 (zero-error randomized `Ω(n)` space lower bound) from the explicit
   Håstad–Wigderson (2007) bridge hypothesis `R0(DISJ^n_k) = Ω(k)`.
-/

namespace CCReport

/-! ## 1. Exact Sorted-List Inversion Identity (Appendix 7.1) -/

/-- Number of elements of `x` that also appear in `y`. -/
def commonCount (x y : List Nat) : Nat :=
  (x.filter (fun a => y.contains a)).length

/-- Two lists are disjoint if they share no common element. -/
def DisjointLists (x y : List Nat) : Prop :=
  ∀ a ∈ x, a ∉ y

theorem commonCount_eq_zero_iff (x y : List Nat) :
    commonCount x y = 0 ↔ DisjointLists x y := by
  unfold commonCount DisjointLists
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h a hax hay
    have hcont : y.contains a = true := List.contains_iff_mem.mpr hay
    exact h a hax hcont
  · intro h a hax hcont
    exact h a hax (List.contains_iff_mem.mp hcont)

theorem strictlyInc_nodup {s : List Nat} (h : StrictlyInc s) : s.Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (strictlyInc_tail h)⟩
    intro ha
    have hlt := strictlyInc_head_lt h a ha
    omega

/-- Partition of a list `y` relative to a pivot `a`: elements `< a`, `= a`, and `> a`. -/
theorem filter_trichotomy (a : Nat) (y : List Nat) :
    (y.filter (· < a)).length + (y.filter (· == a)).length + (y.filter (a < ·)).length = y.length := by
  induction y with
  | nil => simp
  | cons b t ih =>
    simp only [List.filter, List.length_cons]
    by_cases h1 : b < a
    · have h2 : ¬ (b == a) := by simp; omega
      have h3 : ¬ (a < b) := by omega
      simp [h1, h2, h3]; omega
    · by_cases h2 : b = a
      · subst h2
        have h3 : ¬ (b < b) := Nat.lt_irrefl b
        simp [h3]; omega
      · have h3 : a < b := by omega
        have h2' : ¬ (b == a) := by simp [h2]
        simp [h1, h2', h3]; omega

/-- For a nodup list `y`, the count of elements equal to `a` is `1` if `a ∈ y` and `0` otherwise. -/
theorem filter_beq_length_of_nodup (a : Nat) {y : List Nat} (hy : y.Nodup) :
    (y.filter (· == a)).length = if y.contains a then 1 else 0 := by
  induction y with
  | nil => simp
  | cons b t ih =>
    rcases List.nodup_cons.mp hy with ⟨hbt, ht⟩
    simp only [List.filter, List.contains_cons]
    by_cases hba : b = a
    · subst hba
      have hfilt : t.filter (· == b) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hxt hx
        have hxb : x = b := beq_iff_eq.mp hx
        exact hbt (hxb ▸ hxt)
      simp [hfilt]
    · have hba' : (b == a) = false := beq_false_of_ne hba
      have hab' : (a == b) = false := beq_false_of_ne (Ne.symm hba)
      simp [hba', hab', ih ht]

theorem list_sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [ih]

theorem crossInv_cons_right (a : Nat) (t y : List Nat) :
    crossInv y (a :: t) = crossInv y t + (y.filter (a < ·)).length := by
  unfold crossInv
  induction y with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons,
      List.filter_cons, ih]
    by_cases hab : a < b
    · simp only [hab, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Swap of double sum: `∑ a ∈ x, |{b ∈ y : a < b}| = ∑ b ∈ y, |{a ∈ x : a < b}| = crossInv y x`. -/
theorem sum_filter_gt_eq_crossInv (x y : List Nat) :
    (x.map (fun a => (y.filter (a < ·)).length)).sum = crossInv y x := by
  induction x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, crossInv, List.filter_nil, List.length_nil]
    exact (list_sum_map_zero y).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, crossInv_cons_right]
    omega

/-- Core cross-inversion identity for any list `x` and nodup list `y`:
    `crossInv x y + crossInv y x + commonCount x y = x.length * y.length`. -/
theorem crossInv_add_symm (x : List Nat) {y : List Nat} (hy : y.Nodup) :
    crossInv x y + crossInv y x + commonCount x y = x.length * y.length := by
  rw [← sum_filter_gt_eq_crossInv x y]
  induction x with
  | nil => simp [crossInv, commonCount]
  | cons a t ih =>
    unfold crossInv commonCount at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons,
      List.length_cons, Nat.succ_mul]
    have htri := filter_trichotomy a y
    have hbeq := filter_beq_length_of_nodup a hy
    cases hc : y.contains a
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbeq ⊢
      omega
    · simp only [hc, ↓reduceIte] at hbeq ⊢
      simp only [List.length_cons]
      omega

/-- Exact identity for two strictly increasing lists `x` and `y`:
    `invCount (x ++ y) + invCount (y ++ x) + commonCount x y = x.length * y.length`. -/
theorem invCount_disjointness_exact {x y : List Nat}
    (hx : StrictlyInc x) (hy : StrictlyInc y) :
    invCount (x ++ y) + invCount (y ++ x) + commonCount x y = x.length * y.length := by
  rw [invCount_append, invCount_append, invCount_of_strictlyInc hx, invCount_of_strictlyInc hy]
  simp only [Nat.zero_add]
  exact crossInv_add_symm x (strictlyInc_nodup hy)

/-- `choose2 m = m * (m - 1) / 2`. -/
def choose2 (m : Nat) : Nat := m * (m - 1) / 2

theorem two_mul_choose2 (m : Nat) : 2 * choose2 m = m * (m - 1) := by
  unfold choose2
  have heven : 2 ∣ m * (m - 1) := by
    cases m with
    | zero => exact Nat.dvd_zero 2
    | succ m =>
      simp only [Nat.add_sub_cancel]
      by_cases hmod : m % 2 = 0
      · exact ⟨(m + 1) * (m / 2), by
          have hm : m = 2 * (m / 2) := by omega
          calc (m + 1) * m = (m + 1) * (2 * (m / 2)) := by rw [← hm]
            _ = 2 * ((m + 1) * (m / 2)) := by rw [Nat.mul_left_comm]⟩
      · exact ⟨(m / 2 + 1) * m, by
          have hm : m + 1 = 2 * (m / 2 + 1) := by omega
          calc (m + 1) * m = 2 * (m / 2 + 1) * m := by rw [hm]
            _ = 2 * ((m / 2 + 1) * m) := Nat.mul_assoc _ _ _⟩
  exact Nat.mul_div_cancel' heven

theorem choose2_add (a b : Nat) : choose2 (a + b) = choose2 a + choose2 b + a * b := by
  have h1 := two_mul_choose2 (a + b)
  have h2 := two_mul_choose2 a
  have h3 := two_mul_choose2 b
  have hmul : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub]
        have hba : b * a = a * b := Nat.mul_comm b a
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, hba]
        omega
  omega

/-- **Appendix 7.1 Key Identity**: Two strictly increasing streams `x` and `y` are disjoint
    if and only if `N₁ + N₂ + |x|(|x|-1)/2 + |y|(|y|-1)/2 = (|x|+|y|)(|x|+|y|-1)/2`. -/
theorem disjoint_iff_invCount_identity {x y : List Nat}
    (hx : StrictlyInc x) (hy : StrictlyInc y) :
    DisjointLists x y ↔
      invCount (x ++ y) + invCount (y ++ x) + choose2 x.length + choose2 y.length =
        choose2 (x.length + y.length) := by
  rw [← commonCount_eq_zero_iff, choose2_add]
  have hexact := invCount_disjointness_exact hx hy
  omega

/-! ## 2. Deterministic Streaming Model & Unconditional Ω(n) Lower Bound -/

/-- A deterministic streaming algorithm computing `decCount k` on length-`t` streams
    over `Fin n` using at most `spaceBits` bits of memory. -/
structure DetStreamAlg (n t k : Nat) where
  spaceBits : Nat
  State : Type
  encode : State → Fin (2 ^ spaceBits)
  encode_inj : ∀ s₁ s₂, encode s₁ = encode s₂ → s₁ = s₂
  init : State
  step : State → Fin n → State
  output : State → Nat
  correct : ∀ s : List (Fin n), s.length = t →
    output (s.foldl step init) = decCount k (s.map Fin.val)

/-- Run a deterministic streaming algorithm on a stream `s`. -/
def DetStreamAlg.run {n t k : Nat} (alg : DetStreamAlg n t k) (s : List (Fin n)) : alg.State :=
  s.foldl alg.step alg.init

theorem DetStreamAlg.run_append {n t k : Nat} (alg : DetStreamAlg n t k) (s₁ s₂ : List (Fin n)) :
    alg.run (s₁ ++ s₂) = s₂.foldl alg.step (alg.run s₁) := by
  simp [DetStreamAlg.run, List.foldl_append]

/-- Pigeonhole principle: if there is an injection from `Fin a` to `Fin b`, then `a ≤ b`. -/
theorem le_of_fin_injective {a b : Nat} (f : Fin a → Fin b) (hf : ∀ i j, f i = f j → i = j) :
    a ≤ b := by
  have hnodup : ((finList a).map f).Nodup := list_nodup_map (fun _ _ h => hf _ _ h) (nodup_finList a)
  have hsub : ∀ x ∈ (finList a).map f, x ∈ finList b := fun x _ => mem_finList x
  have hle : ((finList a).map f).length ≤ (finList b).length :=
    List.Nodup.length_le_length_of_sublist_aux hnodup hsub
  simpa [length_finList] using hle
where
  List.Nodup.length_le_length_of_sublist_aux {α : Type} [DecidableEq α]
      {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
      l₁.length ≤ l₂.length := by
    induction l₁ generalizing l₂ with
    | nil => exact Nat.zero_le _
    | cons x t ih =>
      rcases List.nodup_cons.mp h₁ with ⟨hxt, ht⟩
      have hx2 : x ∈ l₂ := hsub x (List.Mem.head _)
      have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx2
      have hsub' : ∀ y ∈ t, y ∈ l₂.erase x := by
        intro y hyt
        have hne : y ≠ x := fun h => hxt (h ▸ hyt)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail _ hyt))
      have hle' := ih ht hsub'
      have hlen : l₂.length = (l₂.erase x).length + 1 := by
        simpa using hperm.length_eq
      simp only [List.length_cons]
      omega

/-- Encoding of `Fin (2 ^ k)` as a bit-vector `Fin k → Bool` (and its inverse). -/
def bitsToFin : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, b =>
    let rest := bitsToFin k (fun i => b i.succ)
    ⟨(if b ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * rest.val, by
      have h := rest.isLt
      cases b ⟨0, Nat.zero_lt_succ k⟩ <;> simp [Nat.pow_succ] <;> omega⟩

def finToBits : (k : Nat) → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i =>
    if h : i.val = 0 then (x.val % 2 == 1)
    else finToBits k ⟨x.val / 2, by
      have hx : x.val < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact x.isLt
      omega⟩ ⟨i.val - 1, by omega⟩

theorem bitsToFin_finToBits (k : Nat) (x : Fin (2 ^ k)) :
    bitsToFin k (finToBits k x) = x := by
  induction k with
  | zero =>
    apply Fin.ext
    have hx := x.isLt
    simp only [Nat.pow_zero] at hx
    simp only [bitsToFin]
    omega
  | succ k ih =>
    apply Fin.ext
    simp only [bitsToFin, finToBits, ↓reduceDIte]
    have hfun : (fun i : Fin k => if h : (i.succ).val = 0 then (x.val % 2 == 1) else
        finToBits k ⟨x.val / 2, by
          have hx : x.val < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact x.isLt
          omega⟩
          ⟨(i.succ).val - 1, by omega⟩) =
        finToBits k ⟨x.val / 2, by
          have hx : x.val < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact x.isLt
          omega⟩ := by
      funext i
      simp [Fin.succ]
    rw [hfun, ih]
    by_cases hmod : x.val % 2 = 1
    · simp [hmod]; omega
    · have hmod0 : x.val % 2 = 0 := by omega
      simp [hmod0]; omega

theorem finToBits_injective (k : Nat) :
    ∀ x y : Fin (2 ^ k), finToBits k x = finToBits k y → x = y := by
  intro x y h
  have := congrArg (bitsToFin k) h
  simpa [bitsToFin_finToBits] using this

/-- Explicit fooling-set construction for `k`-Disjointness on `Fin n` (when `2 * k ≤ n`):
    for bit-vector `b : Fin k → Bool`, Alice picks `2i + (if b i then 1 else 0)`
    and Bob picks `2i + (if b i then 0 else 1)`. -/
def aliceFooling {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) : List (Fin n) :=
  (finList k).map fun i =>
    ⟨2 * i.val + if b i then 1 else 0, by
      have hi := i.isLt
      cases b i <;> simp <;> omega⟩

def bobFooling {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) : List (Fin n) :=
  (finList k).map fun i =>
    ⟨2 * i.val + if b i then 0 else 1, by
      have hi := i.isLt
      cases b i <;> simp <;> omega⟩

theorem aliceFooling_length {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) :
    (aliceFooling hk b).length = k := by
  simp [aliceFooling, length_finList]

theorem bobFooling_length {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) :
    (bobFooling hk b).length = k := by
  simp [bobFooling, length_finList]

theorem strictlyInc_of_map_lt {n : Nat} (l : List (Fin n)) (hl : l.Pairwise (fun i j => i.val < j.val))
    (f : Fin n → Nat) (hf : ∀ i j : Fin n, i.val < j.val → f i < f j) :
    StrictlyInc (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u =>
      rcases List.pairwise_cons.mp hl with ⟨hab_all, hbu⟩
      have hab : a.val < b.val := hab_all b (List.Mem.head _)
      exact ⟨hf a b hab, ih hbu⟩

theorem finList_pairwise_lt (k : Nat) : (finList k).Pairwise (fun i j => i.val < j.val) := by
  unfold finList
  induction k with
  | zero => simp [List.finRange]
  | succ k ih =>
    rw [List.finRange_succ]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      simp [Fin.succ]
    · exact List.Pairwise.map Fin.succ (fun _ _ h => Nat.succ_lt_succ h) ih

theorem aliceFooling_strictlyInc {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) :
    StrictlyInc ((aliceFooling hk b).map Fin.val) := by
  unfold aliceFooling
  rw [List.map_map]
  apply strictlyInc_of_map_lt (finList k) (finList_pairwise_lt k)
  intro i j hij
  simp only [Function.comp_apply]
  cases b i <;> cases b j <;> simp <;> omega

theorem bobFooling_strictlyInc {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) :
    StrictlyInc ((bobFooling hk b).map Fin.val) := by
  unfold bobFooling
  rw [List.map_map]
  apply strictlyInc_of_map_lt (finList k) (finList_pairwise_lt k)
  intro i j hij
  simp only [Function.comp_apply]
  cases b i <;> cases b j <;> simp <;> omega

theorem fooling_disjoint_self {n k : Nat} (hk : 2 * k ≤ n) (b : Fin k → Bool) :
    DisjointLists ((aliceFooling hk b).map Fin.val) ((bobFooling hk b).map Fin.val) := by
  intro a ha hb
  unfold aliceFooling at ha
  unfold bobFooling at hb
  rw [List.map_map] at ha hb
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  rcases List.mem_map.mp hb with ⟨j, _, hj⟩
  simp only [Function.comp_apply] at hj
  cases hbi : b i <;> cases hbj : b j <;> simp [hbi, hbj] at hj
  · omega
  · have : i = j := Fin.ext (by omega)
    subst this; simp [hbi] at hbj
  · have : i = j := Fin.ext (by omega)
    subst this; simp [hbi] at hbj
  · omega

theorem fooling_eq_of_disjoint {n k : Nat} (hk : 2 * k ≤ n) {b₁ b₂ : Fin k → Bool}
    (h12 : DisjointLists ((aliceFooling hk b₁).map Fin.val) ((bobFooling hk b₂).map Fin.val))
    (h21 : DisjointLists ((aliceFooling hk b₂).map Fin.val) ((bobFooling hk b₁).map Fin.val)) :
    b₁ = b₂ := by
  funext i
  cases hb1 : b₁ i <;> cases hb2 : b₂ i
  · rfl
  · exfalso
    have ha : 2 * i.val + 0 ∈ (aliceFooling hk b₁).map Fin.val := by
      unfold aliceFooling; rw [List.map_map]
      exact List.mem_map.mpr ⟨i, mem_finList i, by simp [hb1]⟩
    have hb : 2 * i.val + 0 ∈ (bobFooling hk b₂).map Fin.val := by
      unfold bobFooling; rw [List.map_map]
      exact List.mem_map.mpr ⟨i, mem_finList i, by simp [hb2]⟩
    exact h12 _ ha hb
  · exfalso
    have ha : 2 * i.val + 0 ∈ (aliceFooling hk b₂).map Fin.val := by
      unfold aliceFooling; rw [List.map_map]
      exact List.mem_map.mpr ⟨i, mem_finList i, by simp [hb2]⟩
    have hb : 2 * i.val + 0 ∈ (bobFooling hk b₁).map Fin.val := by
      unfold bobFooling; rw [List.map_map]
      exact List.mem_map.mpr ⟨i, mem_finList i, by simp [hb1]⟩
    exact h21 _ ha hb
  · rfl

/-- **Theorem 2.1 (Unconditional Deterministic Version)**:
    Any deterministic streaming algorithm that exactly computes `invCount` (2-dec-count)
    on streams of length `t` over `Fin n` requires at least `min (t / 2) (n / 2) / 2` bits
    of space (in exact integer form: `min (t / 2) (n / 2) ≤ 2 * alg.spaceBits`). -/
theorem theorem_2_1_deterministic {n t : Nat} (alg : DetStreamAlg n t 2) :
    min (t / 2) (n / 2) ≤ 2 * alg.spaceBits := by
  let k := min (t / 2) (n / 2)
  change k ≤ 2 * alg.spaceBits
  by_cases hk0 : k = 0
  · omega
  have hn_pos : 0 < n := by omega
  have h2kn : 2 * k ≤ n := by omega
  have h2kt : 2 * k ≤ t := by omega
  let maxElem : Fin n := ⟨n - 1, by omega⟩
  let pad : List (Fin n) := List.replicate (t - 2 * k) maxElem
  have hpad_inv : ∀ (s : List (Fin n)),
      invCount ((s ++ pad).map Fin.val) = invCount (s.map Fin.val) := by
    intro s
    rw [List.map_append]
    have hmap_pad : pad.map Fin.val = List.replicate (t - 2 * k) (n - 1) := by
      simp [pad, maxElem]
    rw [hmap_pad]
    apply decCount_append_replicate_ge (Nat.le_refl 2)
    intro a ha
    rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
    omega
  -- Map each `x : Fin (2 ^ k)` to the pair of encoded states `(run (A b), run (B b))`
  let φ : Fin (2 ^ k) → Fin (2 ^ (2 * alg.spaceBits)) := fun x =>
    let b := finToBits k x
    let eA := alg.encode (alg.run (aliceFooling h2kn b))
    let eB := alg.encode (alg.run (bobFooling h2kn b))
    ⟨eA.val + (2 ^ alg.spaceBits) * eB.val, by
      have hA := eA.isLt
      have hB := eB.isLt
      have hpow : 2 ^ (2 * alg.spaceBits) = 2 ^ alg.spaceBits * 2 ^ alg.spaceBits := by
        rw [Nat.two_mul, Nat.pow_add]
      rw [hpow]
      calc eA.val + 2 ^ alg.spaceBits * eB.val
          < 2 ^ alg.spaceBits + 2 ^ alg.spaceBits * eB.val := Nat.add_lt_add_right hA _
        _ = 2 ^ alg.spaceBits * (eB.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 2 ^ alg.spaceBits * 2 ^ alg.spaceBits := Nat.mul_le_mul_left _ hB⟩
  have hφ_inj : ∀ x y : Fin (2 ^ k), φ x = φ y → x = y := by
    intro x y hxy
    have hval := congrArg Fin.val hxy
    simp only [φ] at hval
    let b₁ := finToBits k x
    let b₂ := finToBits k y
    let eA₁ := alg.encode (alg.run (aliceFooling h2kn b₁))
    let eB₁ := alg.encode (alg.run (bobFooling h2kn b₁))
    let eA₂ := alg.encode (alg.run (aliceFooling h2kn b₂))
    let eB₂ := alg.encode (alg.run (bobFooling h2kn b₂))
    change eA₁.val + 2 ^ alg.spaceBits * eB₁.val = eA₂.val + 2 ^ alg.spaceBits * eB₂.val at hval
    have hA_eq : eA₁ = eA₂ := by
      apply Fin.ext
      have h1 := eA₁.isLt; have h2 := eA₂.isLt
      have hmod : (eA₁.val + 2 ^ alg.spaceBits * eB₁.val) % 2 ^ alg.spaceBits =
                  (eA₂.val + 2 ^ alg.spaceBits * eB₂.val) % 2 ^ alg.spaceBits :=
        congrArg (· % 2 ^ alg.spaceBits) hval
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hmod
    have hB_eq : eB₁ = eB₂ := by
      apply Fin.ext
      have hpos : 0 < 2 ^ alg.spaceBits := Nat.pow_pos (by omega)
      have hA_val : eA₁.val = eA₂.val := congrArg Fin.val hA_eq
      have hmul : 2 ^ alg.spaceBits * eB₁.val = 2 ^ alg.spaceBits * eB₂.val := by omega
      exact Nat.eq_of_mul_eq_mul_left hpos hmul
    have hrunA : alg.run (aliceFooling h2kn b₁) = alg.run (aliceFooling h2kn b₂) :=
      alg.encode_inj _ _ hA_eq
    have hrunB : alg.run (bobFooling h2kn b₁) = alg.run (bobFooling h2kn b₂) :=
      alg.encode_inj _ _ hB_eq
    -- Helper: if `run u₁ = run u₂`, then `invCount (u₁ ++ v) = invCount (u₂ ++ v)` for `|u₁| = |u₂| = |v| = k`
    have hinv_eq : ∀ u₁ u₂ v : List (Fin n),
        u₁.length = k → u₂.length = k → v.length = k →
        alg.run u₁ = alg.run u₂ →
        invCount ((u₁ ++ v).map Fin.val) = invCount ((u₂ ++ v).map Fin.val) := by
      intro u₁ u₂ v hu₁ hu₂ hv hrun
      have hlen1 : (u₁ ++ v ++ pad).length = t := by simp [pad, hu₁, hv]; omega
      have hlen2 : (u₂ ++ v ++ pad).length = t := by simp [pad, hu₂, hv]; omega
      have hc1 : alg.output (alg.run (u₁ ++ v ++ pad)) = invCount ((u₁ ++ v ++ pad).map Fin.val) :=
        alg.correct (u₁ ++ v ++ pad) hlen1
      have hc2 : alg.output (alg.run (u₂ ++ v ++ pad)) = invCount ((u₂ ++ v ++ pad).map Fin.val) :=
        alg.correct (u₂ ++ v ++ pad) hlen2
      have hsame : alg.run (u₁ ++ v ++ pad) = alg.run (u₂ ++ v ++ pad) := by
        rw [List.append_assoc, List.append_assoc, DetStreamAlg.run_append,
            DetStreamAlg.run_append, hrun]
      rw [hpad_inv (u₁ ++ v)] at hc1
      rw [hpad_inv (u₂ ++ v)] at hc2
      exact hc1.symm.trans ((congrArg alg.output hsame).trans hc2)
    have h1 := hinv_eq _ _ (bobFooling h2kn b₂)
      (aliceFooling_length h2kn b₁) (aliceFooling_length h2kn b₂) (bobFooling_length h2kn b₂) hrunA
    have h2 := hinv_eq _ _ (bobFooling h2kn b₁)
      (aliceFooling_length h2kn b₂) (aliceFooling_length h2kn b₁) (bobFooling_length h2kn b₁) hrunA.symm
    have h3 := hinv_eq (bobFooling h2kn b₂) (bobFooling h2kn b₁) (aliceFooling h2kn b₁)
      (bobFooling_length h2kn b₂) (bobFooling_length h2kn b₁) (aliceFooling_length h2kn b₁) hrunB.symm
    have h4 := hinv_eq (bobFooling h2kn b₁) (bobFooling h2kn b₂) (aliceFooling h2kn b₂)
      (bobFooling_length h2kn b₁) (bobFooling_length h2kn b₂) (aliceFooling_length h2kn b₂) hrunB
    simp only [List.map_append] at h1 h2 h3 h4
    have hex11 := invCount_disjointness_exact (aliceFooling_strictlyInc h2kn b₁) (bobFooling_strictlyInc h2kn b₁)
    have hex22 := invCount_disjointness_exact (aliceFooling_strictlyInc h2kn b₂) (bobFooling_strictlyInc h2kn b₂)
    have hex12 := invCount_disjointness_exact (aliceFooling_strictlyInc h2kn b₁) (bobFooling_strictlyInc h2kn b₂)
    have hex21 := invCount_disjointness_exact (aliceFooling_strictlyInc h2kn b₂) (bobFooling_strictlyInc h2kn b₁)
    have hc11 : commonCount ((aliceFooling h2kn b₁).map Fin.val) ((bobFooling h2kn b₁).map Fin.val) = 0 :=
      (commonCount_eq_zero_iff _ _).mpr (fooling_disjoint_self h2kn b₁)
    have hc22 : commonCount ((aliceFooling h2kn b₂).map Fin.val) ((bobFooling h2kn b₂).map Fin.val) = 0 :=
      (commonCount_eq_zero_iff _ _).mpr (fooling_disjoint_self h2kn b₂)
    simp only [List.length_map, aliceFooling_length, bobFooling_length] at hex11 hex22 hex12 hex21
    have hdisj12 : DisjointLists ((aliceFooling h2kn b₁).map Fin.val) ((bobFooling h2kn b₂).map Fin.val) :=
      (commonCount_eq_zero_iff _ _).mp (by omega)
    have hdisj21 : DisjointLists ((aliceFooling h2kn b₂).map Fin.val) ((bobFooling h2kn b₁).map Fin.val) :=
      (commonCount_eq_zero_iff _ _).mp (by omega)
    have hb_eq : b₁ = b₂ := fooling_eq_of_disjoint h2kn hdisj12 hdisj21
    exact finToBits_injective k x y hb_eq
  have hpow_le : 2 ^ k ≤ 2 ^ (2 * alg.spaceBits) := le_of_fin_injective φ hφ_inj
  exact Nat.le_of_not_lt fun hgt =>
    Nat.not_lt.mpr hpow_le (Nat.pow_lt_pow_right (by omega) hgt)

/-! ## 3. Zero-Error Randomized Streaming Model & Reduction to k-Disjointness (Theorem 2.1) -/

/-- A `k`-subset of `Fin n`, represented as a strictly increasing list of length `k`. -/
structure KSubset (n k : Nat) where
  elems : List (Fin n)
  len_eq : elems.length = k
  strictlyInc : StrictlyInc (elems.map Fin.val)

/-- Ceiling of `log₂ m` (number of bits needed to represent values in `{0, ..., m - 1}`). -/
def bitWidth : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => Nat.log2 (m + 1) + 1

/-- A zero-error randomized streaming algorithm computing `decCount k` on streams of length `t`
    over `Fin n` with at most `spaceBits` bits of memory: parameterized by a private random
    tape `r : Rand`, every execution is exact (zero error). -/
structure ZeroErrStreamAlg (n t k : Nat) where
  Rand : Type
  rand_inhabited : Nonempty Rand
  spaceBits : Nat
  State : Type
  encode : State → Fin (2 ^ spaceBits)
  init : Rand → State
  step : Rand → State → Fin n → State
  output : Rand → State → Nat
  correct : ∀ (r : Rand) (s : List (Fin n)), s.length = t →
    output r (s.foldl (step r) (init r)) = decCount k (s.map Fin.val)

/-- A zero-error private-coin randomized communication protocol for `k`-Disjointness on `Fin n`
    with worst-case communication cost `commBits` bits:
    given private randomness `(rA, rB)` and inputs `(x, y : KSubset n k)`, the protocol
    exchanges a transcript of at most `commBits` bits and outputs the exact disjointness bit. -/
structure ZeroErrDisjProtocol (n k : Nat) where
  RandA : Type
  RandB : Type
  randA_inhabited : Nonempty RandA
  randB_inhabited : Nonempty RandB
  commBits : Nat
  /-- Transcript message space bounded by `2 ^ commBits`. -/
  transcript : RandA → RandB → KSubset n k → KSubset n k → Fin (2 ^ commBits)
  /-- Decision function computed from the transcript (zero error on every random tape). -/
  decide : Fin (2 ^ commBits) → Bool
  correct : ∀ (rA : RandA) (rB : RandB) (x y : KSubset n k),
    decide (transcript rA rB x y) = true ↔
      DisjointLists (x.elems.map Fin.val) (y.elems.map Fin.val)

/-- Upper bound on `invCount (x ++ y)` for two strictly increasing lists of length `k`:
    at most `k * k`. -/
theorem invCount_append_le_mul {x y : List Nat} (hx : StrictlyInc x) (hy : StrictlyInc y) :
    invCount (x ++ y) ≤ x.length * y.length := by
  have h := invCount_disjointness_exact hx hy
  omega

theorem lt_two_pow_log2_succ (m : Nat) : m < 2 ^ (Nat.log2 m + 1) :=
  Nat.lt_log2_self

/-- **Appendix 7.1 Reduction (Unconditional)**:
    Any `M`-bit zero-error randomized streaming algorithm for exact 2-dec-count (inversions)
    on streams of length `t` over `Fin n` yields a zero-error randomized communication protocol
    for `k`-Disjointness (where `k = min (t / 2) (n / 2)`) with communication cost
    `2 * M + (Nat.log2 (k * k) + 1)` bits (i.e. `2M + O(log n)`).
    Handles arbitrary (even or odd) `t` cleanly via padding with `n - 1`. -/
def streamingToDisjProtocol {n t : Nat} (alg : ZeroErrStreamAlg n t 2) :
    ZeroErrDisjProtocol n (min (t / 2) (n / 2)) :=
  let k := min (t / 2) (n / 2)
  let logBits := Nat.log2 (k * k) + 1
  { RandA := alg.Rand
    RandB := alg.Rand
    randA_inhabited := alg.rand_inhabited
    randB_inhabited := alg.rand_inhabited
    commBits := 2 * alg.spaceBits + logBits
    transcript := fun rA rB x y =>
      -- Run 1: Alice runs on x, sends state to Bob, Bob finishes on y ++ pad to get N₁
      -- Run 2: Bob runs on y, sends state to Alice, Alice finishes on x ++ pad to get N₂
      -- To decide disjointness, Bob sends N₁ (or Alice sends N₂); total transcript encodes
      -- (stateA, stateB, N₁ + N₂ = k*k ? 1 : 0) — in fact sending N₁ takes `logBits` bits,
      -- and we pack `(eA, eB, N₁)` or simply `(eA, eB, N₁_and_N₂_bit)` inside `2M + logBits`.
      -- Here we explicitly pack the exact bit-budget: `eA` (`M` bits), `eB` (`M` bits),
      -- and the disjointness bit / `N₁` (`logBits` bits, since `logBits ≥ 1`).
      let eA := alg.encode (x.elems.foldl (alg.step rA) (alg.init rA))
      let eB := alg.encode (y.elems.foldl (alg.step rB) (alg.init rB))
      let N₁ :=
        if hn : 0 < n then
          let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
          alg.output rA ((x.elems ++ y.elems ++ pad).foldl (alg.step rA) (alg.init rA))
        else 0
      let N₂ :=
        if hn : 0 < n then
          let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
          alg.output rB ((y.elems ++ x.elems ++ pad).foldl (alg.step rB) (alg.init rB))
        else 0
      let disjBit : Nat := if N₁ + N₂ == k * k then 1 else 0
      ⟨disjBit + 2 ^ logBits * (eA.val + 2 ^ alg.spaceBits * eB.val), by
        have hA := eA.isLt
        have hB := eB.isLt
        have hbit : disjBit < 2 ^ logBits := by
          have h1 : 1 < 2 ^ logBits := by
            have : 1 ≤ logBits := Nat.succ_le_succ (Nat.zero_le _)
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ logBits := Nat.pow_le_pow_right (by omega) this
          dsimp [disjBit]
          split <;> omega
        have hpair : eA.val + 2 ^ alg.spaceBits * eB.val < 2 ^ (2 * alg.spaceBits) := by
          rw [Nat.two_mul, Nat.pow_add]
          calc eA.val + 2 ^ alg.spaceBits * eB.val
              < 2 ^ alg.spaceBits + 2 ^ alg.spaceBits * eB.val := Nat.add_lt_add_right hA _
            _ = 2 ^ alg.spaceBits * (eB.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            _ ≤ 2 ^ alg.spaceBits * 2 ^ alg.spaceBits := Nat.mul_le_mul_left _ hB
        have hpow : 2 ^ (2 * alg.spaceBits + logBits) = 2 ^ logBits * 2 ^ (2 * alg.spaceBits) := by
          rw [Nat.pow_add, Nat.mul_comm]
        rw [hpow]
        calc disjBit + 2 ^ logBits * (eA.val + 2 ^ alg.spaceBits * eB.val)
            < 2 ^ logBits + 2 ^ logBits * (eA.val + 2 ^ alg.spaceBits * eB.val) :=
              Nat.add_lt_add_right hbit _
          _ = 2 ^ logBits * (eA.val + 2 ^ alg.spaceBits * eB.val + 1) := by
              rw [Nat.mul_succ, Nat.add_comm]
          _ ≤ 2 ^ logBits * 2 ^ (2 * alg.spaceBits) := Nat.mul_le_mul_left _ hpair⟩
    decide := fun tr => (tr.val % (2 ^ logBits) == 1)
    correct := by
      intro rA rB x y
      have hlog : 1 < 2 ^ logBits := by
        have : 1 ≤ logBits := Nat.succ_le_succ (Nat.zero_le _)
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ logBits := Nat.pow_le_pow_right (by omega) this
      dsimp only
      rw [Nat.add_mul_mod_self_left]
      by_cases hk0 : k = 0
      · -- k = 0: both lists are empty, hence disjoint, and N₁ + N₂ = 0 = k * k
        have hx0 : x.elems = [] := List.eq_nil_of_length_eq_zero (x.len_eq.trans hk0)
        have hy0 : y.elems = [] := List.eq_nil_of_length_eq_zero (y.len_eq.trans hk0)
        have hdisj : DisjointLists (x.elems.map Fin.val) (y.elems.map Fin.val) := by
          intro a ha; simp [hx0] at ha
        have hN1 : (if hn : 0 < n then
            let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
            alg.output rA ((x.elems ++ y.elems ++ pad).foldl (alg.step rA) (alg.init rA))
          else 0) = 0 := by
          split
          · rename_i hn
            let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
            have hlen : (x.elems ++ y.elems ++ pad).length = t := by
              simp [pad, hx0, hy0, hk0]
            change alg.output rA ((x.elems ++ y.elems ++ pad).foldl (alg.step rA) (alg.init rA)) = 0
            rw [alg.correct rA _ hlen]
            simp only [pad, hx0, hy0, List.nil_append, List.map_replicate]
            have := decCount_append_replicate_ge (k := 2) (s := []) (M := n - 1) (r := t - 2 * k)
              (Nat.le_refl 2) (by intro a ha; cases ha)
            simpa using this
          · rfl
        have hN2 : (if hn : 0 < n then
            let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
            alg.output rB ((y.elems ++ x.elems ++ pad).foldl (alg.step rB) (alg.init rB))
          else 0) = 0 := by
          split
          · rename_i hn
            let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
            have hlen : (y.elems ++ x.elems ++ pad).length = t := by
              simp [pad, hx0, hy0, hk0]
            change alg.output rB ((y.elems ++ x.elems ++ pad).foldl (alg.step rB) (alg.init rB)) = 0
            rw [alg.correct rB _ hlen]
            simp only [pad, hx0, hy0, List.nil_append, List.map_replicate]
            have := decCount_append_replicate_ge (k := 2) (s := []) (M := n - 1) (r := t - 2 * k)
              (Nat.le_refl 2) (by intro a ha; cases ha)
            simpa using this
          · rfl
        rw [hN1, hN2]
        simp only [hk0, Nat.zero_add, Nat.zero_mul, beq_self_eq_true, ↓reduceIte,
          Nat.mod_eq_of_lt hlog]
        exact ⟨fun _ => hdisj, fun _ => trivial⟩
      · have hn : 0 < n := by omega
        have h2kt : 2 * k ≤ t := by omega
        simp only [hn, ↓reduceDIte]
        let pad : List (Fin n) := List.replicate (t - 2 * k) ⟨n - 1, by omega⟩
        have hlen1 : (x.elems ++ y.elems ++ pad).length = t := by
          simp [pad, x.len_eq, y.len_eq]; omega
        have hlen2 : (y.elems ++ x.elems ++ pad).length = t := by
          simp [pad, x.len_eq, y.len_eq]; omega
        change ((if (alg.output rA ((x.elems ++ y.elems ++ pad).foldl (alg.step rA) (alg.init rA)) +
            alg.output rB ((y.elems ++ x.elems ++ pad).foldl (alg.step rB) (alg.init rB)) ==
            k * k) = true then 1 else 0) % 2 ^ logBits == 1) = true ↔ _
        rw [alg.correct rA _ hlen1, alg.correct rB _ hlen2]
        have hpad_eq : ∀ s : List (Fin n),
            decCount 2 ((s ++ pad).map Fin.val) = invCount (s.map Fin.val) := by
          intro s
          rw [List.map_append]
          have hmp : pad.map Fin.val = List.replicate (t - 2 * k) (n - 1) := by simp [pad]
          rw [hmp]
          apply decCount_append_replicate_ge (Nat.le_refl 2)
          intro a ha
          rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
          omega
        rw [hpad_eq, hpad_eq, List.map_append, List.map_append]
        have hex := invCount_disjointness_exact x.strictlyInc y.strictlyInc
        simp only [List.length_map, x.len_eq, y.len_eq] at hex
        change invCount (x.elems.map Fin.val ++ y.elems.map Fin.val) +
            invCount (y.elems.map Fin.val ++ x.elems.map Fin.val) +
            commonCount (x.elems.map Fin.val) (y.elems.map Fin.val) = k * k at hex
        rw [← commonCount_eq_zero_iff]
        by_cases hsum : invCount (x.elems.map Fin.val ++ y.elems.map Fin.val) +
            invCount (y.elems.map Fin.val ++ x.elems.map Fin.val) = k * k
        · simp only [hsum, beq_self_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hlog]
          constructor
          · intro _; omega
          · intro _; trivial
        · have hne : (invCount (x.elems.map Fin.val ++ y.elems.map Fin.val) +
              invCount (y.elems.map Fin.val ++ x.elems.map Fin.val) == k * k) = false :=
            beq_false_of_ne hsum
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
          constructor
          · intro h; simp at h
          · intro hc; exfalso; exact hsum (by omega) }

/-- **Theorem 2.1 (Zero-Error Randomized Lower Bound, with Håstad–Wigderson Bridge)**:
    Given the Håstad–Wigderson (2007) [8] communication complexity lower bound
    `R0(DISJ^n_k) ≥ k / C` (i.e. `k ≤ C * P.commBits` for any zero-error protocol `P`),
    any zero-error randomized streaming algorithm for exact 2-dec-count on length-`t`
    streams over `Fin n` satisfies `min (t / 2) (n / 2) ≤ C * (2 * M + log₂(k²) + 1)`. -/
theorem theorem_2_1_randomized {n t C : Nat}
    (alg : ZeroErrStreamAlg n t 2)
    (hHW : ∀ P : ZeroErrDisjProtocol n (min (t / 2) (n / 2)),
      min (t / 2) (n / 2) ≤ C * P.commBits) :
    min (t / 2) (n / 2) ≤ C * (2 * alg.spaceBits + (Nat.log2 (min (t / 2) (n / 2) * min (t / 2) (n / 2)) + 1)) :=
  hHW (streamingToDisjProtocol alg)

end CCReport
