/-!
# Core Definitions for "Counting monotonic subsequences in a data stream"

Defines:
- `decCount k S`: number of strictly decreasing subsequences of length `k` in a stream `S : List Nat`.
- `invCount S`: number of inversions (`decCount 2 S`).
- `dec3Count S`: number of length-3 decreasing subsequences (`decCount 3 S`).
- `Perm n`: permutations of `Fin n`, along with `kendallTau`, `footrule`, and `k3Count`.
- Fundamental stream identities: appending large elements (adds 0 inversions / k-dec),
  appending small elements (Pascal-style recurrence), and concatenation of streams.
-/

namespace CCReport

/-! ## 1. Monotonically Decreasing Subsequences in a Stream -/

/-- Number of strictly decreasing subsequences of length `k` in a stream `S`.
    Base cases: `decCount 0 S = 1` (the empty subsequence), `decCount (k+1) [] = 0`.
    Step: a length-(k+1) decreasing subsequence of `a :: S` either omits `a`
    or starts with `a` followed by a length-k decreasing subsequence of elements `< a` in `S`. -/
def decCount : Nat → List Nat → Nat
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, a :: s => decCount (k + 1) s + decCount k (s.filter (· < a))

/-- Number of inversions (2-dec-count) in a stream. -/
abbrev invCount (s : List Nat) : Nat := decCount 2 s

/-- Number of length-3 decreasing subsequences (3-dec-count) in a stream. -/
abbrev dec3Count (s : List Nat) : Nat := decCount 3 s

@[simp] theorem decCount_zero (s : List Nat) : decCount 0 s = 1 := by
  simp [decCount]

@[simp] theorem decCount_succ_nil (k : Nat) : decCount (k + 1) [] = 0 := by
  simp [decCount]

theorem decCount_one (s : List Nat) : decCount 1 s = s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp [decCount, ih]

theorem decCount_two_cons (a : Nat) (s : List Nat) :
    invCount (a :: s) = invCount s + (s.filter (· < a)).length := by
  simp [invCount, decCount, decCount_one]

/-- Strictly increasing list predicate. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictlyInc (b :: t)

theorem strictlyInc_head_lt {a : Nat} {s : List Nat} (h : StrictlyInc (a :: s)) :
    ∀ x ∈ s, a < x := by
  induction s generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    rcases h with ⟨hab, hbt⟩
    intro x hx
    cases hx with
    | head => exact hab
    | tail _ hxt => exact Nat.lt_trans hab (ih hbt x hxt)

theorem strictlyInc_tail {a : Nat} {s : List Nat} (h : StrictlyInc (a :: s)) :
    StrictlyInc s := by
  cases s with
  | nil => trivial
  | cons b t => exact h.2

theorem filter_lt_eq_nil_of_forall_le {s : List Nat} {a : Nat} (h : ∀ x ∈ s, a ≤ x) :
    s.filter (· < a) = [] := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    have hb : a ≤ b := h b (List.Mem.head _)
    have hlt : ¬ (b < a) := Nat.not_lt.mpr hb
    simp [List.filter, hlt, ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem decCount_of_strictlyInc {k : Nat} {s : List Nat} (hk : 2 ≤ k) (hs : StrictlyInc s) :
    decCount k s = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction s with
  | nil => simp
  | cons a t ih =>
    have hlt : ∀ x ∈ t, a < x := strictlyInc_head_lt hs
    have hfilt : t.filter (· < a) = [] :=
      filter_lt_eq_nil_of_forall_le (fun x hx => Nat.le_of_lt (hlt x hx))
    simp [decCount, hfilt, ih (strictlyInc_tail hs)]

theorem invCount_of_strictlyInc {s : List Nat} (hs : StrictlyInc s) : invCount s = 0 :=
  decCount_of_strictlyInc (Nat.le_refl 2) hs

/-- Appending an element `x` that is `≥` every element in `s` does not change `decCount k` for `k ≥ 2`. -/
theorem decCount_append_ge {k : Nat} {s : List Nat} {x : Nat}
    (hk : 2 ≤ k) (hx : ∀ a ∈ s, a ≤ x) :
    decCount k (s ++ [x]) = decCount k s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction s with
  | nil => simp only [List.nil_append, decCount, List.filter_nil, decCount_succ_nil, Nat.add_zero]
  | cons a t ih =>
    have hax : a ≤ x := hx a (List.Mem.head _)
    have hnot : ¬ (x < a) := Nat.not_lt.mpr hax
    have hfilt : (t ++ [x]).filter (· < a) = t.filter (· < a) := by
      simp [List.filter_append, hnot]
    simp [decCount, hfilt, ih (fun b hb => hx b (List.Mem.tail _ hb))]

/-- Padding a stream on the right with `r` copies of an element `M` that is `≥` all elements
    preserves `decCount k` for all `k ≥ 2`. -/
theorem decCount_append_replicate_ge {k : Nat} {s : List Nat} {M r : Nat}
    (hk : 2 ≤ k) (hM : ∀ a ∈ s, a ≤ M) :
    decCount k (s ++ List.replicate r M) = decCount k s := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrep : List.replicate (r + 1) M = List.replicate r M ++ [M] :=
      List.replicate_succ'
    rw [hrep, ← List.append_assoc]
    rw [decCount_append_ge hk]
    · exact ih
    · intro a ha
      rw [List.mem_append] at ha
      cases ha with
      | inl hs => exact hM a hs
      | inr hr =>
        have : a = M := List.eq_of_mem_replicate hr
        omega

/-- Appending an element `x` strictly smaller than every element in `s` satisfies the
    Pascal recurrence `decCount (k + 1) (s ++ [x]) = decCount (k + 1) s + decCount k s`. -/
theorem decCount_append_lt : ∀ (k : Nat) (s : List Nat) (x : Nat),
    (∀ a ∈ s, x < a) →
    decCount (k + 1) (s ++ [x]) = decCount (k + 1) s + decCount k s
  | 0, s, x, _ => by
    simp [decCount_one, decCount_zero]
  | k + 1, [], x, _ => by
    simp [decCount]
  | k + 1, a :: t, x, hx => by
    have hxa : x < a := hx a (List.Mem.head _)
    have hxt : ∀ b ∈ t, x < b := fun b hb => hx b (List.Mem.tail _ hb)
    have hfilt : (t ++ [x]).filter (· < a) = t.filter (· < a) ++ [x] := by
      simp [List.filter_append, hxa]
    have ih1 := decCount_append_lt (k + 1) t x hxt
    have ih2 := decCount_append_lt k (t.filter (· < a)) x (fun b hb =>
      hxt b (List.mem_filter.mp hb).1)
    simp only [List.cons_append, decCount, hfilt, ih1, ih2]
    omega

/-- Shifting every element of a stream by `+ d` preserves `decCount k`. -/
theorem filter_lt_map_add (d a : Nat) (t : List Nat) :
    (t.map (· + d)).filter (· < a + d) = (t.filter (· < a)).map (· + d) := by
  induction t with
  | nil => rfl
  | cons b u ihu =>
    simp only [List.map, List.filter]
    by_cases hba : b < a
    · have hbad : b + d < a + d := Nat.add_lt_add_right hba d
      simp [hba, hbad, ihu]
    · have hbad : ¬ (b + d < a + d) := fun h => hba (Nat.lt_of_add_lt_add_right h)
      simp [hba, hbad, ihu]

theorem decCount_map_add (k d : Nat) (s : List Nat) :
    decCount k (s.map (· + d)) = decCount k s := by
  induction k generalizing s with
  | zero => simp
  | succ k ihk =>
    induction s with
    | nil => simp
    | cons a t iht =>
      simp only [List.map, decCount, filter_lt_map_add, iht, ihk]

/-- Concatenation formula for `invCount`: inversions in `x ++ y` equal inversions in `x`
    plus inversions in `y` plus cross-inversions `{(a, b) ∈ x × y : b < a}`. -/
def crossInv (x y : List Nat) : Nat :=
  (x.map (fun a => (y.filter (· < a)).length)).sum

theorem invCount_append (x y : List Nat) :
    invCount (x ++ y) = invCount x + invCount y + crossInv x y := by
  induction x with
  | nil => simp [invCount, crossInv]
  | cons a t ih =>
    simp only [List.cons_append, decCount_two_cons, List.filter_append, List.length_append,
      crossInv, List.map, List.sum_cons, ih]
    omega

/-! ## 2. Permutations of `Fin n` and Metrics -/

/-- A permutation of `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

instance : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

/-- Identity permutation. -/
def id (n : Nat) : Perm n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse permutation. -/
def symm (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Composition of permutations `(σ.comp τ) i = σ (τ i)`. -/
def comp (σ τ : Perm n) : Perm n where
  toFun i := σ (τ i)
  invFun i := τ.invFun (σ.invFun i)
  left_inv i := by simp [σ.left_inv, τ.left_inv]
  right_inv i := by simp [σ.right_inv, τ.right_inv]

theorem injective (σ : Perm n) {i j : Fin n} (h : σ i = σ j) : i = j := by
  have := congrArg σ.invFun h
  simpa [σ.left_inv] using this

theorem eq_iff {σ τ : Perm n} : σ = τ ↔ ∀ i, σ i = τ i := by
  constructor
  · intro h i; rw [h]
  · intro h
    cases σ with | mk f fi hl hr =>
    cases τ with | mk g gi gl gr =>
    have hfg : f = g := funext h
    subst hfg
    have hfi : fi = gi := funext fun y => by
      have : f (fi y) = f (gi y) := by rw [hr y, gr y]
      have h1 := congrArg fi this
      simpa [hl] using h1
    subst hfi
    rfl

end Perm

/-- Absolute difference of two natural numbers. -/
def natDist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist; split <;> split <;> omega

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  simp [natDist]

theorem natDist_eq_zero {a b : Nat} : natDist a b = 0 ↔ a = b := by
  unfold natDist; split <;> omega

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; split <;> split <;> split <;> omega

/-- List of all elements of `Fin n` in increasing order `[0, 1, ..., n-1]`. -/
def finList (n : Nat) : List (Fin n) := List.finRange n

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  unfold finList
  have h : i = (List.finRange n)[i.val]'(by simp [i.isLt]) := by
    simp
  rw [h]
  exact List.getElem_mem _

theorem length_finList (n : Nat) : (finList n).length = n := List.length_finRange

/-- Count elements of `Fin n` satisfying a decidable predicate. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  ((finList n).filter p).length

/-- Sum a `Nat`-valued function over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  ((finList n).map f).sum

/-- Kendall-Tau distance between two permutations `σ` and `τ`:
    number of pairs `(u, v)` with `σ u < σ v` and `τ u > τ v`. -/
def kendallTau (σ τ : Perm n) : Nat :=
  sumFin n fun u => countFin n fun v => decide ((σ u).val < (σ v).val ∧ (τ v).val < (τ u).val)

/-- Number of inversions of a permutation `σ` with respect to the identity:
    pairs `(u, v)` with `u < v` and `σ u > σ v`. -/
def permInversions (σ : Perm n) : Nat :=
  sumFin n fun u => countFin n fun v => decide (u.val < v.val ∧ (σ v).val < (σ u).val)

/-- Spearman's footrule distance between two permutations `σ` and `τ`:
    `F(σ, τ) = ∑ u, |σ(u) - τ(u)|`. -/
def footrule (σ τ : Perm n) : Nat :=
  sumFin n fun u => natDist (σ u).val (τ u).val

/-- Spearman's footrule of `σ` with respect to the identity: `F(σ, I) = ∑ u, |σ(u) - u|`. -/
def permFootrule (σ : Perm n) : Nat :=
  footrule σ (Perm.id n)

/-- Number of 3-decreasing subsequences of `σ` with respect to `τ`:
    `K_3(σ, τ) = |{(i, j, k) : σ(i) > σ(j) > σ(k) ∧ τ(i) < τ(j) < τ(k)}|`. -/
def k3Count (σ τ : Perm n) : Nat :=
  sumFin n fun i => sumFin n fun j => countFin n fun k =>
    decide ((σ j).val < (σ i).val ∧ (σ k).val < (σ j).val ∧
            (τ i).val < (τ j).val ∧ (τ j).val < (τ k).val)

/-- Number of 3-decreasing subsequences of `σ` with respect to the identity. -/
def permK3 (σ : Perm n) : Nat :=
  k3Count σ (Perm.id n)

/-! ## 3. Basic Helper Lemmas for `sumFin` and `countFin` -/

theorem list_eq_zero_of_sum_eq_zero {l : List Nat} (h : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [List.sum_cons] at h
    intro x hx
    cases hx with
    | head => omega
    | tail _ hxt => exact ih (by omega) x hxt

theorem list_sum_replicate (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    sumFin n f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  unfold sumFin
  constructor
  · intro h i
    have hmem : f i ∈ (finList n).map f := List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
    exact list_eq_zero_of_sum_eq_zero h (f i) hmem
  · intro h
    have : (finList n).map f = List.replicate (finList n).length 0 := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp [h]
    rw [this, list_sum_replicate]
    simp

theorem countFin_eq_zero_iff {n : Nat} {p : Fin n → Bool} :
    countFin n p = 0 ↔ ∀ i : Fin n, p i = false := by
  unfold countFin
  constructor
  · intro h i
    cases hp : p i
    · rfl
    · have hmem : i ∈ (finList n).filter p := List.mem_filter.mpr ⟨mem_finList i, hp⟩
      have hpos : 0 < ((finList n).filter p).length := List.length_pos_of_mem hmem
      omega
  · intro h
    have : (finList n).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _
      simp [h i]
    simp [this]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  unfold sumFin
  congr 1
  exact List.map_congr_left (fun i _ => h i)

theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  unfold countFin
  congr 1
  exact List.filter_congr (fun i _ => h i)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  unfold sumFin
  induction (finList n) with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map, List.sum_cons, ih]
    omega

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  unfold sumFin
  induction (finList n) with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map, List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem countFin_le_countFin {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) :
    countFin n p ≤ countFin n q := by
  unfold countFin
  induction (finList n) with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.filter]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq : q a = true := h a hp
      simp [hq]
      omega

theorem countFin_le_n {n : Nat} (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  calc ((finList n).filter p).length ≤ (finList n).length := List.length_filter_le _ _
    _ = n := length_finList n

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  have : (finList n).map (fun _ => c) = List.replicate n c := by
    apply List.ext_getElem
    · simp [length_finList]
    · intro i h1 h2; simp
  rw [this, list_sum_replicate]

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  unfold sumFin
  induction (finList n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.map, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun i => (l2.map (fun j => f i j)).sum)).sum =
    (l2.map (fun j => (l1.map (fun i => f i j)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons b u ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, list_sum_map_add]

theorem sumFin_swap {n : Nat} (f : Fin n → Fin n → Nat) :
    sumFin n (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin n (fun i => f i j)) :=
  list_sum_swap (finList n) (finList n) f

theorem countFin_eq_sumFin {n : Nat} (p : Fin n → Bool) :
    countFin n p = sumFin n (fun i => if p i then 1 else 0) := by
  unfold countFin sumFin
  induction (finList n) with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter, List.map, List.sum_cons]
    cases p a <;> simp [ih] <;> omega

theorem countFin_disjoint_union {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true)) :
    countFin n (fun i => p i || q i) = countFin n p + countFin n q := by
  rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
  apply sumFin_congr
  intro i
  cases hp : p i <;> cases hq : q i
  · rfl
  · rfl
  · rfl
  · exact False.elim (hdisj i ⟨hp, hq⟩)

theorem list_perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_perm_of_nodup_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons b u =>
      have : b ∈ ([] : List α) := (hmem b).mpr (List.Mem.head _)
      cases this
  | cons a t ih =>
    have ha2 : a ∈ l2 := (hmem a).mp (List.Mem.head _)
    have hnodup_t : t.Nodup := (List.nodup_cons.mp h1).2
    have hanot : a ∉ t := (List.nodup_cons.mp h1).1
    have hperm2 : l2.Perm (a :: l2.erase a) := List.perm_cons_erase ha2
    have hnodup_e : (l2.erase a).Nodup := h2.erase a
    have hmem_e : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => hanot (h ▸ hxt)
        have hxl2 : x ∈ l2 := (hmem x).mp (List.Mem.tail _ hxt)
        exact (List.mem_erase_of_ne hne).mpr hxl2
      · intro hxe
        have hxl2 : x ∈ l2 := List.mem_of_mem_erase hxe
        have hne : x ≠ a := by
          intro h
          have : a ∉ l2.erase a := (List.nodup_cons.mp (hperm2.nodup_iff.mp h2)).1
          exact this (h ▸ hxe)
        have hxat : x ∈ a :: t := (hmem x).mpr hxl2
        cases hxat with
        | head => exact absurd rfl hne
        | tail _ hxt => exact hxt
    exact (List.Perm.cons a (ih hnodup_t hnodup_e hmem_e)).trans hperm2.symm

theorem list_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  unfold finList
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      rcases List.mem_map.mp h with ⟨i, _, hi⟩
      exact Fin.succ_ne_zero i hi
    · exact list_nodup_map (fun _ _ h => Fin.succ_inj.mp h) ih

/-- Reindexing a `sumFin` along a permutation `σ`. -/
theorem sumFin_perm {n : Nat} (σ : Perm n) (f : Fin n → Nat) :
    sumFin n (fun i => f (σ i)) = sumFin n f := by
  unfold sumFin
  have hperm : ((finList n).map σ.toFun).Perm (finList n) := by
    apply list_perm_of_nodup_iff
    · exact list_nodup_map (fun _ _ h => σ.injective h) (nodup_finList n)
    · exact nodup_finList n
    · intro y
      constructor
      · intro _; exact mem_finList y
      · intro _; exact List.mem_map.mpr ⟨σ.invFun y, mem_finList _, σ.right_inv y⟩
  have hmap : ((finList n).map (fun i => f (σ i))) = ((finList n).map σ.toFun).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact list_perm_sum_eq (hperm.map f)

theorem countFin_perm {n : Nat} (σ : Perm n) (p : Fin n → Bool) :
    countFin n (fun i => p (σ i)) = countFin n p := by
  rw [countFin_eq_sumFin, countFin_eq_sumFin]
  exact sumFin_perm σ (fun i => if p i then 1 else 0)

/-- `kendallTau` is right-invariant under composition with a permutation. -/
theorem kendallTau_comp_right (σ τ ρ : Perm n) :
    kendallTau (σ.comp ρ) (τ.comp ρ) = kendallTau σ τ := by
  unfold kendallTau
  calc sumFin n (fun u => countFin n (fun v =>
          decide ((σ (ρ u)).val < (σ (ρ v)).val ∧ (τ (ρ v)).val < (τ (ρ u)).val)))
      = sumFin n (fun u => countFin n (fun v =>
          decide ((σ (ρ u)).val < (σ v).val ∧ (τ v).val < (τ (ρ u)).val))) := by
        apply sumFin_congr; intro u
        exact countFin_perm ρ (fun v => decide ((σ (ρ u)).val < (σ v).val ∧ (τ v).val < (τ (ρ u)).val))
    _ = sumFin n (fun u => countFin n (fun v =>
          decide ((σ u).val < (σ v).val ∧ (τ v).val < (τ u).val))) := by
        exact sumFin_perm ρ (fun u => countFin n (fun v =>
          decide ((σ u).val < (σ v).val ∧ (τ v).val < (τ u).val)))

/-- `footrule` is right-invariant under composition with a permutation. -/
theorem footrule_comp_right (σ τ ρ : Perm n) :
    footrule (σ.comp ρ) (τ.comp ρ) = footrule σ τ := by
  unfold footrule
  exact sumFin_perm ρ (fun u => natDist (σ u).val (τ u).val)

/-- `kendallTau σ (Perm.id n)` equals `permInversions σ.symm` (and equals `permInversions σ`!). -/
theorem kendallTau_symm (σ τ : Perm n) : kendallTau σ τ = kendallTau τ σ := by
  unfold kendallTau
  simp only [countFin_eq_sumFin]
  rw [sumFin_swap]
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  by_cases h : (σ v).val < (σ u).val ∧ (τ u).val < (τ v).val
  · simp [h]
  · have h' : ¬ ((τ u).val < (τ v).val ∧ (σ v).val < (σ u).val) := fun ⟨a, b⟩ => h ⟨b, a⟩
    simp [h, h']

theorem kendallTau_id_left (σ : Perm n) : kendallTau (Perm.id n) σ = permInversions σ := by
  rfl

theorem kendallTau_id_right (σ : Perm n) : kendallTau σ (Perm.id n) = permInversions σ := by
  rw [kendallTau_symm, kendallTau_id_left]

end CCReport
