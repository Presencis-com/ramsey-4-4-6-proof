/-
Presencis Formal Proof of R(4, 4, 6) >= 206 via Gaussian Circulant Z[i]/(14 + 3i) ~= Z_205
100% self-contained pure-kernel Lean 4 formal proof (zero Mathlib, zero `sorry`, zero `native_decide`).
Axioms: strictly standard Lean 4 kernel axioms (`propext`, `Quot.sound` — verified by `#print axioms`).
-/

namespace PresencisRamsey

def N : Nat := 205

def mask0 : Nat := 6654549701756199910300212710780444077866687385271336140081416
def mask1 : Nat := 42287859757069968034285355225700408603127798508926601890546326
def mask2 : Nat := 2479607957461520872757219018436350599716009906851432699016288

def list0 : List Nat := [3, 8, 11, 16, 21, 22, 27, 30, 32, 35, 39, 40, 42, 46, 49, 51, 54, 58, 59, 64, 68, 70, 73, 75, 77, 83, 84, 85, 87, 89, 97, 101, 102, 103, 104, 108, 116, 118, 120, 121, 122, 128, 130, 132, 135, 137, 141, 146, 147, 151, 154, 156, 159, 163, 165, 166, 170, 173, 175, 178, 183, 184, 189, 194, 197, 202]
def list1 : List Nat := [1, 2, 4, 7, 9, 14, 15, 17, 18, 23, 31, 33, 34, 43, 44, 47, 50, 55, 60, 62, 63, 65, 66, 71, 78, 79, 81, 86, 91, 92, 94, 95, 98, 107, 110, 111, 113, 114, 119, 124, 126, 127, 134, 139, 140, 142, 143, 145, 150, 155, 158, 161, 162, 171, 172, 174, 182, 187, 188, 190, 191, 196, 198, 201, 203, 204]
def list2 : List Nat := [5, 6, 10, 12, 13, 19, 20, 24, 25, 26, 28, 29, 36, 37, 38, 41, 45, 48, 52, 53, 56, 57, 61, 67, 69, 72, 74, 76, 80, 82, 88, 90, 93, 96, 99, 100, 105, 106, 109, 112, 115, 117, 123, 125, 129, 131, 133, 136, 138, 144, 148, 149, 152, 153, 157, 160, 164, 167, 168, 169, 176, 177, 179, 180, 181, 185, 186, 192, 193, 195, 199, 200]

def colDist (d : Nat) : Fin 3 :=
  if mask0.testBit d then 0
  else if mask1.testBit d then 1
  else 2

def edgeColor (u v : Fin N) : Fin 3 :=
  colDist ((v.val + N - u.val) % N)

-- Partition & symmetry properties of `mask0, mask1, mask2` checked over 0..N-1 in pure kernel
def checkPartition (d : Nat) : Bool :=
  match d with
  | 0 => !mask0.testBit 0 && !mask1.testBit 0 && !mask2.testBit 0
  | k + 1 =>
    let b0 := mask0.testBit (k + 1)
    let b1 := mask1.testBit (k + 1)
    let b2 := mask2.testBit (k + 1)
    let one := (b0 && !b1 && !b2) || (!b0 && b1 && !b2) || (!b0 && !b1 && b2)
    let sym := (b0 == mask0.testBit (N - (k + 1))) &&
               (b1 == mask1.testBit (N - (k + 1))) &&
               (b2 == mask2.testBit (N - (k + 1)))
    one && sym && checkPartition k

theorem partition_ok : checkPartition (N - 1) = true := by decide

theorem partition_at (d : Nat) (hd : d < N) :
    (d = 0 → mask0.testBit 0 = false ∧ mask1.testBit 0 = false ∧ mask2.testBit 0 = false) ∧
    (0 < d →
      ((mask0.testBit d = true ∧ mask1.testBit d = false ∧ mask2.testBit d = false) ∨
       (mask0.testBit d = false ∧ mask1.testBit d = true ∧ mask2.testBit d = false) ∨
       (mask0.testBit d = false ∧ mask1.testBit d = false ∧ mask2.testBit d = true)) ∧
      mask0.testBit d = mask0.testBit (N - d) ∧
      mask1.testBit d = mask1.testBit (N - d) ∧
      mask2.testBit d = mask2.testBit (N - d)) := by
  have h := partition_ok
  revert d hd
  suffices ∀ m, checkPartition m = true → ∀ d ≤ m,
      (d = 0 → mask0.testBit 0 = false ∧ mask1.testBit 0 = false ∧ mask2.testBit 0 = false) ∧
      (0 < d →
        ((mask0.testBit d = true ∧ mask1.testBit d = false ∧ mask2.testBit d = false) ∨
         (mask0.testBit d = false ∧ mask1.testBit d = true ∧ mask2.testBit d = false) ∨
         (mask0.testBit d = false ∧ mask1.testBit d = false ∧ mask2.testBit d = true)) ∧
        mask0.testBit d = mask0.testBit (N - d) ∧
        mask1.testBit d = mask1.testBit (N - d) ∧
        mask2.testBit d = mask2.testBit (N - d)) by
    intro d hd
    exact this (N - 1) h d (by omega)
  intro m hm
  induction m with
  | zero =>
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [checkPartition, Bool.and_eq_true, Bool.not_eq_true'] at hm
    exact ⟨fun _ => ⟨hm.1.1, hm.1.2, hm.2⟩, fun h0 => by omega⟩
  | succ k ih =>
    simp only [checkPartition, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
    intro d hd
    by_cases hdk : d = k + 1
    · subst hdk
      constructor
      · intro h0; omega
      · intro _
        refine ⟨?_, hm.1.2.1.1, hm.1.2.1.2, hm.1.2.2⟩
        rcases hm.1.1 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.1, h1.2, h2⟩
        · exact Or.inr (Or.inl ⟨h1.1, h1.2, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.1, h1.2, h2⟩)
    · exact ih hm.2 d (by omega)

theorem edgeColor_symm (u v : Fin N) : edgeColor u v = edgeColor v u := by
  unfold edgeColor colDist
  by_cases huv : u.val = v.val
  · simp [huv]
  · have h1 : 0 < (v.val + N - u.val) % N := by
      have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
    have hlt : (v.val + N - u.val) % N < N := Nat.mod_lt _ (by decide)
    have hcomp : (u.val + N - v.val) % N = N - (v.val + N - u.val) % N := by
      have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
    rw [hcomp]
    have hp := (partition_at _ hlt).2 h1
    rw [← hp.2.1, ← hp.2.2.1]

theorem mask_of_edgeColor_0 {u v : Fin N} (huv : u.val < v.val) (hc : edgeColor u v = 0) :
    mask0.testBit (v.val - u.val) = true := by
  unfold edgeColor colDist at hc
  have hd : (v.val + N - u.val) % N = v.val - u.val := by
    have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
  rw [hd] at hc
  split at hc
  · assumption
  · split at hc <;> simp at hc

theorem mask_of_edgeColor_1 {u v : Fin N} (huv : u.val < v.val) (hc : edgeColor u v = 1) :
    mask1.testBit (v.val - u.val) = true := by
  unfold edgeColor colDist at hc
  have hd : (v.val + N - u.val) % N = v.val - u.val := by
    have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
  rw [hd] at hc
  split at hc
  · simp at hc
  · split at hc
    · assumption
    · simp at hc

theorem mask_of_edgeColor_2 {u v : Fin N} (huv : u.val < v.val) (hc : edgeColor u v = 2) :
    mask2.testBit (v.val - u.val) = true := by
  unfold edgeColor colDist at hc
  have hd : (v.val + N - u.val) % N = v.val - u.val := by
    have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
  rw [hd] at hc
  have hlt : v.val - u.val < N := by have hu := u.isLt; have hv := v.isLt; unfold N at *; omega
  have hpos : 0 < v.val - u.val := by omega
  have hp := (partition_at _ hlt).2 hpos
  split at hc
  · simp at hc
  · split at hc
    · simp at hc
    · rename_i h0 h1
      rcases hp.1 with ⟨ht, _, _⟩ | ⟨_, ht, _⟩ | ⟨_, _, ht⟩
      · exact absurd ht h0
      · exact absurd ht h1
      · exact ht

-- Verified list membership & strict sortedness for candidate neighbor lists
def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

def coversMask (mask : Nat) (xs : List Nat) (d : Nat) : Bool :=
  match d with
  | 0 => true
  | k + 1 => (!mask.testBit (k + 1) || xs.contains (k + 1)) && coversMask mask xs k

theorem list0_sorted : isStrictlySorted list0 = true := by decide
theorem list1_sorted : isStrictlySorted list1 = true := by decide
theorem list2_sorted : isStrictlySorted list2 = true := by decide

theorem list0_covers : coversMask mask0 list0 (N - 1) = true := by decide
theorem list1_covers : coversMask mask1 list1 (N - 1) = true := by decide
theorem list2_covers : coversMask mask2 list2 (N - 1) = true := by decide

theorem mem_of_coversMask (mask : Nat) (xs : List Nat) :
    ∀ m, coversMask mask xs m = true → ∀ d ≤ m, 0 < d → mask.testBit d = true → d ∈ xs := by
  intro m hm
  induction m with
  | zero => intro d hd hpos; omega
  | succ k ih =>
    simp only [coversMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
    intro d hd hpos hbit
    by_cases hdk : d = k + 1
    · subst hdk
      rcases hm.1 with hf | hmem
      · rw [hbit] at hf; cases hf
      · exact List.contains_iff_mem.mp hmem
    · exact ih hm.2 d (by omega) hpos hbit

theorem sorted_head_lt : ∀ (u : Nat) (us : List Nat),
    isStrictlySorted (u :: us) = true → ∀ y ∈ us, u < y := by
  intro u us
  induction us generalizing u with
  | nil => intro _ y hy; cases hy
  | cons v vs ih =>
    intro hs y hy
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hs.1
    · exact Nat.lt_trans hs.1 (ih v hs.2 y hmem)

-- Pure-kernel GMP bitmask clique-freeness checker!
def noCliqueIn (mask : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | 1, _, cand => cand == 0
  | _ + 2, [], _ => true
  | rem + 2, u :: us, cand =>
    if cand.testBit u then
      noCliqueIn mask (rem + 1) us (cand &&& (mask <<< u)) &&
      noCliqueIn mask (rem + 2) us cand
    else
      noCliqueIn mask (rem + 2) us cand

theorem noCliqueIn_sound (mask : Nat) :
    ∀ (rem : Nat) (xs : List Nat) (cand : Nat),
      isStrictlySorted xs = true →
      noCliqueIn mask rem xs cand = true →
      ∀ (cl : List Nat),
        cl.length = rem →
        isStrictlySorted cl = true →
        (∀ x ∈ cl, x ∈ xs ∧ cand.testBit x = true) →
        (∀ a ∈ cl, ∀ b ∈ cl, a < b → mask.testBit (b - a) = true) →
        False := by
  intro rem
  induction rem with
  | zero =>
    intro xs cand _ hno; unfold noCliqueIn at hno; cases hno
  | succ r ih =>
    cases r with
    | zero =>
      intro xs cand _ hno cl hlen _ hmem _
      unfold noCliqueIn at hno
      simp only [beq_iff_eq] at hno
      cases cl with
      | nil => simp at hlen
      | cons c cs =>
        have hbit := (hmem c (List.mem_cons_self ..)).2
        rw [hno, Nat.zero_testBit] at hbit
        cases hbit
    | succ r' =>
      intro xs
      induction xs with
      | nil =>
        intro cand _ _ cl hlen _ hmem _
        cases cl with
        | nil => simp at hlen
        | cons c cs =>
          have := (hmem c (List.mem_cons_self ..)).1
          cases this
      | cons u us ih_xs =>
        intro cand hsort hno cl hlen hcl_sort hmem hdiff
        have hus_sort : isStrictlySorted us = true := by
          cases us with
          | nil => rfl
          | cons v vs =>
            simp only [isStrictlySorted, Bool.and_eq_true] at hsort
            exact hsort.2
        have hu_lt : ∀ y ∈ us, u < y := sorted_head_lt u us hsort
        cases cl with
        | nil => simp at hlen
        | cons c cs =>
          have hc_mem := hmem c (List.mem_cons_self ..)
          by_cases hcu : c = u
          · subst c
            simp only [noCliqueIn, hc_mem.2, ↓reduceIte, Bool.and_eq_true] at hno
            have hcs_lt : ∀ y ∈ cs, u < y := sorted_head_lt u cs hcl_sort
            have hcs_sort : isStrictlySorted cs = true := by
              cases cs with
              | nil => rfl
              | cons v vs =>
                simp only [isStrictlySorted, Bool.and_eq_true] at hcl_sort
                exact hcl_sort.2
            apply ih us (cand &&& (mask <<< u)) hus_sort hno.1 cs (by simpa using hlen) hcs_sort
            · intro y hy
              have hym := hmem y (List.mem_cons_of_mem u hy)
              have huy : u < y := hcs_lt y hy
              constructor
              · rcases List.mem_cons.mp hym.1 with rfl | h_in_us
                · omega
                · exact h_in_us
              · rw [Nat.testBit_and, hym.2, Bool.true_and, Nat.testBit_shiftLeft]
                have hge : u ≤ y := Nat.le_of_lt huy
                simp only [decide_eq_true hge, Bool.true_and]
                exact hdiff u (List.mem_cons_self ..) y (List.mem_cons_of_mem u hy) huy
            · intro a ha b hb hab
              exact hdiff a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb) hab
          · -- c != u, so c in us and u < c < every y in cs, hence entire clique in us!
            have hno_rest : noCliqueIn mask (r' + 2) us cand = true := by
              simp only [noCliqueIn] at hno
              split at hno
              · exact (Bool.and_eq_true .. |>.mp hno).2
              · exact hno
            have hc_us : c ∈ us := by
              rcases List.mem_cons.mp hc_mem.1 with rfl | h_in_us
              · exact absurd rfl hcu
              · exact h_in_us
            have hu_lt_c : u < c := hu_lt c hc_us
            have hc_lt_cs : ∀ y ∈ cs, c < y := sorted_head_lt c cs hcl_sort
            apply ih_xs cand hus_sort hno_rest (c :: cs) hlen hcl_sort
            · intro x hx
              have hxm := hmem x hx
              constructor
              · rcases List.mem_cons.mp hx with rfl | hx_cs
                · exact hc_us
                · rcases List.mem_cons.mp hxm.1 with hxu | hx_us
                  · have := hc_lt_cs x hx_cs; omega
                  · exact hx_us
              · exact hxm.2
            · exact hdiff

-- Pure-kernel GMP verification of ZERO forbidden cliques from vertex 0!
theorem no_k4_c0_from0 : noCliqueIn mask0 3 list0 mask0 = true := by decide
theorem no_k4_c1_from0 : noCliqueIn mask1 3 list1 mask1 = true := by decide
theorem no_k6_c2_from0 : noCliqueIn mask2 5 list2 mask2 = true := by decide

-- Main theorems for ALL vertices of K_205 (zero symmetry assumptions in the theorem statement!)
theorem no_mono_K4_color0
    (v0 v1 v2 v3 : Fin N)
    (h01 : v0.val < v1.val) (h12 : v1.val < v2.val) (h23 : v2.val < v3.val)
    (e01 : edgeColor v0 v1 = 0) (e02 : edgeColor v0 v2 = 0) (e03 : edgeColor v0 v3 = 0)
    (e12 : edgeColor v1 v2 = 0) (e13 : edgeColor v1 v3 = 0) (e23 : edgeColor v2 v3 = 0) :
    False := by
  have d1 := v1.val - v0.val; have d2 := v2.val - v0.val; have d3 := v3.val - v0.val
  have m1 : mask0.testBit (v1.val - v0.val) = true := mask_of_edgeColor_0 h01 e01
  have m2 : mask0.testBit (v2.val - v0.val) = true := mask_of_edgeColor_0 (by omega) e02
  have m3 : mask0.testBit (v3.val - v0.val) = true := mask_of_edgeColor_0 (by omega) e03
  have m12 : mask0.testBit ((v2.val - v0.val) - (v1.val - v0.val)) = true := by
    have : (v2.val - v0.val) - (v1.val - v0.val) = v2.val - v1.val := by omega
    rw [this]; exact mask_of_edgeColor_0 h12 e12
  have m13 : mask0.testBit ((v3.val - v0.val) - (v1.val - v0.val)) = true := by
    have : (v3.val - v0.val) - (v1.val - v0.val) = v3.val - v1.val := by omega
    rw [this]; exact mask_of_edgeColor_0 (by omega) e13
  have m23 : mask0.testBit ((v3.val - v0.val) - (v2.val - v0.val)) = true := by
    have : (v3.val - v0.val) - (v2.val - v0.val) = v3.val - v2.val := by omega
    rw [this]; exact mask_of_edgeColor_0 h23 e23
  have hv3 := v3.isLt
  apply noCliqueIn_sound mask0 3 list0 mask0 list0_sorted no_k4_c0_from0
    [v1.val - v0.val, v2.val - v0.val, v3.val - v0.val] rfl
  · simp [isStrictlySorted]; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨mem_of_coversMask mask0 list0 (N - 1) list0_covers _ (by unfold N at *; omega) (by omega) m1, m1⟩
    · exact ⟨mem_of_coversMask mask0 list0 (N - 1) list0_covers _ (by unfold N at *; omega) (by omega) m2, m2⟩
    · exact ⟨mem_of_coversMask mask0 list0 (N - 1) list0_covers _ (by unfold N at *; omega) (by omega) m3, m3⟩
  · intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · omega
    · exact m12
    · exact m13
    · omega
    · omega
    · exact m23
    · omega
    · omega
    · omega

theorem no_mono_K4_color1
    (v0 v1 v2 v3 : Fin N)
    (h01 : v0.val < v1.val) (h12 : v1.val < v2.val) (h23 : v2.val < v3.val)
    (e01 : edgeColor v0 v1 = 1) (e02 : edgeColor v0 v2 = 1) (e03 : edgeColor v0 v3 = 1)
    (e12 : edgeColor v1 v2 = 1) (e13 : edgeColor v1 v3 = 1) (e23 : edgeColor v2 v3 = 1) :
    False := by
  have m1 : mask1.testBit (v1.val - v0.val) = true := mask_of_edgeColor_1 h01 e01
  have m2 : mask1.testBit (v2.val - v0.val) = true := mask_of_edgeColor_1 (by omega) e02
  have m3 : mask1.testBit (v3.val - v0.val) = true := mask_of_edgeColor_1 (by omega) e03
  have m12 : mask1.testBit ((v2.val - v0.val) - (v1.val - v0.val)) = true := by
    have : (v2.val - v0.val) - (v1.val - v0.val) = v2.val - v1.val := by omega
    rw [this]; exact mask_of_edgeColor_1 h12 e12
  have m13 : mask1.testBit ((v3.val - v0.val) - (v1.val - v0.val)) = true := by
    have : (v3.val - v0.val) - (v1.val - v0.val) = v3.val - v1.val := by omega
    rw [this]; exact mask_of_edgeColor_1 (by omega) e13
  have m23 : mask1.testBit ((v3.val - v0.val) - (v2.val - v0.val)) = true := by
    have : (v3.val - v0.val) - (v2.val - v0.val) = v3.val - v2.val := by omega
    rw [this]; exact mask_of_edgeColor_1 h23 e23
  have hv3 := v3.isLt
  apply noCliqueIn_sound mask1 3 list1 mask1 list1_sorted no_k4_c1_from0
    [v1.val - v0.val, v2.val - v0.val, v3.val - v0.val] rfl
  · simp [isStrictlySorted]; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨mem_of_coversMask mask1 list1 (N - 1) list1_covers _ (by unfold N at *; omega) (by omega) m1, m1⟩
    · exact ⟨mem_of_coversMask mask1 list1 (N - 1) list1_covers _ (by unfold N at *; omega) (by omega) m2, m2⟩
    · exact ⟨mem_of_coversMask mask1 list1 (N - 1) list1_covers _ (by unfold N at *; omega) (by omega) m3, m3⟩
  · intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · omega
    · exact m12
    · exact m13
    · omega
    · omega
    · exact m23
    · omega
    · omega
    · omega

theorem no_mono_K6_color2
    (v0 v1 v2 v3 v4 v5 : Fin N)
    (h01 : v0.val < v1.val) (h12 : v1.val < v2.val) (h23 : v2.val < v3.val)
    (h34 : v3.val < v4.val) (h45 : v4.val < v5.val)
    (e01 : edgeColor v0 v1 = 2) (e02 : edgeColor v0 v2 = 2) (e03 : edgeColor v0 v3 = 2)
    (e04 : edgeColor v0 v4 = 2) (e05 : edgeColor v0 v5 = 2)
    (e12 : edgeColor v1 v2 = 2) (e13 : edgeColor v1 v3 = 2) (e14 : edgeColor v1 v4 = 2) (e15 : edgeColor v1 v5 = 2)
    (e23 : edgeColor v2 v3 = 2) (e24 : edgeColor v2 v4 = 2) (e25 : edgeColor v2 v5 = 2)
    (e34 : edgeColor v3 v4 = 2) (e35 : edgeColor v3 v5 = 2) (e45 : edgeColor v4 v5 = 2) :
    False := by
  have m1 := mask_of_edgeColor_2 h01 e01
  have m2 := mask_of_edgeColor_2 (by omega) e02
  have m3 := mask_of_edgeColor_2 (by omega) e03
  have m4 := mask_of_edgeColor_2 (by omega) e04
  have m5 := mask_of_edgeColor_2 (by omega) e05
  have hv5 := v5.isLt
  apply noCliqueIn_sound mask2 5 list2 mask2 list2_sorted no_k6_c2_from0
    [v1.val - v0.val, v2.val - v0.val, v3.val - v0.val, v4.val - v0.val, v5.val - v0.val] rfl
  · simp [isStrictlySorted]; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨mem_of_coversMask mask2 list2 (N - 1) list2_covers _ (by unfold N at *; omega) (by omega) m1, m1⟩
    · exact ⟨mem_of_coversMask mask2 list2 (N - 1) list2_covers _ (by unfold N at *; omega) (by omega) m2, m2⟩
    · exact ⟨mem_of_coversMask mask2 list2 (N - 1) list2_covers _ (by unfold N at *; omega) (by omega) m3, m3⟩
    · exact ⟨mem_of_coversMask mask2 list2 (N - 1) list2_covers _ (by unfold N at *; omega) (by omega) m4, m4⟩
    · exact ⟨mem_of_coversMask mask2 list2 (N - 1) list2_covers _ (by unfold N at *; omega) (by omega) m5, m5⟩
  · intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · omega
    · have : (v2.val - v0.val) - (v1.val - v0.val) = v2.val - v1.val := by omega
      rw [this]; exact mask_of_edgeColor_2 h12 e12
    · have : (v3.val - v0.val) - (v1.val - v0.val) = v3.val - v1.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e13
    · have : (v4.val - v0.val) - (v1.val - v0.val) = v4.val - v1.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e14
    · have : (v5.val - v0.val) - (v1.val - v0.val) = v5.val - v1.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e15
    · omega
    · omega
    · have : (v3.val - v0.val) - (v2.val - v0.val) = v3.val - v2.val := by omega
      rw [this]; exact mask_of_edgeColor_2 h23 e23
    · have : (v4.val - v0.val) - (v2.val - v0.val) = v4.val - v2.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e24
    · have : (v5.val - v0.val) - (v2.val - v0.val) = v5.val - v2.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e25
    · omega
    · omega
    · omega
    · have : (v4.val - v0.val) - (v3.val - v0.val) = v4.val - v3.val := by omega
      rw [this]; exact mask_of_edgeColor_2 h34 e34
    · have : (v5.val - v0.val) - (v3.val - v0.val) = v5.val - v3.val := by omega
      rw [this]; exact mask_of_edgeColor_2 (by omega) e35
    · omega
    · omega
    · omega
    · omega
    · have : (v5.val - v0.val) - (v4.val - v0.val) = v5.val - v4.val := by omega
      rw [this]; exact mask_of_edgeColor_2 h45 e45
    · omega
    · omega
    · omega
    · omega
    · omega

#print axioms edgeColor_symm
#print axioms no_mono_K4_color0
#print axioms no_mono_K4_color1
#print axioms no_mono_K6_color2

end PresencisRamsey
