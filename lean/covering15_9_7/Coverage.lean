import Std

namespace Cover15

-- Bit i in a family marks the subset whose fifteen-bit mask is i.
-- Extend a family by offering the new point either absent or present.
def extend (f pos : Nat) : Nat := f ||| (f <<< (2^pos))

def subsetsBits : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, block =>
    let a := subsetsBits n block
    if block.testBit n then extend a n else a

-- Exact-weight families, lower coordinates first. Adding point n translates
-- a mask by 2^n. A zero-bitset family is empty, while bitset 1 is {∅}.
def weightBits : Nat → Nat → Nat
  | 0, k => if k == 0 then 1 else 0
  | n+1, k => weightBits n k ||| (match k with
      | 0 => 0
      | j+1 => (weightBits n j) <<< (2^n))

def unionBits : List Nat → Nat
  | [] => 0
  | b :: bs => subsetsBits 15 b ||| unionBits bs

-- Cardinality is counted by peeling off the highest remaining coordinate.
def card : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, t => if t < 2^n then card n t else card n (t-2^n) + 1

theorem weight_complete (n t : Nat) (ht : t < 2^n) :
    (weightBits n (card n t)).testBit t = true := by
  induction n generalizing t with
  | zero => have : t = 0 := by simpa using ht
            subst t
            decide
  | succ n ih =>
    by_cases low : t < 2^n
    · simp only [card, ite_eq_left low, weightBits, Nat.testBit_or, ih t low, Bool.true_or]
    · have hh : 2^n ≤ t := by omega
      have small : t - 2^n < 2^n := by rw [Nat.pow_succ] at ht; omega
      simp [card, ite_eq_right low, weightBits, Nat.testBit_or, Nat.testBit_shiftLeft,
        hh, ih (t-2^n) small]

theorem subsets_sound (n b i : Nat) (h : (subsetsBits n b).testBit i = true) :
    i < 2^n ∧ i &&& b = i := by
  induction n generalizing i with
  | zero =>
    have hi : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst i
    simp
  | succ n ih =>
    simp only [subsetsBits] at h
    by_cases present : b.testBit n = true
    · rw [ite_eq_left present] at h
      simp only [extend, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with lo | ⟨ge,sh⟩
      · have ⟨lt, sub⟩ := ih i lo
        exact ⟨by rw [Nat.pow_succ]; omega, sub⟩
      · have ⟨lt, sub⟩ := ih _ sh
        have onebit : 2^n &&& b = 2^n := by
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases eq : n = j <;> simp_all [Nat.testBit_and]
        have eq : i = (i-2^n) ||| 2^n := by
          rw [Nat.or_two_pow_eq_add_of_lt lt]; omega
        refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
        conv => lhs; arg 1; rw [eq]
        rw [Nat.and_or_distrib_right, sub, onebit, ← eq]
    · rw [ite_eq_right present] at h
      have ⟨lt, sub⟩ := ih i h
      exact ⟨by rw [Nat.pow_succ]; omega, sub⟩

def orderedFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => decide (a < b) && orderedFrom b bs

def increasing : List Nat → Bool
  | [] => true
  | a :: bs => orderedFrom a bs

theorem ordered_spec (a : Nat) (bs : List Nat) (h : orderedFrom a bs = true) :
    (∀ b ∈ bs, a < b) ∧ bs.Nodup := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨ab,hb⟩ := Bool.and_eq_true_iff.mp h
    have hab : a < b := of_decide_eq_true ab
    obtain ⟨lb,nd⟩ := ih b hb
    constructor
    · intro x hx
      obtain rfl | hx := List.mem_cons.mp hx
      · exact hab
      · exact Nat.lt_trans hab (lb x hx)
    · exact List.nodup_cons.mpr ⟨fun hin => (Nat.lt_irrefl b) (lb b hin), nd⟩

theorem increasing_nodup (bs : List Nat) (h : increasing bs = true) : bs.Nodup := by
  cases bs with
  | nil => simp
  | cons b bs =>
    obtain ⟨lb,nd⟩ := ordered_spec b bs h
    exact List.nodup_cons.mpr ⟨fun hin => (Nat.lt_irrefl b) (lb b hin), nd⟩

def shape (bs : List Nat) (count : Nat) : Bool :=
  bs.length == count && increasing bs && bs.all (fun b => b < 32768 && card 15 b == 9)

def coverage (bs : List Nat) : Bool :=
  weightBits 15 7 &&& unionBits bs == weightBits 15 7

def check (bs : List Nat) (count : Nat) : Bool := shape bs count && coverage bs

theorem valid_blocks {bs : List Nat} {k : Nat} (h : check bs k = true) :
    bs.length = k ∧ bs.Nodup ∧ ∀ b ∈ bs, b < 32768 ∧ card 15 b = 9 := by
  have hs := (Bool.and_eq_true_iff.mp h).1
  have hf : bs.length = k ∧ increasing bs = true ∧ ∀ b ∈ bs, b < 32768 ∧ card 15 b = 9 := by
    simpa [shape, Bool.and_eq_true, List.all_eq_true, and_assoc] using hs
  exact ⟨hf.1, increasing_nodup bs hf.2.1, hf.2.2⟩

theorem union_witness (bs : List Nat) (i : Nat) :
    (unionBits bs).testBit i = true ↔ ∃ b ∈ bs, (subsetsBits 15 b).testBit i = true := by
  induction bs with
  | nil => simp [unionBits]
  | cons b bs ih => simp [unionBits, Nat.testBit_or, ih]

theorem all_covered {bs : List Nat} {k : Nat} (h : check bs k = true)
    (t : Nat) (ht : (weightBits 15 7).testBit t = true) :
    ∃ b ∈ bs, (subsetsBits 15 b).testBit t = true := by
  have hu : weightBits 15 7 &&& unionBits bs = weightBits 15 7 := by
    simpa [coverage] using (Bool.and_eq_true_iff.mp h).2
  have hi := congrArg (fun n : Nat => n.testBit t) hu
  apply (union_witness bs t).mp
  simpa [Nat.testBit_and, ht] using hi

theorem covers_every_seven {bs : List Nat} {k : Nat} (h : check bs k = true)
    (t : Nat) (bound : t < 32768) (size : card 15 t = 7) :
    ∃ b ∈ bs, t &&& b = t := by
  have ht := weight_complete 15 t bound
  rw [size] at ht
  obtain ⟨b,mem,hb⟩ := all_covered h t ht
  exact ⟨b,mem,(subsets_sound 15 b t hb).2⟩

end Cover15
