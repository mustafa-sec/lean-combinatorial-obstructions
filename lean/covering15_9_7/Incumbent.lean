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

namespace Instance
def design : List Nat := [991, 1471, 2555, 2935, 3068, 3326, 3439, 3447, 3833, 3995, 4067, 5051, 5595, 5822, 5869, 5877, 5935, 5943, 5967, 5991, 6055, 6087, 6108, 6397, 6559, 6631, 6906, 7019, 7027, 7539, 7672, 7711, 7741, 7773, 7789, 7790, 7837, 7909, 7910, 7965, 8038, 8052, 8071, 8078, 8086, 8164, 8943, 9085, 9206, 9463, 9598, 9709, 9963, 10225, 10847, 10935, 11070, 11181, 11214, 11221, 11327, 11471, 11613, 11694, 11701, 11734, 11835, 12121, 12210, 12234, 12527, 12789, 12923, 13290, 13297, 13547, 13689, 13810, 13871, 13948, 13975, 14030, 14053, 14110, 14165, 14182, 14221, 14260, 14399, 14685, 14774, 14798, 15019, 15059, 15161, 15194, 15282, 15305, 15451, 15539, 15674, 15785, 15818, 15825, 15901, 15926, 15943, 16044, 16084, 16165, 16204, 16262, 17143, 17278, 17389, 17535, 17902, 17909, 18163, 18298, 18409, 19007, 19151, 19293, 19374, 19381, 19414, 19631, 19671, 19773, 19806, 19894, 19917, 20059, 20281, 20394, 20434, 20727, 20862, 20973, 21227, 21369, 21490, 21747, 21882, 21993, 22103, 22110, 22134, 22159, 22230, 22245, 22317, 22318, 22332, 22358, 22380, 22421, 22444, 22623, 22845, 22958, 22998, 23131, 23219, 23354, 23465, 23498, 23505, 23611, 23755, 23897, 23978, 23985, 24018, 24093, 24103, 24150, 24244, 24268, 24364, 24389, 24454, 24991, 25019, 25051, 25277, 25399, 25499, 25543, 25564, 25790, 25821, 25935, 26011, 26023, 26330, 26411, 26451, 26552, 26873, 26874, 26876, 26983, 26987, 26995, 27035, 27107, 27128, 27246, 27253, 27294, 27384, 27407, 27491, 27620, 27757, 27878, 27896, 27927, 28003, 28020, 28060, 28274, 28313, 28385, 28520, 28547, 28894, 28975, 29015, 29083, 29116, 29370, 29401, 29515, 29603, 29881, 30003, 30147, 30168, 30261, 30285, 30294, 30364, 30374, 30471, 30508, 30660, 30838, 30877, 30949, 30968, 31075, 31084, 31111, 31337, 31458, 31507, 31600, 31640, 31850, 31857, 31898, 32011, 32224, 32270, 32356, 32389, 32532]
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem count_bound : design.length = 270 := by decide +kernel
theorem verified : Cover15.check design 270 = true := by decide +kernel
theorem valid_blocks : design.length = 270 ∧ design.Nodup ∧
    ∀ b ∈ design, b < 32768 ∧ Cover15.card 15 b = 9 := Cover15.valid_blocks verified
theorem covers (t : Nat) (bound : t < 32768) (size : Cover15.card 15 t = 7) :
    ∃ b ∈ design, t &&& b = t := Cover15.covers_every_seven verified t bound size
#print axioms verified
#print axioms covers
end Instance
