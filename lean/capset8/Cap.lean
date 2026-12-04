import Std
set_option Elab.async false
namespace Cap8

inductive Digit where | z | p | m deriving DecidableEq, Repr
open Digit
def value : Digit → Nat | z => 0 | p => 1 | m => 2
def mate : Digit → Digit → Digit
  | z,z => z | p,p => p | m,m => m
  | z,p | p,z => m | z,m | m,z => p | p,m | m,p => z
theorem mate_iff (a b c : Digit) : c = mate a b ↔ (value a + value b + value c) % 3 = 0 := by
  cases a <;> cases b <;> cases c <;> decide

inductive Word : Nat → Type where
  | stop : Word 0
  | cons (d : Digit) (tail : Word n) : Word (n+1)
def third : Word n → Word n → Word n
  | .stop,.stop => .stop
  | .cons i x,.cons j y => .cons (mate i j) (third x y)

inductive Tree where | empty | leaf | fork (a b c : Tree)
def child : Tree → Digit → Tree
  | .fork a _ _, z => a | .fork _ b _, p => b | .fork _ _ c, m => c
  | _, _ => .empty
def alive : Tree → Bool | .empty => false | _ => true
def tip : Tree → Bool | .leaf => true | _ => false
def mem (t : Tree) : Word n → Bool
  | .stop => tip t
  | .cons i x => mem (child t i) x
def size : Nat → Tree → Nat
  | 0,t => (tip t).toNat
  | n+1,t => size n (child t z) + size n (child t p) + size n (child t m)
def each (f : Digit → Bool) : Bool := f z && f p && f m
theorem every {f : Digit → Bool} (h : each f = true) (i : Digit) : f i = true := by
  cases i <;> simp_all [each, Bool.and_eq_true]
theorem empty_mem (x : Word n) : mem .empty x = false := by
  induction x with
  | stop => rfl
  | cons i x ih => cases i <;> exact ih
theorem is_alive {t : Tree} {x : Word n} (h : mem t x = true) : alive t = true := by
  cases t with
  | empty => simp [empty_mem] at h
  | leaf | fork => rfl

def separated : Nat → Tree → Tree → Tree → Bool
  | 0,a,b,c => !(tip a && tip b && tip c)
  | n+1,a,b,c => if alive a && alive b && alive c then
      each fun i => each fun j => separated n (child a i) (child b j) (child c (mate i j))
    else true

theorem separated_sound {a b c : Tree} (x y : Word n) (h : separated n a b c = true)
    (hx : mem a x = true) (hy : mem b y = true) (hz : mem c (third x y) = true) : False := by
  induction x generalizing a b c with
  | stop =>
    cases y
    simp only [mem,third] at hx hy hz
    simp [separated,hx,hy,hz] at h
  | cons i x ih =>
    cases y with
    | cons j y =>
      simp only [separated,is_alive hx,is_alive hy,is_alive hz,Bool.true_and,ite_true] at h
      exact ih y (every (every h i) j) hx hy hz

def check : Nat → Tree → Bool
  | 0,_ => true
  | n+1,t => if alive t then each fun i => each fun j =>
      if i = j then check n (child t i)
      else separated n (child t i) (child t j) (child t (mate i j))
    else true

theorem sound {t : Tree} (x y : Word n) (h : check n t = true)
    (hx : mem t x = true) (hy : mem t y = true) (hz : mem t (third x y) = true) : x = y := by
  induction x generalizing t with
  | stop => cases y; rfl
  | cons i x ih =>
    cases y with
    | cons j y =>
      simp only [check,is_alive hx,ite_true] at h
      have h' := every (every h i) j
      by_cases he : i = j
      · subst j
        simp only at h'
        have same : mate i i = i := by cases i <;> rfl
        simp only [third,mem,same] at hz
        exact congrArg (Word.cons i) (ih y h' hx hy hz)
      · simp only [ite_eq_right he] at h'
        exact False.elim (separated_sound x y h' hx hy hz)
end Cap8

namespace Cap8
open Digit

def members : (n : Nat) → Tree → List (Word n)
  | 0,t => if tip t then [.stop] else []
  | n+1,t =>
      (members n (child t z)).map (.cons z) ++
      (members n (child t p)).map (.cons p) ++
      (members n (child t m)).map (.cons m)

theorem members_length (n : Nat) (t : Tree) : (members n t).length = size n t := by
  induction n generalizing t with
  | zero => cases h : tip t <;> simp [members,size,h]
  | succ n ih => simp [members,size,ih,Nat.add_assoc]

theorem tagged_nodup (i : Digit) (l : List (Word n)) (h : l.Nodup) :
    (l.map (Word.cons i)).Nodup :=
  List.pairwise_map.mpr (h.imp fun hne he => hne (Word.cons.inj he).2)

theorem members_nodup (n : Nat) (t : Tree) : (members n t).Nodup := by
  induction n generalizing t with
  | zero => cases h : tip t <;> simp [members,h]
  | succ n ih =>
    simp only [members,List.nodup_append,tagged_nodup _ _ (ih _),true_and,
      List.mem_append,List.mem_map]
    grind

theorem members_spec (t : Tree) (x : Word n) : x ∈ members n t ↔ mem t x = true := by
  induction x generalizing t with
  | stop => cases h : tip t <;> simp [members,mem,h]
  | cons i x ih =>
    cases i <;> simp [members,mem,List.mem_map,ih]

end Cap8

namespace Cap8
open Digit

theorem third_sym (x y : Word n) : third x y = third y x := by
  induction x with
  | stop => cases y; rfl
  | cons i x ih =>
    cases y with
    | cons j y =>
      simp only [third]
      rw [ih y]
      cases i <;> cases j <;> rfl

theorem third_cancel (x y : Word n) : third x (third x y) = y := by
  induction x with
  | stop => cases y; rfl
  | cons i x ih =>
    cases y with
    | cons j y =>
      simp only [third, ih]
      cases i <;> cases j <;> rfl

structure Apart (n : Nat) (a b c : Tree) : Prop where
  excludes : ∀ x y : Word n, mem a x = true → mem b y = true → mem c (third x y) = true → False

theorem apartFromCheck (h : separated n a b c = true) : Apart n a b c :=
  ⟨fun x y => separated_sound x y h⟩

theorem apartEmpty : Apart n .empty b c :=
  ⟨fun x _ hx _ _ => by simp [empty_mem] at hx⟩

theorem apart12 (h : Apart n a b c) : Apart n b a c :=
  ⟨fun x y hx hy hz => h.excludes y x hy hx (by rwa [third_sym y x])⟩

theorem apart23 (h : Apart n a b c) : Apart n a c b :=
  ⟨fun x y hx hy hz => h.excludes x (third x y) hx hz (by rwa [third_cancel])⟩

theorem apartNine {n : Nat} {a b c d e f g h i : Tree}
    (p00 : Apart n a d g) (p01 : Apart n a e i) (p02 : Apart n a f h)
    (p10 : Apart n b d i) (p11 : Apart n b e h) (p12 : Apart n b f g)
    (p20 : Apart n c d h) (p21 : Apart n c e g) (p22 : Apart n c f i) :
    Apart (n+1) (.fork a b c) (.fork d e f) (.fork g h i) := by
  constructor
  intro x y hx hy hz
  cases x with
  | cons t x =>
    cases y with
    | cons u y =>
      cases t <;> cases u <;> first
        | exact p00.excludes x y hx hy hz
        | exact p01.excludes x y hx hy hz
        | exact p02.excludes x y hx hy hz
        | exact p10.excludes x y hx hy hz
        | exact p11.excludes x y hx hy hz
        | exact p12.excludes x y hx hy hz
        | exact p20.excludes x y hx hy hz
        | exact p21.excludes x y hx hy hz
        | exact p22.excludes x y hx hy hz

structure Clean (n : Nat) (t : Tree) : Prop where
  unique : ∀ x y : Word n, mem t x = true → mem t y = true → mem t (third x y) = true → x = y

theorem cleanEmpty : Clean n .empty :=
  ⟨fun x _ hx _ _ => by simp [empty_mem] at hx⟩

theorem cleanZero : Clean 0 a := ⟨fun x y _ _ _ => by cases x; cases y; rfl⟩

theorem cleanFour {n : Nat} {a b c : Tree} (pa : Clean n a) (pb : Clean n b) (pc : Clean n c)
    (s : Apart n a b c) : Clean (n+1) (.fork a b c) := by
  constructor
  intro x y hx hy hz
  cases x with
  | cons i x =>
    cases y with
    | cons j y =>
      cases i <;> cases j
      · exact congrArg (Word.cons z) (pa.unique x y hx hy hz)
      · exact (s.excludes x y hx hy hz).elim
      · exact ((apart23 s).excludes x y hx hy hz).elim
      · exact ((apart12 s).excludes x y hx hy hz).elim
      · exact congrArg (Word.cons p) (pb.unique x y hx hy hz)
      · exact ((apart23 (apart12 s)).excludes x y hx hy hz).elim
      · exact ((apart12 (apart23 s)).excludes x y hx hy hz).elim
      · exact ((apart12 (apart23 (apart12 s))).excludes x y hx hy hz).elim
      · exact congrArg (Word.cons m) (pc.unique x y hx hy hz)
end Cap8

namespace Cap8

def sumsZero : Word n → Word n → Word n → Prop
  | .stop,.stop,.stop => True
  | .cons a x,.cons b y,.cons c z =>
    (value a + value b + value c) % 3 = 0 ∧ sumsZero x y z

theorem sumsZero_iff (x y z : Word n) : sumsZero x y z ↔ z = third x y := by
  induction x with
  | stop => cases y; cases z; simp [sumsZero,third]
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        simp only [sumsZero,third,Word.cons.injEq,← mate_iff,ih]

end Cap8
