import Std

namespace MatMult
open Lean.Grind
attribute [local instance] Ring.intCast

abbrev Idx := Fin 4 × Fin 4
abbrev Matrix (R : Type u) := Idx → R
abbrev Term := Matrix Int × Matrix Int × Matrix Int

def four : List (Fin 4) := [0,1,2,3]
def cells := four.flatMap (fun a => four.map (fun b => (a,b)))
def total [Semiring R] (l : List I) (f : I → R) : R :=
  l.foldr (fun i s => f i + s) 0

@[simp] theorem total_nil [Semiring R] (f : I → R) : total [] f = 0 := rfl
@[simp] theorem total_cons [Semiring R] (x : I) (l : List I) (f : I → R) :
    total (x::l) f = f x + total l f := rfl

theorem total_add [Semiring R] (l : List I) (f g : I → R) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp [Semiring.add_zero]
  | cons x l ih => simp only [total_cons, ih, Semiring.add_assoc]; rw [← Semiring.add_assoc (g x), Semiring.add_comm (g x) (total l f), Semiring.add_assoc]

theorem total_mul [Semiring R] (l : List I) (f : I → R) (b : R) :
    total l f * b = total l (fun i => f i * b) := by
  induction l with
  | nil => simp [Semiring.zero_mul]
  | cons x l ih => simp [Semiring.right_distrib, ih]

theorem mul_total [Semiring R] (a : R) (l : List I) (f : I → R) :
    a * total l f = total l (fun i => a * f i) := by
  induction l with
  | nil => simp [Semiring.mul_zero]
  | cons x l ih => simp [Semiring.left_distrib, ih]

def lin [Ring R] (u : Matrix Int) (A : Matrix R) :=
  total cells (fun i => (u i : R) * A i)

-- Output mode stores the trace dual C[col,row].
def execute [Ring R] (s : List Term) (A B : Matrix R) (o : Idx) :=
  total s (fun t => (t.2.2 (o.2,o.1) : R) * (lin t.1 A * lin t.2.1 B))

def coeff (s : List Term) (i j o : Idx) : Int :=
  total s (fun t => t.2.2 (o.2,o.1) * (t.1 i * t.2.1 j))

def contract [Ring R] (f : Idx → Idx → Int) (A B : Matrix R) :=
  total cells (fun i => total cells (fun j => (f i j : R) * (A i * B j)))

theorem scaled_product [Ring R] (w u v : Int) (a b : R) :
    (w : R) * (((u : R) * a) * ((v : R) * b)) = ((w*(u*v) : Int) : R) * (a*b) := by
  simp only [Ring.intCast_mul, Semiring.mul_assoc]
  rw [Ring.intCast_mul_left_comm a v b]

theorem term_expansion [Ring R] (t : Term) (A B : Matrix R) (o : Idx) :
    (t.2.2 (o.2,o.1) : R) * (lin t.1 A * lin t.2.1 B) =
    contract (fun i j => t.2.2 (o.2,o.1) * (t.1 i * t.2.1 j)) A B := by
  unfold lin contract
  rw [total_mul]
  simp only [mul_total, scaled_product]

theorem contract_add [Ring R] (f g : Idx → Idx → Int) (A B : Matrix R) :
    contract (fun i j => f i j + g i j) A B = contract f A B + contract g A B := by
  simp only [contract, Ring.intCast_add, Semiring.right_distrib, total_add]

theorem total_zero [Semiring R] (l : List I) : total l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih, Semiring.add_zero]

theorem expansion [Ring R] (s : List Term) (A B : Matrix R) (o : Idx) :
    execute s A B o = contract (fun i j => coeff s i j o) A B := by
  induction s with
  | nil => simp [execute, coeff, contract, Ring.intCast_zero, Semiring.zero_mul, total_zero]
  | cons t s ih =>
    change _ + execute s A B o = contract (fun i j =>
      t.2.2 (o.2,o.1) * (t.1 i * t.2.1 j) + coeff s i j o) A B
    rw [ih, contract_add]
    exact congrArg (fun z : R => z + contract (fun i j => coeff s i j o) A B) (term_expansion t A B o)

def expected (i j o : Idx) : Int :=
  if i.1 = o.1 ∧ i.2 = j.1 ∧ j.2 = o.2 then 1 else 0

def product [Ring R] (A B : Matrix R) (o : Idx) :=
  total four (fun k => A (o.1,k) * B (k,o.2))

private theorem fin_four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega

def checkBlock (s : List Term) (o : Idx) : Bool :=
  let active := s.filter (fun t => decide (t.2.2 (o.2,o.1) ≠ 0))
  cells.all (fun i => cells.all (fun j => decide (coeff active i j o = expected i j o)))

private theorem coeff_filtered (s : List Term) (i j o : Idx) :
    coeff (s.filter (fun t => decide (t.2.2 (o.2,o.1) ≠ 0))) i j o = coeff s i j o := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    by_cases h : t.2.2 (o.2,o.1) = 0
    · simpa [h, coeff, total] using ih
    · simpa [h, coeff, total] using congrArg (fun z : Int => t.2.2 (o.2,o.1) * (t.1 i * t.2.1 j) + z) ih


private theorem mem_cells (p : Idx) : p ∈ cells := by
  obtain ⟨r,c⟩ := p
  rcases fin_four r with h|h|h|h <;> subst r <;>
    rcases fin_four c with h|h|h|h <;> subst c <;> decide

theorem block_sound (s : List Term) (o : Idx) (h : checkBlock s o = true)
    (i j : Idx) : coeff s i j o = expected i j o := by
  have hi := List.all_eq_true.mp h i (mem_cells i)
  rw [← coeff_filtered s i j o]
  exact of_decide_eq_true (List.all_eq_true.mp hi j (mem_cells j))

private theorem zeroAdd [Semiring R] (v : R) : 0 + v = v := by
  rw [Semiring.add_comm, Semiring.add_zero]

set_option maxRecDepth 10000 in
theorem contract_expected [Ring R] (A B : Matrix R) (o : Idx) :
    contract (fun i j => expected i j o) A B = product A B o := by
  obtain ⟨r,c⟩ := o
  rcases fin_four r with h|h|h|h <;> subst r <;>
    rcases fin_four c with h|h|h|h <;> subst c <;>
    simp +decide [contract, product, cells, four, expected, List.flatMap_cons,
      Ring.intCast_one, Ring.intCast_zero, Semiring.zero_mul, Semiring.one_mul,
      Semiring.add_zero, zeroAdd]

theorem universal [Ring R] (s : List Term)
    (h : ∀ i j o, coeff s i j o = expected i j o) (A B : Matrix R) (o : Idx) :
    execute s A B o = product A B o := by
  rw [expansion]
  simpa only [h] using contract_expected A B o

-- Each summand computes one product of two data-dependent ring elements.
-- Materialize the products once, then reuse them for all sixteen outputs.
attribute [local instance] Ring.zsmul

def linear [Ring R] (u : Matrix Int) (A : Matrix R) :=
  total cells (fun i => u i • A i)

def program [Ring R] (s : List Term) (A B : Matrix R) : Matrix R :=
  let values := s.map (fun t => (t.2.2, linear t.1 A * linear t.2.1 B))
  fun o => total values (fun kv => kv.1 (o.2,o.1) • kv.2)

theorem program_eq_execute [Ring R] (s : List Term) (A B : Matrix R) (o : Idx) :
    program s A B o = execute s A B o := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    change t.2.2 (o.2,o.1) • (linear t.1 A * linear t.2.1 B) + program s A B o =
      (t.2.2 (o.2,o.1) : R) * (lin t.1 A * lin t.2.1 B) + execute s A B o
    simp only [ih, linear, lin, Ring.zsmul_eq_intCast_mul]

end MatMult
