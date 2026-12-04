import Std

namespace DenominatorObstruction

-- Scaled matrices in trace order from the pinned rational L, R and P files.
-- Global mode scales are 2, 1 and 8.
def trace3 (a b c : List Int) : Int :=
  ((List.range 4).map fun i =>
    ((List.range 4).map fun j =>
      ((List.range 4).map fun k => a[4*i+j]! * b[4*j+k]! * c[4*k+i]!).sum).sum).sum

def u4 : List Int := [0, 0, -2, -2, 0, 0, -2, -2, 0, 0, 2, -2, 0, 0, 2, -2]
def v4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, -1, 0]
def w4 : List Int := [0, 0, 0, 0, -4, -4, 0, 0, 2, 2, 2, 2, 2, 2, -2, -2]
def u12 : List Int := [0, 2, 0, 2, -2, 0, 2, 0, 0, 2, 0, 2, -2, 0, 2, 0]
def v12 : List Int := [-1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1]
def w12 : List Int := [2, 0, 2, 0, -2, 0, -2, 0, 1, 1, 1, 1, 1, -1, 1, -1]

theorem first_crossed_trace : trace3 v4 w4 u12 = -8 := by decide
theorem second_crossed_trace : trace3 v12 w12 u4 = -8 := by decide

theorem scaled_certificate :
    4 * (trace3 v4 w4 u12 * trace3 v12 w12 u4) = 16 * (16 : Int) := by decide

theorem no_integral_trace_pair (x y : Int) : 4 * (x * y) ≠ 1 := by omega

private theorem left_comm_rat (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem pair_gauge (x y a b c d e f : Rat) (h₁ : a*b*c=1) (h₂ : d*e*f=1) :
    (b*c*d*x)*(e*f*a*y) = x*y := by
  calc
    _ = ((a*b*c)*(d*e*f))*(x*y) := by simp only [Rat.mul_comm, left_comm_rat]
    _ = x*y := by simp [h₁, h₂]

end DenominatorObstruction
