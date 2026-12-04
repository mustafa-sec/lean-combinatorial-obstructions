import Std
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace AES
inductive Op where | and | xor | xnor deriving DecidableEq
structure Gate where
  op : Op
  a : Nat
  b : Nat
def logic (op : Op) (x y : BitVec 256) : BitVec 256 :=
  match op with
  | .and => x &&& y
  | .xor => x ^^^ y
  | .xnor => ~~~(x ^^^ y)
def run (inputs : Array (BitVec 256)) (gates : List Gate) : Array (BitVec 256) :=
  gates.foldl (fun wires g => wires.push (logic g.op wires[g.a]! wires[g.b]!)) inputs
def legalFrom (n : Nat) : List Gate → Bool
  | [] => true
  | g :: gs => g.a < n && g.b < n && g.a != g.b && legalFrom (n+1) gs
def legal (gs : List Gate) (outs : List Nat) : Bool :=
  0 < gs.length && gs.length ≤ 2000 && legalFrom 8 gs &&
  outs.length == 8 && outs.all (· < 8 + gs.length)
def columns (wires : Array (BitVec 256)) (outs : List Nat) := outs.map (fun i => wires[i]!)
def byte (cols : List (BitVec 256)) (x : Nat) : Nat :=
  cols.foldr (fun v acc => 2 * acc + (v.getLsbD x).toNat) 0
-- AES field multiplication uses X^8 = X^4 + X^3 + X + 1.
def xtime (a : BitVec 8) : BitVec 8 :=
  (a <<< 1) ^^^ (if a.getLsbD 7 then 0x1b else 0)
def mulRec : Nat → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, _ => 0
  | n+1, a, b =>
    (if b.getLsbD 0 then a else 0) ^^^ mulRec n (xtime a) (b >>> 1)
def mul (a b : BitVec 8) := mulRec 8 a b
-- Seven squarings build powers 2, 4, ..., 128. Their product is x^254.
def invLoop : Nat → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, acc => acc
  | n+1, a, acc =>
    let s := mul a a
    invLoop n s (mul acc s)
def rol (a : BitVec 8) (k : Nat) := (a <<< k) ||| (a >>> (8-k))
def fieldSbox (x : Nat) : Nat :=
  let a := invLoop 7 (BitVec.ofNat 8 x) 1
  (a ^^^ rol a 1 ^^^ rol a 2 ^^^ rol a 3 ^^^ rol a 4 ^^^ 0x63).toNat
end AES
