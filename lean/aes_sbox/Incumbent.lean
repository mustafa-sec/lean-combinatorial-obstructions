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

namespace Instance
open AES
def inputs : Array (BitVec 256) := #[77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480]
def target : List (BitVec 256) := [35786916000561020994687835289264802905573170905411030806437744321052715806445, 90661500492726238137954243780485978051847819462357341667616540301126215662717, 77899781555780712087428354663863749943532708844197633240336902023440281154758, 35559311863511561256827396651372830020175901408093338897568891125994138458218, 109489108607595781312426439679406048131202684847580869272659506983986888487198, 38309275497691878710385633523723891673218419953732090497659051795407626100095, 15323369045976443439856209982224167514215760807664173309615823936865032844543, 37187919993720582648705706327880932966572362584316185631786642093119712489616]
def fips : Array Nat := #[99, 124, 119, 123, 242, 107, 111, 197, 48, 1, 103, 43, 254, 215, 171, 118, 202, 130, 201, 125, 250, 89, 71, 240, 173, 212, 162, 175, 156, 164, 114, 192, 183, 253, 147, 38, 54, 63, 247, 204, 52, 165, 229, 241, 113, 216, 49, 21, 4, 199, 35, 195, 24, 150, 5, 154, 7, 18, 128, 226, 235, 39, 178, 117, 9, 131, 44, 26, 27, 110, 90, 160, 82, 59, 214, 179, 41, 227, 47, 132, 83, 209, 0, 237, 32, 252, 177, 91, 106, 203, 190, 57, 74, 76, 88, 207, 208, 239, 170, 251, 67, 77, 51, 133, 69, 249, 2, 127, 80, 60, 159, 168, 81, 163, 64, 143, 146, 157, 56, 245, 188, 182, 218, 33, 16, 255, 243, 210, 205, 12, 19, 236, 95, 151, 68, 23, 196, 167, 126, 61, 100, 93, 25, 115, 96, 129, 79, 220, 34, 42, 144, 136, 70, 238, 184, 20, 222, 94, 11, 219, 224, 50, 58, 10, 73, 6, 36, 92, 194, 211, 172, 98, 145, 149, 228, 121, 231, 200, 55, 109, 141, 213, 78, 169, 108, 86, 244, 234, 101, 122, 174, 8, 186, 120, 37, 46, 28, 166, 180, 198, 232, 221, 116, 31, 75, 189, 139, 138, 112, 62, 181, 102, 72, 3, 246, 14, 97, 53, 87, 185, 134, 193, 29, 158, 225, 248, 152, 17, 105, 217, 142, 148, 155, 30, 135, 233, 206, 85, 40, 223, 140, 161, 137, 13, 191, 230, 66, 104, 65, 153, 45, 15, 176, 84, 187, 22]
def gates : List Gate := [⟨.xor, 0, 3⟩,
⟨.xor, 0, 5⟩,
⟨.xor, 6, 9⟩,
⟨.xor, 2, 8⟩,
⟨.xor, 6, 11⟩,
⟨.xor, 1, 12⟩,
⟨.xor, 10, 13⟩,
⟨.xor, 8, 14⟩,
⟨.xor, 7, 12⟩,
⟨.xor, 15, 16⟩,
⟨.xor, 4, 10⟩,
⟨.xor, 17, 18⟩,
⟨.xnor, 0, 19⟩,
⟨.xnor, 6, 20⟩,
⟨.and, 9, 21⟩,
⟨.and, 3, 15⟩,
⟨.xor, 22, 23⟩,
⟨.and, 11, 20⟩,
⟨.xor, 15, 21⟩,
⟨.xor, 7, 26⟩,
⟨.and, 19, 27⟩,
⟨.xnor, 18, 28⟩,
⟨.xnor, 25, 29⟩,
⟨.xor, 24, 30⟩,
⟨.and, 14, 16⟩,
⟨.xnor, 5, 32⟩,
⟨.and, 10, 12⟩,
⟨.xnor, 33, 34⟩,
⟨.xor, 30, 35⟩,
⟨.and, 31, 36⟩,
⟨.xnor, 20, 37⟩,
⟨.xor, 8, 32⟩,
⟨.and, 7, 13⟩,
⟨.xor, 39, 40⟩,
⟨.and, 0, 17⟩,
⟨.xor, 25, 42⟩,
⟨.xor, 41, 43⟩,
⟨.xor, 23, 38⟩,
⟨.xnor, 33, 39⟩,
⟨.and, 26, 46⟩,
⟨.xnor, 43, 47⟩,
⟨.xnor, 45, 48⟩,
⟨.and, 44, 49⟩,
⟨.xnor, 31, 50⟩,
⟨.and, 44, 51⟩,
⟨.xor, 36, 52⟩,
⟨.and, 49, 53⟩,
⟨.xnor, 51, 54⟩,
⟨.and, 53, 55⟩,
⟨.xnor, 54, 56⟩,
⟨.xnor, 44, 57⟩,
⟨.xor, 53, 58⟩,
⟨.xor, 55, 59⟩,
⟨.and, 56, 60⟩,
⟨.xor, 49, 61⟩,
⟨.xor, 58, 62⟩,
⟨.and, 38, 63⟩,
⟨.and, 13, 55⟩,
⟨.xor, 55, 62⟩,
⟨.xor, 53, 66⟩,
⟨.and, 0, 67⟩,
⟨.xor, 65, 68⟩,
⟨.and, 14, 66⟩,
⟨.xor, 69, 70⟩,
⟨.xor, 64, 71⟩,
⟨.and, 7, 55⟩,
⟨.and, 15, 53⟩,
⟨.and, 26, 59⟩,
⟨.xnor, 74, 75⟩,
⟨.and, 16, 66⟩,
⟨.xnor, 76, 77⟩,
⟨.xnor, 73, 78⟩,
⟨.xor, 72, 79⟩,
⟨.and, 17, 67⟩,
⟨.and, 12, 62⟩,
⟨.xor, 73, 82⟩,
⟨.xnor, 81, 83⟩,
⟨.and, 27, 60⟩,
⟨.xnor, 84, 85⟩,
⟨.and, 9, 58⟩,
⟨.and, 21, 58⟩,
⟨.xnor, 75, 88⟩,
⟨.xor, 72, 89⟩,
⟨.and, 11, 63⟩,
⟨.xnor, 85, 91⟩,
⟨.xnor, 89, 92⟩,
⟨.and, 3, 53⟩,
⟨.xor, 93, 94⟩,
⟨.xnor, 90, 95⟩,
⟨.xnor, 87, 96⟩,
⟨.and, 10, 62⟩,
⟨.xnor, 97, 98⟩,
⟨.xnor, 69, 99⟩,
⟨.xor, 71, 76⟩,
⟨.xor, 93, 101⟩,
⟨.xor, 83, 90⟩,
⟨.and, 46, 59⟩,
⟨.xnor, 95, 104⟩,
⟨.xnor, 68, 105⟩,
⟨.and, 19, 60⟩,
⟨.xor, 97, 107⟩]
def outs : List Nat := [80, 79, 86, 100, 102, 103, 106, 108]
theorem valid_wiring : legal gates outs = true := by decide +kernel
theorem score : gates.length = 101 := by decide +kernel
theorem threshold : gates.length ≤ 101 := by decide +kernel
theorem input_encoding : ∀ x : Fin 256, byte inputs.toList x.val = x.val := by decide +kernel
theorem expected : ∀ x : Fin 256, byte target x.val = fips[x.val]! := by decide +kernel
theorem table_from_field : ∀ x : Fin 256, fips[x.val]! = fieldSbox x.val := by decide +kernel
theorem circuit_columns : columns (run inputs gates) outs = target := by decide +kernel
theorem fips197 (x : Fin 256) : byte (columns (run inputs gates) outs) x.val = fips[x.val]! := by
  rw [circuit_columns]
  exact expected x
theorem fips197_field (x : Fin 256) : byte (columns (run inputs gates) outs) x.val = fieldSbox x.val :=
  (fips197 x).trans (table_from_field x)
#print axioms fips197_field
#print axioms fips197
#print axioms threshold
end Instance
