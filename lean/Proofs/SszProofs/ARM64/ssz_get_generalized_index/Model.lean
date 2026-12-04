import SszProofs.ARM64.ssz_get_generalized_index.Arith

/-!
A pure model of `ssz_get_generalized_index` on ARM64 at the level of its live
registers: the loop state `Lp` (X1, X3, X11, X14, X15), the loop constants
`Kc` (X9, X10, X12, X13), and the 64-bit loads through a read function `rd`.
Each step names its text offset and its load address, so the model fixes the
event list of the call (`evs`). Values keep the forms the instruction lemmas of
`Step` produce, after the rewrites of `Arith`.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64

/-- A model step: its text offset and its load address, if it loads. -/
abbrev MEv := Nat × Option (BitVec 64)

def P (o : Nat) : MEv := (o, none)
def R (o : Nat) (a : BitVec 64) : MEv := (o, some a)
def Ps (os : List Nat) : List MEv := os.map P

def toEv (C : Ctx) (e : MEv) : Event :=
  match e.2 with
  | none => pl C e.1
  | some a => ld C e.1 a

def evs (C : Ctx) (xs : List MEv) : List Event := xs.map (toEv C)

/-- The load addresses of model steps. -/
def loads (xs : List MEv) : List (BitVec 64) := xs.filterMap (·.2)

/-- The loop state at `1:` (offset 6760). -/
structure Lp where
  x1 : BitVec 64
  x3 : BitVec 64
  x11 : BitVec 64
  x14 : BitVec 64
  x15 : BitVec 64

/-- The loop constants: nodes, fields, steps, count. -/
structure Kc where
  x9 : BitVec 64
  x10 : BitVec 64
  x12 : BitVec 64
  x13 : BitVec 64

/-- Where one model piece ends: back at `1:`, at `90:` (offset 7124), or at a refusal exit. -/
inductive Out where
  | next (l : Lp)
  | done (l : Lp)
  | fail (o : Nat)

def pre (e : List MEv) (res : List MEv × Out) : List MEv × Out := (e ++ res.1, res.2)

/-- `ldr x6, chunks; subs; csel; clz; mov x7, #64; sub`: the tree depth. -/
def dep (c : BitVec 64) : BitVec 64 :=
  64#64 - BitVec.ofNat 64 (countLeadingZeros (if c.toNat < 1 then 0#64 else c - 1#64))

/-- `mul; umulh; lsr #5; orr lsl #59`: bits 5 to 68 of the 128-bit product. -/
def packed (x4 x7 : BitVec 64) : BitVec 64 :=
  (x4 * x7) >>> 5 ||| shift64 ((((x4.zeroExtend 128) * (x7.zeroExtend 128)) >>> 64).truncate 64) .LSL 59

/-- `50:`: whether the node is a list. -/
def t50 (x5 : BitVec 64) : List MEv × Bool :=
  if x5 = 8#64 then (Ps [7044, 7048], true)
  else if x5 = 4#64 then (Ps [7044, 7048, 7052, 7056], true)
  else (Ps [7044, 7048, 7052, 7056, 7060, 7064], decide (x5 = 6#64))

/-- `51:`: a list puts its data on the left of the length. -/
def t51 (list : Bool) (x1 x15 : BitVec 64) : List MEv × BitVec 64 × BitVec 64 :=
  if list then (Ps [7068, 7072], x1 ||| shift64 x15 .LSR 63, x15 <<< 1) else ([], x1, x15)

/-- `52:`: splice the chunk `x8` below a tree of depth `x6`. -/
def t52 (x6 x8 x1 x15 : BitVec 64) : List MEv × BitVec 64 × BitVec 64 :=
  if x6 = 0#64 then (Ps [7076], x1, x15)
  else
    (Ps [7076, 7080, 7084, 7088, 7092, 7096, 7100, 7104, 7108],
      x1 ||| (if shift64 x15 .LSR (64#64 - x6).toNat = 0#64 then 0#64 else 1#64),
      shift64 x15 .LSL x6.toNat ||| x8)

/-- `50:` to the branch back to `1:`; `x16` becomes the current node. -/
def tail (x5 x6 x8 x16 : BitVec 64) (l : Lp) : List MEv × Out :=
  let a := t50 x5
  let b := t51 a.2 l.x1 l.x15
  let c := t52 x6 x8 b.2.1 b.2.2
  (a.1 ++ b.1 ++ c.1 ++ Ps [7112, 7116, 7120], .next ⟨c.2.1, l.x3, x16, l.x14 + 1#64, c.2.2⟩)

/-- The kind test of the length step. -/
def lenK (x5 : BitVec 64) : List MEv × Bool :=
  if x5 = 4#64 then (Ps [6796, 6800], true)
  else if x5 = 6#64 then (Ps [6796, 6800, 6804, 6808], true)
  else (Ps [6796, 6800, 6804, 6808, 6812, 6816], decide (x5 = 8#64))

/-- The length step (`2:`): a list kind, and it must be the last step. -/
def lenPath (K : Kc) (x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  let eK := lenK x5
  if eK.2 then
    if l.x14 + 1#64 = K.x13 then
      (eK.1 ++ Ps [6820, 6824, 6828, 6832, 6836, 6840, 6844],
        .done ⟨l.x1 ||| shift64 l.x15 .LSR 63, l.x3, l.x11, l.x14, (l.x15 <<< 1) + 1#64⟩)
    else (eK.1 ++ Ps [6820, 6824, 6828], .fail 7156)
  else (eK.1, .fail 7148)

/-- A container field (offset 6884). -/
def fieldPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) : List MEv × Out :=
  if x7.toNat ≤ x4.toNat then (Ps [6884, 6888], .fail 7164)
  else
    let fa := K.x10 + ((rd (l.x11 + 16#64) + x4) <<< 5)
    pre ([P 6884, P 6888, P 6892, R 6896 (l.x11 + 16#64), P 6900, P 6904, R 6908 fa, P 6912, P 6916, P 6920])
      (tail x5 x6 x4 (K.x9 + rd fa * 72#64) l)

/-- The element node of a vector or list. -/
def vecEn (K : Kc) (rd : BitVec 64 → BitVec 64) (l : Lp) : BitVec 64 := K.x9 + rd (l.x11 + 16#64) * 72#64

/-- The item size: the SSZ size of a basic element, else 32. -/
def vecSz (rd : BitVec 64 → BitVec 64) (en : BitVec 64) : List MEv × BitVec 64 :=
  if (rd en).toNat ≤ 2 then ([R 7024 (en + 24#64)], rd (en + 24#64)) else ([], 32#64)

/-- A vector or list (offset 6996): the element node, its kind and size, the packed chunk. -/
def vecPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 : BitVec 64) (l : Lp) : List MEv × Out :=
  pre ([R 6996 (l.x11 + 16#64), P 7000, P 7004, R 7008 (vecEn K rd l), P 7012, P 7016, P 7020] ++
      (vecSz rd (vecEn K rd l)).1 ++ Ps [7028, 7032, 7036, 7040])
    (tail x5 x6 (packed x4 (vecSz rd (vecEn K rd l)).2) (vecEn K rd l) l)

/-- A position step in a node that is not a container (offset 6924). -/
def elemPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) : List MEv × Out :=
  if x7.toNat ≤ x4.toNat then (Ps [6924, 6928], .fail 7172)
  else if x5 = 3#64 then
    pre (Ps [6924, 6928, 6932, 6936, 6948, 6952, 6956, 6960]) (tail x5 x6 (x4 >>> 5) l.x11 { l with x3 := 1#64 })
  else if x5 = 4#64 then
    pre (Ps [6924, 6928, 6932, 6936, 6940, 6944, 6948, 6952, 6956, 6960])
      (tail x5 x6 (x4 >>> 5) l.x11 { l with x3 := 1#64 })
  else if x5 = 5#64 then
    pre (Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968, 6980, 6984, 6988, 6992])
      (tail x5 x6 (x4 >>> 8) l.x11 { l with x3 := 1#64 })
  else if x5 = 6#64 then
    pre (Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968, 6972, 6976, 6980, 6984, 6988, 6992])
      (tail x5 x6 (x4 >>> 8) l.x11 { l with x3 := 1#64 })
  else
    pre (Ps [6924, 6928, 6932, 6936, 6940, 6944, 6964, 6968, 6972, 6976]) (vecPath K rd x4 x5 x6 l)

/-- A position step (`10:`, offset 6848): depth, length, then by kind. -/
def posPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  let x6 := dep (rd (l.x11 + 56#64))
  let x7 := rd (l.x11 + 8#64)
  pre ([R 6848 (l.x11 + 56#64), P 6852, P 6856, P 6860, P 6864, P 6868, R 6872 (l.x11 + 8#64), P 6876, P 6880])
    (if x5 = 9#64 then fieldPath K rd x4 x5 x6 x7 l else elemPath K rd x4 x5 x6 x7 l)

/-- One pass of the loop from `1:` (offset 6760). -/
def iter (K : Kc) (rd : BitVec 64 → BitVec 64) (l : Lp) : List MEv × Out :=
  if K.x13.toNat ≤ l.x14.toNat then (Ps [6760, 6764], .done l)
  else
    let a4 := K.x12 + (l.x14 <<< 3)
    if l.x3 = 0#64 then
      let x5 := rd l.x11
      if x5.toNat ≤ 2 then (Ps [6760, 6764] ++ [R 6768 a4, P 6772, R 6776 l.x11, P 6780, P 6784], .fail 7140)
      else
        pre (Ps [6760, 6764] ++ [R 6768 a4, P 6772, R 6776 l.x11, P 6780, P 6784, P 6788, P 6792])
          (if (rd a4).toNat = 2 ^ 64 - 1 then lenPath K x5 l else posPath K rd (rd a4) x5 l)
    else (Ps [6760, 6764] ++ [R 6768 a4, P 6772], .fail 7140)

/-- The loop from `1:` with `fuel` passes at most: the steps, and where it leaves. -/
def loop (K : Kc) (rd : BitVec 64 → BitVec 64) : Nat → Lp → List MEv × Out
  | 0, _ => ([], .fail 0)
  | fuel + 1, l =>
    match iter K rd l with
    | (e, .next l') => pre e (loop K rd fuel l')
    | res => res

/-- The prologue (offset 6704 to 6756) from X0 = `type`, X1 = `path`. -/
def proEvs (x0 x1 : BitVec 64) : List MEv :=
  [R 6704 (x0 + 8#64), P 6708, R 6712 (x0 + 24#64), P 6716, R 6720 (x0 + 40#64), P 6724, P 6728,
    R 6732 (x1 + 8#64), P 6736, R 6740 (x1 + 16#64), P 6744, P 6748, P 6752, P 6756]

def proK (rd : BitVec 64 → BitVec 64) (x0 x1 : BitVec 64) : Kc :=
  ⟨x0 + rd (x0 + 8#64), x0 + rd (x0 + 24#64), x1 + rd (x1 + 8#64), rd (x1 + 16#64)⟩

def proL (rd : BitVec 64 → BitVec 64) (x0 : BitVec 64) : Lp :=
  ⟨0#64, 0#64, (x0 + rd (x0 + 8#64)) + rd (x0 + 40#64) * 72#64, 0#64, 1#64⟩

/-- The status of a refusal exit. -/
def failStatus (o : Nat) : BitVec 64 :=
  if o = 7140 then 18#64 else if o = 7148 then 19#64 else if o = 7156 then 20#64
  else if o = 7164 then 21#64 else if o = 7172 then 22#64 else 0#64

end Ssz.ARM64.ssz_get_generalized_index
