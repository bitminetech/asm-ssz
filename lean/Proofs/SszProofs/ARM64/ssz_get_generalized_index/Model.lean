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

/-- The loop state at `1:` (offset 2600). -/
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

/-- Where one model piece ends: back at `1:`, at `90:` (offset 3304), or at a refusal exit. -/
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
  if x5 = 8#64 then (Ps [2924, 2928], true)
  else if x5 = 4#64 then (Ps [2924, 2928, 2932, 2936], true)
  else (Ps [2924, 2928, 2932, 2936, 2940, 2944], decide (x5 = 6#64))

/-- `51:`: a list puts its data on the left of the length. -/
def t51 (list : Bool) (x1 x15 : BitVec 64) : List MEv × BitVec 64 × BitVec 64 :=
  if list then (Ps [2948, 2952], x1 ||| shift64 x15 .LSR 63, x15 <<< 1) else ([], x1, x15)

/-- The value of a splice of `x6` low bits (`x6` not 0): `mov x7, #64; sub; lsr; cmp; cset; orr x1; lsl; orr`. -/
def spl (x6 x8 x1 x15 : BitVec 64) : BitVec 64 × BitVec 64 :=
  (x1 ||| (if shift64 x15 .LSR (64#64 - x6).toNat = 0#64 then 0#64 else 1#64),
    shift64 x15 .LSL x6.toNat ||| x8)

/-- `52:`: splice the chunk `x8` below a tree of depth `x6`. -/
def t52 (x6 x8 x1 x15 : BitVec 64) : List MEv × BitVec 64 × BitVec 64 :=
  if x6 = 0#64 then (Ps [2956], x1, x15)
  else
    (Ps [2956, 2960, 2964, 2968, 2972, 2976, 2980, 2984, 2988],
      x1 ||| (if shift64 x15 .LSR (64#64 - x6).toNat = 0#64 then 0#64 else 1#64),
      shift64 x15 .LSL x6.toNat ||| x8)

/-- `50:` to the branch back to `1:`; `x16` becomes the current node. -/
def tail (x5 x6 x8 x16 : BitVec 64) (l : Lp) : List MEv × Out :=
  let a := t50 x5
  let b := t51 a.2 l.x1 l.x15
  let c := t52 x6 x8 b.2.1 b.2.2
  (a.1 ++ b.1 ++ c.1 ++ Ps [2992, 2996, 3000], .next ⟨c.2.1, l.x3, x16, l.x14 + 1#64, c.2.2⟩)

/-- The kind test of the length step. -/
def lenK (x5 : BitVec 64) : List MEv × Bool :=
  if x5 = 4#64 then (Ps [2636, 2640], true)
  else if x5 = 6#64 then (Ps [2636, 2640, 2644, 2648], true)
  else (Ps [2636, 2640, 2644, 2648, 2652, 2656], decide (x5 = 8#64))

/-- The length step from `2:` (offset 2660): it must be the last step. -/
def lenTail (K : Kc) (l : Lp) : List MEv × Out :=
  if l.x14 + 1#64 = K.x13 then
    (Ps [2660, 2664, 2668, 2672, 2676, 2680, 2684],
      .done ⟨l.x1 ||| shift64 l.x15 .LSR 63, l.x3, l.x11, l.x14, (l.x15 <<< 1) + 1#64⟩)
  else (Ps [2660, 2664, 2668], .fail 3336)

/-- The length step (`2:`) of a list kind. -/
def lenPath (K : Kc) (x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  let eK := lenK x5
  if eK.2 then pre eK.1 (lenTail K l) else (eK.1, .fail 3328)

/-- The step `SSZ_STEP_ACTIVE_FIELDS` (offset 2696, after the tests at 2688 and 2692): a container
with `chunks` = `SSZ_CHUNKS_SPINE`, then as the length step. -/
def actPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  if x5 = 9#64 then
    if (rd (l.x11 + 56#64)).toNat = 2 ^ 64 - 1 then
      pre [P 2696, P 2700, R 2704 (l.x11 + 56#64), P 2708, P 2712, P 2716] (lenTail K l)
    else ([P 2696, P 2700, R 2704 (l.x11 + 56#64), P 2708, P 2712], .fail 3328)
  else (Ps [2696, 2700], .fail 3328)

/-- A container field (offset 2764). -/
def fieldPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) : List MEv × Out :=
  if x7.toNat ≤ x4.toNat then (Ps [2764, 2768], .fail 3344)
  else
    let fa := K.x10 + ((rd (l.x11 + 16#64) + x4) <<< 5)
    pre ([P 2764, P 2768, P 2772, R 2776 (l.x11 + 16#64), P 2780, P 2784, R 2788 fa, P 2792, P 2796, P 2800])
      (tail x5 x6 x4 (K.x9 + rd fa * 72#64) l)

/-- The element node of a vector or list. -/
def vecEn (K : Kc) (rd : BitVec 64 → BitVec 64) (l : Lp) : BitVec 64 := K.x9 + rd (l.x11 + 16#64) * 72#64

/-- The item size: the SSZ size of a basic element, else 32. -/
def vecSz (rd : BitVec 64 → BitVec 64) (en : BitVec 64) : List MEv × BitVec 64 :=
  if (rd en).toNat ≤ 2 then ([R 2904 (en + 24#64)], rd (en + 24#64)) else ([], 32#64)

/-- A vector or list (offset 2876): the element node, its kind and size, the packed chunk. -/
def vecPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 : BitVec 64) (l : Lp) : List MEv × Out :=
  pre ([R 2876 (l.x11 + 16#64), P 2880, P 2884, R 2888 (vecEn K rd l), P 2892, P 2896, P 2900] ++
      (vecSz rd (vecEn K rd l)).1 ++ Ps [2908, 2912, 2916, 2920])
    (tail x5 x6 (packed x4 (vecSz rd (vecEn K rd l)).2) (vecEn K rd l) l)

/-- A position step in a node that is not a container (offset 2804). -/
def elemPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 x6 x7 : BitVec 64) (l : Lp) : List MEv × Out :=
  if x7.toNat ≤ x4.toNat then (Ps [2804, 2808], .fail 3352)
  else if x5 = 3#64 then
    pre (Ps [2804, 2808, 2812, 2816, 2828, 2832, 2836, 2840]) (tail x5 x6 (x4 >>> 5) l.x11 { l with x3 := 1#64 })
  else if x5 = 4#64 then
    pre (Ps [2804, 2808, 2812, 2816, 2820, 2824, 2828, 2832, 2836, 2840])
      (tail x5 x6 (x4 >>> 5) l.x11 { l with x3 := 1#64 })
  else if x5 = 5#64 then
    pre (Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848, 2860, 2864, 2868, 2872])
      (tail x5 x6 (x4 >>> 8) l.x11 { l with x3 := 1#64 })
  else if x5 = 6#64 then
    pre (Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848, 2852, 2856, 2860, 2864, 2868, 2872])
      (tail x5 x6 (x4 >>> 8) l.x11 { l with x3 := 1#64 })
  else
    pre (Ps [2804, 2808, 2812, 2816, 2820, 2824, 2844, 2848, 2852, 2856]) (vecPath K rd x4 x5 x6 l)

/-! ## The spine placement (offset 3004 to 3300) -/

/-- Label 66 (offset 3144): `while d < 64 and 2^d <= rem: rem -= 2^d, d += 2`, with `fuel` passes
at most. Returns the steps, `d` (X6) and `rem` (X8). -/
def spLoop : Nat → BitVec 64 → BitVec 64 → List MEv × BitVec 64 × BitVec 64
  | 0, x6, x8 => ([], x6, x8)
  | n + 1, x6, x8 =>
    if x6.toNat < 64 then
      if (shift64 1#64 .LSL x6.toNat).toNat ≤ x8.toNat then
        let r := spLoop n (x6 + 2#64) (x8 - shift64 1#64 .LSL x6.toNat)
        (Ps [3144, 3148, 3152, 3156, 3160, 3164, 3168, 3172, 3176] ++ r.1, r.2)
      else (Ps [3144, 3148, 3152, 3156, 3160, 3164], x6, x8)
    else (Ps [3144, 3148], x6, x8)

/-- `k + 1` (X5) and the bits `k` ones and a zero (X4), from `d` (X6): offsets 3180 to 3200. -/
def spK (d : BitVec 64) : BitVec 64 × BitVec 64 :=
  (d >>> 1 + 1#64, ((shift64 1#64 .LSL (d >>> 1).toNat) - 1#64) <<< 1)

/-- Offsets 3204 to 3232: splice the `k + 1` bits below the index. -/
def spB (d x1 x15 : BitVec 64) : BitVec 64 × BitVec 64 := spl (spK d).1 (spK d).2 x1 x15

/-- Offsets 3236 to 3288: splice the `d` low bits of `rem`; `d = 64` only sets the overflow. -/
def spD (d rem x1 x15 : BitVec 64) : List MEv × BitVec 64 × BitVec 64 :=
  if d = 0#64 then ([P 3236], x1, x15)
  else if d.toNat < 64 then
    (Ps [3236, 3240, 3244, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288], spl d rem x1 x15)
  else (Ps [3236, 3240, 3244, 3248, 3252, 3256], x1 ||| 1#64, x15)

/-- The index and overflow registers after the spine bits (label 65 to 69), from the chunk `x8`. -/
def spVal (x8 x1 x15 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let lp := spLoop 33 0#64 x8
  let b := spB lp.2.1 (x1 ||| shift64 x15 .LSR 63) (x15 <<< 1)
  let c := spD lp.2.1 lp.2.2 b.1 b.2
  (c.2.1, c.2.2)

/-- Label 65 to the branch back to `1:` (offset 3132): the chunk `x8` goes on the spine; `x16`
becomes the current node. -/
def sp65 (x8 x16 : BitVec 64) (l : Lp) : List MEv × Out :=
  let lp := spLoop 33 0#64 x8
  let b := spB lp.2.1 (l.x1 ||| shift64 l.x15 .LSR 63) (l.x15 <<< 1)
  let c := spD lp.2.1 lp.2.2 b.1 b.2
  (Ps [3132, 3136, 3140] ++ lp.1 ++
      Ps [3180, 3184, 3188, 3192, 3196, 3200, 3204, 3208, 3212, 3216, 3220, 3224, 3228, 3232] ++ c.1 ++
      Ps [3292, 3296, 3300],
    .next ⟨(spVal x8 l.x1 l.x15).1, l.x3, x16, l.x14 + 1#64, (spVal x8 l.x1 l.x15).2⟩)

/-- The item size of a progressive list: the SSZ size of a basic element, else 32. -/
def spSz (rd : BitVec 64 → BitVec 64) (en : BitVec 64) : List MEv × BitVec 64 :=
  if (rd en).toNat ≤ 2 then ([R 3112 (en + 24#64)], rd (en + 24#64)) else ([], 32#64)

/-- A progressive container field (offset 3012, after the kind test): the chunk is `flags >> 8`
of the field record. -/
def spCont (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 : BitVec 64) (l : Lp) : List MEv × Out :=
  if (rd (l.x11 + 8#64)).toNat ≤ x4.toNat then
    ([R 3012 (l.x11 + 8#64), P 3016, P 3020], .fail 3344)
  else
    let fa := K.x10 + ((rd (l.x11 + 16#64) + x4) <<< 5)
    pre [R 3012 (l.x11 + 8#64), P 3016, P 3020, R 3024 (l.x11 + 16#64), P 3028, P 3032,
        R 3036 (fa + 24#64), P 3040, R 3044 fa, P 3048, P 3052, P 3056]
      (sp65 (rd (fa + 24#64) >>> 8) (K.x9 + rd fa * 72#64) l)

/-- A progressive bit list (offset 3068): the chunk is `step >> 8`, the path goes inside a bit. -/
def spBits (x4 : BitVec 64) (l : Lp) : List MEv × Out :=
  pre (Ps [3068, 3072, 3076, 3080]) (sp65 (x4 >>> 8) l.x11 { l with x3 := 1#64 })

/-- A progressive list (offset 3084): the packed chunk or the element's index. -/
def spList (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 : BitVec 64) (l : Lp) : List MEv × Out :=
  pre ([R 3084 (l.x11 + 16#64), P 3088, P 3092, R 3096 (vecEn K rd l), P 3100, P 3104, P 3108] ++
      (spSz rd (vecEn K rd l)).1 ++ Ps [3116, 3120, 3124, 3128])
    (sp65 (packed x4 (spSz rd (vecEn K rd l)).2) (vecEn K rd l) l)

/-- A position step in a node with `chunks` = `SSZ_CHUNKS_SPINE` (offset 3004): no position limit. -/
def spinePath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  pre (Ps [3004, 3008])
    (if x5 = 9#64 then spCont K rd x4 l
    else pre (Ps [3060, 3064]) (if x5 = 6#64 then spBits x4 l else spList K rd x4 l))

/-- A position step (`10:`, offset 2720): the node's chunks, then the spine, or depth, length and kind. -/
def posPath (K : Kc) (rd : BitVec 64 → BitVec 64) (x4 x5 : BitVec 64) (l : Lp) : List MEv × Out :=
  if (rd (l.x11 + 56#64)).toNat = 2 ^ 64 - 1 then
    pre [R 2720 (l.x11 + 56#64), P 2724, P 2728] (spinePath K rd x4 x5 l)
  else
    let x6 := dep (rd (l.x11 + 56#64))
    let x7 := rd (l.x11 + 8#64)
    pre ([R 2720 (l.x11 + 56#64), P 2724, P 2728, P 2732, P 2736, P 2740, P 2744, P 2748,
        R 2752 (l.x11 + 8#64), P 2756, P 2760])
      (if x5 = 9#64 then fieldPath K rd x4 x5 x6 x7 l else elemPath K rd x4 x5 x6 x7 l)

/-- One pass of the loop from `1:` (offset 2600). -/
def iter (K : Kc) (rd : BitVec 64 → BitVec 64) (l : Lp) : List MEv × Out :=
  if K.x13.toNat ≤ l.x14.toNat then (Ps [2600, 2604], .done l)
  else
    let a4 := K.x12 + (l.x14 <<< 3)
    if l.x3 = 0#64 then
      let x5 := rd l.x11
      if x5.toNat ≤ 2 then (Ps [2600, 2604] ++ [R 2608 a4, P 2612, R 2616 l.x11, P 2620, P 2624], .fail 3320)
      else
        pre (Ps [2600, 2604] ++ [R 2608 a4, P 2612, R 2616 l.x11, P 2620, P 2624, P 2628, P 2632])
          (if (rd a4).toNat = 2 ^ 64 - 1 then lenPath K x5 l
          else pre (Ps [2688, 2692])
            (if (rd a4).toNat = 2 ^ 64 - 2 then actPath K rd x5 l else posPath K rd (rd a4) x5 l))
    else (Ps [2600, 2604] ++ [R 2608 a4, P 2612], .fail 3320)

/-- The loop from `1:` with `fuel` passes at most: the steps, and where it leaves. -/
def loop (K : Kc) (rd : BitVec 64 → BitVec 64) : Nat → Lp → List MEv × Out
  | 0, _ => ([], .fail 0)
  | fuel + 1, l =>
    match iter K rd l with
    | (e, .next l') => pre e (loop K rd fuel l')
    | res => res

/-- The prologue (offset 2544 to 2596) from X0 = `type`, X1 = `path`. -/
def proEvs (x0 x1 : BitVec 64) : List MEv :=
  [R 2544 (x0 + 8#64), P 2548, R 2552 (x0 + 24#64), P 2556, R 2560 (x0 + 40#64), P 2564, P 2568,
    R 2572 (x1 + 8#64), P 2576, R 2580 (x1 + 16#64), P 2584, P 2588, P 2592, P 2596]

def proK (rd : BitVec 64 → BitVec 64) (x0 x1 : BitVec 64) : Kc :=
  ⟨x0 + rd (x0 + 8#64), x0 + rd (x0 + 24#64), x1 + rd (x1 + 8#64), rd (x1 + 16#64)⟩

def proL (rd : BitVec 64 → BitVec 64) (x0 : BitVec 64) : Lp :=
  ⟨0#64, 0#64, (x0 + rd (x0 + 8#64)) + rd (x0 + 40#64) * 72#64, 0#64, 1#64⟩

/-- The status of a refusal exit. -/
def failStatus (o : Nat) : BitVec 64 :=
  if o = 3320 then 18#64 else if o = 3328 then 19#64 else if o = 3336 then 20#64
  else if o = 3344 then 21#64 else if o = 3352 then 22#64 else 0#64

end Ssz.ARM64.ssz_get_generalized_index
