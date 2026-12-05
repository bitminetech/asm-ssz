import SszReference.Layout.Value
import EthLib.Serialization.Ssz.Codec.Serialize

/-!
The canonical in-memory image of an EthLib value: the bytes that
serialization.md says `ssz_deserialize` builds.

- The parts follow the fixed fields, in field order, with no room.
- Each part starts at a multiple of 8 from the value start; so does each nested value.
- A nested value's size header is its size, a multiple of 8.
- Padding bytes are 0.

An `Image` pairs the bytes with a mask: `true` marks a byte that holds data,
a size header, a `PartRef` or a field; `false` marks padding and the unused
room up to a multiple of 8. A caller's value at `SSZ_FORM_TOP` keeps its own
size header, which the image marks as not written.
-/
namespace Ssz.Layout

open EthLib.Serialization.Ssz

structure Image where
  bytes : ByteArray
  written : Array Bool
  deriving DecidableEq, Inhabited

namespace Image

def zeros (n : Nat) : Image := ⟨⟨Array.replicate n 0⟩, Array.replicate n false⟩

def data (b : ByteArray) : Image := ⟨b, Array.replicate b.size true⟩

def size (img : Image) : Nat := img.bytes.size

def append (a b : Image) : Image := ⟨a.bytes ++ b.bytes, a.written ++ b.written⟩

/-- Pad with unwritten zero bytes up to a multiple of 8. -/
def pad8 (img : Image) : Image := img.append (zeros (roundUp8 img.size - img.size))

/-- Overwrite bytes from `off` with written data. -/
def place (img : Image) (off : Nat) (src : ByteArray) : Image :=
  ⟨img.bytes.extract 0 off ++ src ++ img.bytes.extract (off + src.size) img.size,
    img.written.extract 0 off ++ Array.replicate src.size true ++ img.written.extract (off + src.size) img.size⟩

/-- Overwrite bytes from `off` with another image. -/
def placeImage (img : Image) (off : Nat) (src : Image) : Image :=
  ⟨img.bytes.extract 0 off ++ src.bytes ++ img.bytes.extract (off + src.size) img.size,
    img.written.extract 0 off ++ src.written ++ img.written.extract (off + src.size) img.size⟩

def concat (imgs : List Image) : Image := imgs.foldl append (zeros 0)

end Image

/-- The 16-byte `PartRef`. -/
def partRefBytes (off count : Nat) : ByteArray := u64Bytes off ++ u64Bytes count

mutual

/-- In-place image of fixed-size node `i` holding `v`: `mem_size` bytes. -/
def fixedImage (D : Descriptor) : Nat → Nat → Value → Option Image
  | 0, _, _ => none
  | fuel + 1, i, v => do
    let n ← D.node? i
    if n.sszSize = 0 then none
    else match v with
      | .uint x => if n.kind = kindUint then pure (.data (uintBytes n.length x)) else none
      | .bool b => if n.kind = kindBoolean then pure (.data ⟨#[if b then 1 else 0]⟩) else none
      | .bytes b => if n.kind = kindByteVector then pure (.data b) else none
      | .bits bs =>
        if n.kind = kindBitVector then pure (.data (packBits bs ((n.length + 7) / 8))) else none
      | .seq vs =>
        if n.kind = kindVector then do
          let imgs ← vs.mapM fun x => fixedImage D fuel n.element x
          pure (Image.concat imgs)
        else if n.kind = kindContainer then do
          let fs ← D.fieldsOf n
          let imgs ← (fs.zip vs).mapM fun (f, x) => do
            let img ← fixedImage D fuel f.node x
            pure (f.memOffset, img)
          pure (imgs.foldl (fun acc (off, img) => acc.placeImage off img) (Image.zeros n.memSize))
        else none
      | .union _ _ => none

/-- The entries of variable-size node `i` holding `v`, as one part (not padded), and
the entry count its `PartRef` holds. -/
def partImage (D : Descriptor) : Nat → Nat → Value → Option (Image × Nat)
  | 0, _, _ => none
  | fuel + 1, i, v => do
    let n ← D.node? i
    if n.sszSize ≠ 0 then none
    else if n.kind = kindByteList then
      match v with | .bytes b => pure (.data b, b.size) | _ => none
    else if n.kind = kindBitList then
      match v with | .bits bs => pure (.data (packBits bs ((bs.size + 7) / 8)), bs.size) | _ => none
    else if n.kind = kindList ∨ n.kind = kindVector then
      match v with
      | .seq vs => do
        let e ← D.node? n.element
        if e.sszSize ≠ 0 then
          let imgs ← vs.mapM fun x => fixedImage D fuel n.element x
          pure (Image.concat imgs, vs.length)
        else
          let imgs ← vs.mapM fun x => varImage D fuel n.element x
          pure (Image.concat imgs, vs.length)
      | _ => none
    else if n.kind = kindContainer then do
      let img ← varImage D fuel i v
      pure (img, 1)
    else none

/-- Image of a value of variable-size node `i` with its size header (a nested value):
fixed fields, then each part from a multiple of 8, in field order. -/
def varImage (D : Descriptor) : Nat → Nat → Value → Option Image
  | 0, _, _ => none
  | fuel + 1, i, v => do
    let n ← D.node? i
    if n.sszSize ≠ 0 then none
    else
      let body ← if n.kind = kindContainer then
          match v with
          | .seq vs => do
            let fs ← D.fieldsOf n
            (fs.zip vs).foldlM (fun (acc : Image) (f, x) => do
              let c ← D.node? f.node
              if c.sszSize ≠ 0 then
                let img ← fixedImage D fuel f.node x
                pure (acc.placeImage f.memOffset img)
              else
                let (part, count) ← partImage D fuel f.node x
                let start := acc.size
                pure ((acc.place f.memOffset (partRefBytes start count)).append part).pad8)
              (Image.zeros n.valueFixed)
          | _ => none
        else do
          let (part, count) ← partImage D fuel i v
          pure (((Image.zeros n.valueFixed).place 8 (partRefBytes n.valueFixed count)).append part).pad8
      pure (body.place 0 (u64Bytes body.size))

end

/-- The image of the caller's value of node `i` (`SSZ_FORM_TOP`): in-place storage of
a fixed-size type, or a value whose size header the caller keeps. -/
def topImage (D : Descriptor) (i : Nat) (v : Value) : Option Image := do
  let n ← D.node? i
  if n.sszSize ≠ 0 then fixedImage D (valueFuel D) i v
  else
    let img ← varImage D (valueFuel D) i v
    pure ⟨img.bytes, img.written.set! 0 false |>.set! 1 false |>.set! 2 false |>.set! 3 false
      |>.set! 4 false |>.set! 5 false |>.set! 6 false |>.set! 7 false⟩

/-- The size of the value `ssz_deserialize` builds: `mem_size` for a fixed-size type,
else the image size. -/
def topImageSize (D : Descriptor) (i : Nat) (v : Value) : Option Nat :=
  (topImage D i v).map (·.size)

/-- Memory holds an image's written bytes at `a`. -/
def HoldsWritten (m : Crypto.Baseline.Memory) (a : Nat) (img : Image) : Prop :=
  ∀ k, k < img.size → img.written[k]?.getD false = true → byteAt m (a + k) = img.bytes[k]!

/-- Memory holds every byte of an image at `a`, padding included. -/
def HoldsImage (m : Crypto.Baseline.Memory) (a : Nat) (img : Image) : Prop :=
  ∀ k, k < img.size → byteAt m (a + k) = img.bytes[k]!

end Ssz.Layout
