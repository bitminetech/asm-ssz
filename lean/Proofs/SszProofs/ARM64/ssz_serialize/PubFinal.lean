import SszProofs.ARM64.ssz_serialize.PubMain
import SszProofs.ARM64.ssz_serialize_size.PubBridge

/-! `ssz_serialize`'s public trace from `ssz_encode_value`'s at `RdN` (`EncPubRdN`). -/

namespace Ssz.ARM64.ssz_serialize

open Ssz.Contract.Serialize
open Ssz.ARM64.ssz_serialize_size (EncPubRdN encPubN_of EncEqual)

theorem public_trace_of_rdN (hEnc : EncEqual) (hPub : EncPubRdN) : spec.PublicTrace machine :=
  public_trace_of_enc hEnc (encPubN_of hPub)

end Ssz.ARM64.ssz_serialize
