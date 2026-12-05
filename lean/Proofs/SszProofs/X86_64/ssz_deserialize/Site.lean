import SszProofs.X86_64.ssz_deserialize.PreCall2

/-! The two DE_TOP sites of `ssz_deserialize`: the measuring pass (code at 0x88 to 0x171, shift
`o = 0`) and the writing pass (code at 0x1d2 to 0x2ba, shift `o = 0x147`). A site holds the
listed blocks of the generic pieces `top_piece`, `fix_pre`, `var_pre`. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )
open X86 Ssz.X86_64 Machine MerkleRec

theorem l_zero15_r : listed dsr 0x88 [zeroR15] = true := by decide +kernel
theorem l_topT_r : listed dsr 0x8b topT = true := by decide +kernel

/-- The measuring pass. -/
def topSite1 : TopSite dsr 0 where
  member := by simp [routines]
  l_top := l_topT_r
  l_je := l_je_r
  var_lt := by decide +kernel
  je_t := by decide

/-- The writing pass. -/
def topSite2 : TopSite dsr 0x147 where
  member := by simp [routines]
  l_top := l_top2_r
  l_je := l_je2_r
  var_lt := by decide +kernel
  je_t := by decide

def preSite1 : PreSite dsr 0 where
  member := by simp [routines]
  l_fixB := l_fixB_r
  l_varB := l_varB_r

def preSite2 : PreSite dsr 0x147 where
  member := by simp [routines]
  l_fixB := l_fixB2_r
  l_varB := l_varB2_r

end Ssz.X86_64.ssz_deserialize
