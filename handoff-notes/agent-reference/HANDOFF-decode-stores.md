# Handoff: decode stores (Phase B) + entry + bounds
Build: scratchpad/ds/b.sh <Module> ; log scratchpad/ds/last.log.

## Done
- Contract/ssz_decode_value.lean entry: new LAST conjunct `∃ d, (D m a).descOf (nodeIndex m a) = some d ∧ d.wellFormed = .ok ()` + doc line; CHANGES.md row.
- DecodeWalkLink.DecodeComposes: + form hyp (inlined FormOk) + wellFormed hyp; result_of_walk_decodeValue updated. Phase A rebuilt OK.
- DecodeStoresBase (BUILT): cell/imgT/W/Good/Realizes; cell_{zeros,data,append,place,placeImage,pad8}, good_*, lastStore_append, realizes_{nil,append,single,congr}, holdsWritten_of, getD_of.
- DecodeStoresDefs (BUILT): partT, SRes, SOk (adds hyp s.p+16 ≤ st.next for place var), sOk_zero, img*_uniq, store_writes.
- DecodeStoresLeaf (BUILT): decLeaf_writes, leaf_sres, deser_{uint,byteVector,bool,bitVector}, stores_{uint,byteVector,bool,bitVector}.

- DecodeStoresBytes (BUILT): partAt, partT_eq, PStores, stores_byteList. DecodeStoresBits (BUILT): keep_clear, deser_bitList, decBitList_writes, realizes_patch, stores_bitList.
- DecodeStoresImage (BUILT): concat_cons, good_concat, imgT_append, imgT_zeros/pad8/ge/lt.
- DecodeStoresFixedSeq (BUILT): fixed_stores loop. DecodeStoresVarLoop (BUILT): mapM_all2, ImgV2, nested_stores.
- DecodeStoresSeqFixed (BUILT): imgF_vector_split, imgP_seq_split, stores_fixedVector, stores_listFixed.
- DecodeStoresSeqVar (BUILT): stores_varTail, stores_vectorVar, stores_listVar.
- DecodeStoresLayout (BUILT): cf_seq, fields_layout (fields sequential; var container fields ≥ 8).
- DecodeStoresMaps (BUILT): Mp, orM, noneM, Vanish, imgOfF/partOf (+_of), fixMacc/varPiece/varMacc (+_shift), imgT_placeImage, imgT_place, setf, cell_keepHeader.
## Container plan
Image fold (fixed: foldl placeImage = fixMacc; var: foldlM varStep = orM varMacc fixMacc) with Vanish invariants + Seq layout;
stores: fixed pass realizes fixMacc noneM fs slots; bodies realize varMacc; nested adds header (imgT_place).
- DecodeStoresContImg (fix_fold, Seq, SlotG, BodyG), DecodeStoresVarImg (var_fold_map), DecodeStoresContSt (fixpass_stores, bodies_stores), DecodeStoresContImgEq (imgF_cont_eq, imgV_cont_eq, *_before), DecodeStoresCont (CSt, stores_container), DecodeStoresWrap (wrap_nested, partBody, partBody_facts): ALL BUILT.
- DecodeStoresStepConv, DecodeStoresStep (sOk_step, sOk_all), DecodeStoresTop (db_cond, deser_of_decode, topImage_var_facts, top_stores), DecodeStoresMain (holds_img, holds_part, decodeComposes : DecodeComposes, topComposes : TopComposes, decodeValue_link, deserialize_link, deserializeSize_link' via type_of%): ALL BUILT. PHASE B DONE.
- DecodeEntry (BUILT): WEntry, wentry_of_entry, top_entry, top_room, desc_mono, descOf_of, elem_wf, field_wf, entry_elem_fixed/nested, entry_cont_part, entry_field_fixed/var, pos_le_of_walk, next_ge_of_walk. NOT done: child 'room' clause, guard-equality (calls only via these args).
- DecodeBounds (BUILT): cmp_nowrap, sub_form, pos_lt, bits_bytes_nowrap, offsets_nowrap, partref_nowrap, round8_nowrap, stores_in_image, label10/offset4/table4/mul_wrap_example.
- AxiomsDecodeStores (BUILT): all propext/Classical.choice/Quot.sound (some only propext).
## ALL FOUR TASKS DONE (entry side partial: no child 'room' clause, no guard-equality theorem).
Wrap findings: W1 label 10 `add x12,x11,x10` pos+ssz_size (Container{ByteVector[2^63]} root, start=2^63+16,count=16 -> asm TRAILING_BYTES vs ref TRUNCATED); W4 pos+4 at labels 45/62 when pos>=2^64-4; W2 label 60 lsl x10,x27,#2 (4*length, var vector length>=2^62); W3 label 50 mul mem*count + ROUND8 in measure pass.
## Next (old list below)
Step: SOk (F+1) from SOk F + WalkOk F/(F+1); then Main/Top/links, Entry, Bounds, Axioms.
Bytes (byteList, bitList parts), FixedSeq, VarSeq, Container, Step, Main/Top links, Entry, Bounds, Axioms.
