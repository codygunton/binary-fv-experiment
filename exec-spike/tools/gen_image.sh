#!/bin/sh
# The image arguments; run by `python3 -m zmap gen` as `tools/gen_image.sh OUT`: writes the image
# text to OUT and Cfg.lean, Expected.lean beside it (zmap gen puts them into ZesuExec/Image/).
cd "$(dirname "$0")/.." && exec python3 tools/gen_image.py --elf /home/cody/zesislar/build/stock-zisk/zesu-zisk.elf \
  --sha256 e44c18d54ae3d77832df92aceb6eb7119de8eb2e8f1f1b4e585a6e33ea04ff95 --cfg /home/cody/zesislar/build/stock-zisk/cfg.json \
  --functions alt_fl_alloc.remap 'array_list.Aligned([32]u8,null).ensureTotalCapacity' rlp.decodeItem \
    rlp_decode.nextUint64 'array_list.Aligned([32]u8,null).toOwnedSlice' \
    'array_list.Aligned(input.AccessListEntry,null).toOwnedSlice' rlp_decode.decodeParentHeader \
    rlp_decode.txAccessList rlp_decode.decodeTxFields alt_fl_alloc.alloc alt_fl_alloc.free memcpy \
    mem.rotate__anon_8330 mem.rotate__anon_10572 mem.rotate__anon_12629 \
    sort.block.mergeInPlace__anon_7964 sort.block.mergeInPlace__anon_11564 sort.block.mergeInPlace__anon_10916 \
    memmove memset scratch_arena.alloc scratch_arena.free scratch_arena.remap zkvm_sha256 \
    ssz_output.sparseRoot ssz_output.progressiveRootAt _start _zisk_main root.main \
    sort.block.block__anon_10553 transition.BaTracker.computeHash__anon_5051__struct_5392.lessThan \
    sort.block.block__anon_9057 main.buildAccessedEntries__struct_5732.lt mem.swap__anon_9080 \
    sort.block.mergeInPlace__anon_9098 transition.BaTracker.detectAndRecord__anon_2554 \
    interpreter.runDispatch__anon_13271 instruction_context.expandMemory zkvm_abort \
  --rodata 0x801136d8:32 0x80114fb8:80 0x801152b0:16 0x80110050:40 0x8010fe00:8 0x801153e0:32 \
    0x801154c0:32 0x80110418:40 0x801103f0:40 \
    0x80113d20:32 0x80113d40:32 0x80113d60:32 0x80113d80:32 0x80113da0:32 0x80113dc0:32 \
    0x80113de0:32 0x80113e00:32 0x80113e20:32 0x80113e40:32 0x80113e60:32 0x80113e80:32 \
    0x80113ea0:32 0x80113ec0:32 0x80113ee0:32 0x80113f00:32 0x80113f20:32 0x80113f40:32 \
    0x80113f60:32 0x80113f80:32 0x80113fa0:32 0x80113fc0:32 0x80113fe0:32 0x80114000:32 \
    0x80114020:32 0x80114040:32 0x80114060:32 0x80114080:32 0x801140a0:32 0x801140c0:32 \
    0x801140e0:32 0x80114100:32 0x80114120:32 0x80114140:32 0x80114160:32 0x80114180:32 \
    0x801141a0:32 0x801141c0:32 0x801141e0:32 0x80114200:32 0x80114220:32 0x80114240:32 \
    0x80114260:32 0x80114280:32 0x801142a0:32 0x801142c0:32 0x801142e0:32 0x80114300:32 \
    0x80114320:32 0x80114340:32 0x80114360:32 0x80114380:32 0x801143a0:32 0x801143c0:32 \
    0x801143e0:32 0x80114400:32 0x80114420:32 0x80114440:32 0x80114460:32 0x80114480:32 \
    0x801144a0:32 0x801144c0:32 0x801144e0:32 0x80114500:32 \
    0x80113728:32 0x80113748:32 0x80113768:32 0x80113788:32 0x801137a8:32 0x801137c8:32 \
    0x801137e8:32 0x80113808:32 0x80113828:32 0x80113848:32 0x80113868:32 0x80113888:32 \
    0x801138a8:32 0x801138c8:32 0x801138e8:32 0x80113908:32 0x80113928:32 0x80113948:32 \
    0x80113968:32 0x80113988:32 0x801139a8:32 0x801139c8:32 0x801139e8:32 0x80113a08:32 \
    0x80113a28:32 0x80113a48:32 0x80115680:32 0x8010fdb0:8 --out "$1"
