# S34.4 — the unresolved indirect call sites

**What.** Every `jalr` through a register that `map/map.json` lists with `kind == 'indirect'` and
`resolution == 'unknown'` (reason `merged-or-computed` for all of them): where the target register
is loaded, what the pointer is in the source, and what fixes its target. No proofs.

**How computed.** The list comes from `map/map.json` at `098d8eb7`: iterate `functions[*].calls[*]`
and keep `kind == 'indirect' and resolution == 'unknown'`. That gives **18 sites in 13 functions**,
the same addresses as the S34.4 dispatch, so there is no difference to report. For each site
I followed the register backwards over the map's CFG (`blocks[*].succ`) to its definition in
`llvm-objdump -d --no-show-raw-insn`. I named the code region from `blocks[*].src` and read the
pinned source. I read each vtable slot from the ELF's `.rodata` bytes and checked it against
`map.json` `tables[kind == fnptr]`.

**Pinned inputs.** ELF `build/stock-zisk/zesu-zisk.elf`, sha256 `e44c18d5…ff95`. Zesu
`b5483dda21d72405c50a22cb6406a1231e51a579` (`_build/p0c-zesu-source`, below "zesu:"). zesu-zkvm
guest `be591e90`. ZisK `fbbc69bcd2ea9a78d1a438b4a897bc48ff0b00a3`
(`_build/stock-zisk/sources/zisk`, below "zisk:"). Zig 0.16.0 std
`/nix/store/j7hf4ycb8b1wmddbg41q9l66d1p7ra8l-zig-0.16.0/lib/zig/std` (below "std:"; the map's
`src` paths show it as `/usr/lib/zig/std`). Date 2026-11-30.

**Classes.** (a) **table slot**: a constant vtable in the ELF supplies the pointer, and the
function itself writes that table's address. (b) **caller's precondition**: the pointer is a
field of a struct the caller passes in, and a contract precondition fixes it. (c) **value the
map cannot see**: run-time data (heap object, run-time global, empty table).

**Constant function-pointer tables in the ELF.** These are all the `fnptr` tables in the map;
slot values were read from `.rodata`.

| table | address | slots (offset → target) |
|---|---|---|
| `alt_fl_alloc` `Allocator.VTable` (zesu `src/zkvm/alt_fl_alloc.zig:157-162`) | `0x801136d8` | +0x00 alloc `f_80042494`, +0x08 resize `f_800421b0`, +0x10 remap `f_8004218c`, **+0x18 free `f_80041f38`** |
| `Io.Writer.fixed` vtable (std `Io/Writer.zig:125-133`) | `0x80113708` | **+0x00 drain `f_8004298c` (`fixedDrain`)**, +0x08 sendFile, +0x10 flush, +0x18 rebase |
| `host.JournalVTable.forDb(WitnessDatabase)` (zesu `src/evm/interpreter/host.zig:126-229`) | `0x801150d0` | 17 slots; **+0x60 setupCallFn `f_800d8aa8`, +0x68 finalizeCallFn `f_800d89b8`, +0x78 finalizeCreateFn `f_800d74e0`** |
| `scratch_arena` `Allocator.VTable` | `0x80115170` | +0x18 free `f_800db904` |

`std.mem.Allocator.VTable` is laid out `alloc, resize, remap, free` (std `mem/Allocator.zig:29,48,69,81`).
So "vtable +0x18" is always `free`, reached through `Allocator.free` → `rawFree` →
`a.vtable.free(a.ptr, …)` (std `mem/Allocator.zig:443-450`, `:159-160`). Ten of the 18 sites are
this call inlined from `HashMapUnmanaged.deallocate` (std `hash_map.zig:1493-1517`; the
`HashMap.deinit` and `clearAndFree` forms are at `:211-214` and `:228-230`). In each of them the
`Allocator` pair `{ptr, vtable}` is read from a **managed** `std.HashMap`, at offsets +0x10 and
+0x18 of the map object, and the allocation size is `cap * (1 + sizeof K + sizeof V)`. That size
identifies the map: 65 = `SlotMap(StorageValue)`, 33 = `SlotMap(void)`, 145 =
`SlotMap(EvmStorageSlot)`.

## Table

| # | function (id) | site | target register load (insn @ addr) | what it is (source file:line) | fixed by | detail |
|---|---|---|---|---|---|---|
| 1 | `journal.JournalInner.loadAccountMutOptionalCode__anon_3183` (`f_800056d8`) | `0x80005d50` `jalr a5` | `ld a3,0xb0(s8)` @`0x80005d24`; `ld a5,0x18(a3)` @`0x80005d34`. `s8` = `evm_state` value slot (`add s8,s8,a0` @`0x80005774`, stride 0xc0) | `existing.selfdestruct()` zesu `evm/context/journal.zig:1240` → `self.storage.clearAndFree()` zesu `evm/state/main.zig:535` → `Allocator.free`, i.e. `account.storage.allocator.vtable.free` | c | heap: allocator of an `Account` in the `evm_state` hash map; see ¶1 |
| 2 | `mainnet_builder.executeIterative` (`f_80006854`) | `0x80008ac4` `jalr t1` | `ld a1,0x648(s0-0x2000)` @`0x80008a60` (= `host`, spilled from `a2` @`0x800068a4`); `ld t0,0x28(a1)` @`0x80008a64`; `ld t1,0x78(t0)` @`0x80008a8c` | `host.finalizeCreate(…)` zesu `evm/handler/mainnet_builder.zig:1094` → `self.js_vtable.finalizeCreate` (`host.zig:568-575`); `Host.js_vtable` is at +0x28 (`host.zig:245`) | b | precondition `host.js_vtable == 0x801150d0`; slot +0x78 = `finalizeCreateFn` `f_800d74e0`; see ¶2 |
| 3 | `mainnet_builder.executeIterative` (`f_80006854`) | `0x80008c0c` `jalr t1` | `ld a1,0x648(s0-0x2000)` @`0x80008bb0`; `ld a0,0x28(a1)` @`0x80008bb4`; `ld t1,0x68(a0)` @`0x80008bdc` | `host.finalizeCall(…)` mainnet_builder.zig:1062 → `self.js_vtable.finalizeCall` (`host.zig:518-528`) | b | same precondition; slot +0x68 = `finalizeCallFn` `f_800d89b8` |
| 4 | `mainnet_builder.ExecuteEvm.execute__anon_3724` (`f_8000a48c`) | `0x8000e8d4` `jalr s1` | `ld s1,0x18(a0)` @`0x8000e17c`; `a0` = `values + idx*56` from `getIndex` (@`0x8000e158`) on the map whose header is at `ld s1,0(a0)` @`0x8000e138` | `precompile_fn.execute(calldata, …)` mainnet_builder.zig:620 → `self.func(input, gas_limit)` zesu `evm/precompile/main.zig:208`; `precompile_fn` comes from `evm.precompiles.get(target)` mainnet_builder.zig:592 → `self.inner.get(address)` precompile/main.zig:270 | c | heap: `Precompile.func` stored in a hash map by `Precompiles.add` (precompile/main.zig:249) in `forSpec` (:279 ff.); see ¶3 |
| 5 | `main.executeBlockStateless` (`f_800308b0`) | `0x80034494` `jalr a5` | `ld a3,0x18(s10)` @`0x80034454`; `ld a5,0x18(a3)` @`0x80034468`. `s10` = map value pointer (`add s10,a0,s10` @`0x800341cc`, stride 32) | inlined `takeAccessLog`: `e.value_ptr.deinit()` zesu `evm/context/journal.zig:575` on `bal_pending_storage` values (`SlotMap(StorageValue)`, size 65 per slot) → std `hash_map.zig:211-212` | c | heap: the inner map's allocator, written at journal.zig:540 (`SlotMap(...).init(alloc_mod.get())`); see ¶4 |
| 6 | `root.guestMain` (`f_8003c8d8`) | `0x8003f230` `jalr a6` | `ld a3,0x6e8(s10)` @`0x8003f1f4`; `ld a6,0x18(a3)` @`0x8003f20c`. `s10 = s0-0x1068` on every path (@`0x8003c930`, `0x8003cc7c`, `0x8003e2f4`) | `defer node_index.deinit()` zesu `stateless/executor/main.zig:465` (inlined `executeStatelessInput`, via `runStateless` zesu `stateless/stateless/run.zig:40`; `NodeIndex = std.HashMap([32]u8, []const u8, …)` zesu `stateless/mpt/main.zig:61`) | a | the vtable is `0x801136d8`, written by this function; slot +0x18 = `alt_fl_alloc.free` `f_80041f38`; see ¶5 |
| 7 | `journal.AccessLog.deinit` (`f_8006b494`) | `0x8006b594` `jalr a5` | `ld a3,0x18(s6)` @`0x8006b56c`; `ld a5,0x18(a3)` @`0x8006b578`. `s6` walks the values of `self.storage` (stride 0x20) | `while (sit.next()) \|m\| m.deinit();` zesu `evm/context/journal.zig:76` (`SlotMap(StorageValue)`, 65) | c | heap: inner map allocators; see ¶4 |
| 8 | `journal.AccessLog.deinit` (`f_8006b494`) | `0x8006b65c` `jalr a5` | `ld a3,0x18(s7)` @`0x8006b634`; `ld a5,0x18(a3)` @`0x8006b640` | `while (cit.next()) \|m\| m.deinit();` journal.zig:79 (`committed_changed`, `SlotMap(void)`, 33) | c | as #7; inner allocator written at journal.zig:634 |
| 9 | `journal.Journal(main.WitnessDatabase).deinit` (`f_800760e8`) | `0x80076a80` `jalr a5` | `ld a3,0x18(s6)` @`0x80076a58`; `ld a5,0x18(a3)` @`0x80076a64` | inlined `JournalInner.deinit`: `pre_sit` loop journal.zig:492 (`bal_pre_storage` values, 65) | c | heap; inner allocators written at journal.zig:570, :657 |
| 10 | `journal.Journal(main.WitnessDatabase).deinit` (`f_800760e8`) | `0x80076b94` `jalr a5` | `ld a3,0x18(s6)` @`0x80076b6c`; `ld a5,0x18(a3)` @`0x80076b78` | `pend_sit` loop journal.zig:496 (`bal_pending_storage`, 65) | c | heap; written at journal.zig:540 |
| 11 | `journal.Journal(main.WitnessDatabase).deinit` (`f_800760e8`) | `0x80076c58` `jalr a5` | `ld a3,0x18(s5)` @`0x80076c30`; `ld a5,0x18(a3)` @`0x80076c3c` | `cc_it` loop journal.zig:499 (`bal_committed_changed`, 33) | c | heap; written at journal.zig:634 |
| 12 | `journal.Journal(main.WitnessDatabase).commitTx` (`f_8009d2b4`) | `0x8009e498` `jalr a5` | `ld a3,0x18(s6)` @`0x8009e46c`; `ld a5,0x18(a3)` @`0x8009e480` | `e.value_ptr.deinit()` journal.zig:662 (the `bal_pending_storage` flush in `JournalInner.commitTx`) | c | heap; written at journal.zig:540 |
| 13 | `journal.Journal(main.WitnessDatabase).discardTx` (`f_800cacfc`) | `0x800cb16c` `jalr a5` | `ld a3,0x18(s5)` @`0x800cb144`; `ld a5,0x18(a3)` @`0x800cb150` | `while (ps_it.next()) \|m\| m.deinit();` journal.zig:712 | c | heap; written at journal.zig:540 |
| 14 | `host.JournalVTable.forDb__anon_14899.Impl.setupCallFn` (`f_800d8aa8`) | `0x800d925c` `jalr s2` | `ld s2,0x18(a0)` @`0x800d8c5c`; `a0` = `values + idx*56` after `getIndex` @`0x800d8c38` | `pc.execute(inputs.data, inputs.gas_limit)` zesu `evm/interpreter/host.zig:727` → precompile/main.zig:208; `pc` from `host.precompiles.?.get(inputs.callee)` host.zig:695-696 | c | heap: `Precompile.func`, as #4 |
| 15 | `log.scoped(.default).err__anon_1527` (`f_800e0174`) | `0x800e022c` `jalr a5` | `ld a0,-0x70(s0)` @`0x800e0208`; `ld a5,0x0(a0)` @`0x800e020c`. `-0x70(s0)` is the Writer's `vtable`, written once with `0x80113708` (`auipc`/`addi` @`0x800e019c`/`0x800e01a8`, `sd` @`0x800e01ac`) | `logFn` zesu `src/zkvm/root.zig:26-35` → `std.fmt.bufPrint` (std `fmt.zig:597`) → `Writer.fixed(buf)` (std `Io/Writer.zig:125`) → `w.vtable.drain(w, &.{bytes}, 1)` (std `Io/Writer.zig:539`) | a | slot `0x80113708`+0 = `Io.Writer.fixedDrain` `f_8004298c`; see ¶6 |
| 16 | `__cxa_finalize` (`f_800f5ad8`) | `0x800f5b24` `jalr a1` | `ld a1,0x58(a2)` @`0x800f5b18`, `a2 = 0xa0d340c8 + 16*(ATEXIT_LEN-1)`, i.e. `ATEXIT_FNS[i].0` at `0xa0d34120` (.bss) | `func(arg)` zisk `ziskos/entrypoint/src/lib.rs:539-545` (`__cxa_finalize`) | c | **dead**: `ATEXIT_LEN` (`0xa0d340d0`, .bss, starts at 0) is never incremented; see ¶7 |
| 17 | `_zisk_main` (`f_800f5b98`) | `0x800f5be4` `jalr a0` | `ld a0,0x0(s1)` @`0x800f5be0`; `s1 = __init_array_start = 0x80118678` (@`0x800f5bcc`/`0x800f5bd4`), `s0 = __init_array_end = 0x80118678` (@`0x800f5bc4`/`0x800f5bd0`) | `run_init_array` zisk `ziskos/entrypoint/src/lib.rs:479-487` | c | **dead**: `.init_array` has size 0 and start == end, so the guard `bgeu s1,s0` @`0x800f5bdc` always skips the loop |
| 18 | `_zisk_main` (`f_800f5b98`) | `0x800f5c24` `jalr a1` | `ld a1,-0x8(a0)` @`0x800f5c1c`; `a0 = __fini_array_end = 0x80118678` (@`0x800f5c08`/`0x800f5c10`), `s1 = __fini_array_start = 0x80118678` (@`0x800f5c0c`/`0x800f5c14`) | `run_fini_array` zisk `ziskos/entrypoint/src/lib.rs:489-497` | c | **dead**: `.fini_array` has size 0; the guard `bgeu s1,a0` @`0x800f5c18` always skips the loop |

## Notes per site

**¶1 (#1).** The free is reached only on the "already loaded, cold, self-destructed locally"
path: `0x800057d0` → `0x800057d4` → `0x80005d04`/`0x800057e4` → `0x80005d14`, with
`isSelfdestructedLocally` (bit 3 of `0xb8(s8)`) set. `s8` points into the values array of
`self.evm_state`, so the allocator pair lives in the heap. Every `SlotMap(EvmStorageSlot)` given to
an `Account` is created with `alloc_mod.get()`: journal.zig:1271, state/main.zig:418, :427. In
this ELF `alloc_mod.get()` is `alt_fl_alloc.get()`, which returns `{&state, &vtable}` (zesu
`build.zig:436` binds `zesu_allocator` to `src/zkvm/alt_fl_alloc.zig`; `alt_fl_alloc.zig:165-166`).
The same function writes `0x801136d8` itself (`addi … → 0x801136d8` @`0x800058b0`, `0x80005958`,
`0x80005e40`). What would fix it: a heap invariant on `evm_state` saying every
`account.storage.allocator == {alt_fl state, 0x801136d8}`. The target would then be
`f_80041f38`. The map has a second allocator vtable, `scratch_arena` at `0x80115170`, but zesu
uses it only in `stateless/executor/output.zig:114` and `tx_signing.zig`, so the invariant
cannot be a blanket "every Allocator value". It has to be stated per map. Reachable.

**¶2 (#2, #3).** `executeIterative(root_interp, host, return_data_buf)`
(mainnet_builder.zig:901-904): `a0` is the sret pointer, `a1` points to `root_interp`, `a2` is
`host`. `host` is spilled to `s0-0x2000+0x648` at `0x800068a4`, and no other store in the
function hits that slot (the `sd zero,0x648(a1)` at `0x800075a4` writes `s0-0x19a8+0x648`, a
different slot). Its only caller in the target set is `ExecuteEvm.execute` (`f_8000a48c`), which
calls it at `0x8000d9b8` and `0x8000e784` with `a2 = s0-0xaf8`. That is the local `Host`
built by `Host.init(DB, ctx, …)` (mainnet_builder.zig:376 → host.zig:268-277).
`.js_vtable = JournalVTable.forDb(DB)` is stored as `addi a1,a3,0x3c8` (= `0x801150d0`)
@`0x8000cd40` and `sd a1,0x88(t4)` @`0x8000cd48`, where `t4+0x60` is the `Host`. The ELF has
only one `forDb` instance (`__anon_14899`). Precondition for `executeIterative`:
`host.js_vtable == 0x801150d0`, held unchanged across the calls it makes. With it, the targets
are the slots shown in the table. This matches what the map already does for its 437
`precondition` sites (an `ld8[ld8[arg+k]+j]` slice); the map lost this one because `host` goes
through a stack spill.

**¶3 (#4, #14).** A `Precompile` is `{id, address, func}` (precompile/main.zig:189-196), and the
code reads `func` at value offset 0x18 (value stride 56). The values are written by
`Precompiles.add` → `self.inner.put` (precompile/main.zig:249) into a managed `std.HashMap` on
the heap, from the `forSpec` table (precompile/main.zig:279 ff.). That table is
constructed in `transition.zig:655` / `handler/main.zig:351-357`. The possible targets are the
finite set of `func` values named in `forSpec` (identity, sha256, ripemd160, ecrecover, modexp,
bn254, …). To fix the target, an invariant on the precompile map's contents would have to come
down from `transitionWithContext` through `ExecuteEvm.execute` / `Host.precompiles`. Reachable:
#4 on a top-level transaction to a precompile, #14 on a sub-call to one.

**¶4 (#5, #7-#13).** These are all the same pattern: iterating a hash map whose values are
managed `SlotMap`s, and freeing each one through that inner map's own stored `allocator.vtable`.
The value objects live in the heap arrays of the outer maps (`bal_pre_storage`,
`bal_pending_storage`, `bal_committed_changed` of `JournalInner`, journal.zig:450-455, and the
`AccessLog` that `takeAccessLog` moves them into, journal.zig:579-583). Each inner allocator is
written only at journal.zig:540, :570, :634 and :657, always from `alloc_mod.get()`
(= `{alt_fl state, 0x801136d8}`, see ¶1). With a per-map heap invariant "every value's
allocator is `alt_fl`" the target is slot `0x801136d8`+0x18 = `alt_fl_alloc.free`
`f_80041f38`. These maps are filled only when `isEnabledIn(spec, .amsterdam)` (journal.zig:532
guards `bal_pending_storage`, whose flushes are the only writers of `bal_pre_storage`;
journal.zig:628 `if (bal_enabled)` guards `bal_committed_changed`). On older forks the loops run zero times and
the sites are not reached. On Amsterdam blocks they are reachable.

**¶5 (#6).** On entry `guestMain` stores the inlined `zesu_allocator.get()` (root.zig:56 →
alt_fl_alloc.zig:166) into its own frame: `auipc a1 …; addi a1,a1,-0x260` = `0x801136d8`
@`0x8003c940`, then `sd a1,0x8(s10)` @`0x8003c948`. The inlined `NodeIndex.init(allocator)`
(mpt/main.zig:67) copies it at `0x8003e558`-`0x8003e574` into `s0-0x868+0x40`, and that is
copied again into `s10+0x6e8` @`0x8003e5bc`. The site reads it back from `s10+0x6e8`. Between
those points `guestMain` calls `executeBlockStateless` with `a3 = s0-0x998 = s10+0x6d0`, which
is `&node_index`; its parameter is `node_index: *mpt.NodeIndex` (executor/main.zig:362),
mutable. So the slot read is fixed by the constant table only together with a frame condition
in `executeBlockStateless`'s contract: it does not change `node_index.allocator` (+0x10/+0x18).
The map cannot see this because it does not track stack slots across calls. I chose (a)
because the table and its address are constants that `guestMain` writes itself. Reachable on
every run that gets past `buildNodeIndex`.

**¶6 (#15).** `-0x70(s0)` is the `Writer` returned by `Writer.fixed(&buf)`, a 512-byte `buf` at
`s0-0x270`. The only store to `-0x70(s0)` is `0x800e01ac`. The `memcpy` at `0x800e01ec` writes
only after `end + n <= 0x200` has been checked (`bltu a2,a3` @`0x800e01d8`), so it cannot reach
the vtable field. The call runs only when the formatted message is longer than 512 bytes.
`fixedDrain` then fails, and `logFn` falls back to the format string (root.zig:31). In the map
this instance's only caller is `guestMain`.

**¶7 (#16).** ATEXIT is in .bss at `0xa0d340c8` (`.L_MergedGlobals`): `ATEXIT_LEN.0` is at
`0xa0d340d0` and `ATEXIT_FNS` at `0xa0d34120`, both zeroed at load. The ELF has no
`__cxa_atexit` symbol (`llvm-objdump -t | grep -c cxa_atexit` = 0): the weak definition at
zisk `lib.rs:514-530` was not linked. I scanned every `auipc`-relative reference into
`0xa0d340c0..0xa0d34520`. It finds only `zkvm_io` uses of the merged block at `0x800e1730`,
`0x800e17e4`, `0x800e21a4`, `0x800e30bc`, `0x800e5f20` and `0x800e7238` (offsets +1, +0x18,
+0x20, +0x28 and range checks), plus `__cxa_finalize`'s own `ld/sd 0x8(s0)`. Nothing else
stores to `ATEXIT_LEN`. So `bnez a0` @`0x800f5af0` always falls through to `ret`, and the call
is dead. The only caller of `__cxa_finalize` is `_zisk_main` @`0x800f5c04`, with `a0 = 0`.

## Summary

| class | count | sites |
|---|---|---|
| (a) table slot | 2 | #6 `guestMain` (with a frame condition on `executeBlockStateless`), #15 `log…err__anon_1527` |
| (b) caller's precondition | 2 | #2, #3 `executeIterative` (`host.js_vtable == 0x801150d0`, set up by `ExecuteEvm.execute`) |
| (c) value the map cannot see | 14 | heap allocator in a hash-map value: #1, #5, #7-#13 (9); heap `Precompile.func`: #4, #14 (2); **dead**: #16 `__cxa_finalize`, #17 and #18 `_zisk_main` init/fini (3) |
| total | 18 | |

Of the 11 live (c) sites, 9 would be fixed by one family of heap invariants: "the allocator
stored in every `SlotMap` value of map M is `{alt_fl state, 0x801136d8}`", for M ∈
`evm_state`, `bal_pre_storage`, `bal_pending_storage`, `bal_committed_changed` (and the
`AccessLog` copies of the last three). The other 2 need "every value in the precompile map is a
`forSpec` entry".
