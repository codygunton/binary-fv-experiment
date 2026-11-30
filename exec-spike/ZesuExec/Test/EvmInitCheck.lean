import Evm
import ZesuExec.Fn.GuestMain.EvmInit

/-! `evmModelInit` (used by `GuestMain.sailVerify`) is EVM-Sail's `sail_model_init`. Not imported
by `ZesuExec` (both root modules declare `main`); built as the default target `EvmInitCheck`. -/

namespace ZesuExec.Fn.GuestMain

theorem evmModelInit_eq : evmModelInit = Evm.Functions.sail_model_init () := rfl

end ZesuExec.Fn.GuestMain
