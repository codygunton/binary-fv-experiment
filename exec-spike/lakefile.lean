import Lake
open Lake DSL
package zesu_exec
lean_lib Sail where srcDir := "sail-riscv-lean"
lean_lib LeanRV64DExecutable where
  srcDir := "sail-riscv-lean"
  moreLeanArgs := #["--tstack=4000000"]
lean_lib BinaryFv where
  srcDir := "bfv"
  moreLeanArgs := #["--tstack=4000000"]
lean_lib Evm where srcDir := "vendor/evm-sail-lean"
@[default_target] lean_lib ZesuExec where
  moreLeanArgs := #["--tstack=4000000"]
/-- `ZesuExec.Fn.GuestMain.evmModelInit` is EVM-Sail's `sail_model_init` (rfl); apart from
`ZesuExec`, whose root also imports `LeanRV64DExecutable` (both roots declare `main`). -/
@[default_target] lean_lib EvmInitCheck where roots := #[`ZesuExec.Test.EvmInitCheck]
lean_exe «zesu-difftest» where root := `ZesuExec.Test.Difftest
lean_exe «zesu-status» where
  root := `ZesuExec.Vc.Status
  supportInterpreter := true
lean_exe «zesu-assert-test» where root := `ZesuExec.Vc.AssertTest; supportInterpreter := true
lean_exe «zesu-census» where root := `ZesuExec.Census.Main
