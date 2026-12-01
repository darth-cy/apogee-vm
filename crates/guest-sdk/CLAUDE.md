# guest-sdk

The guest runtime: crt0 and `entry!`, the linker script, the allocator, the three memory regions and `exit`, the precompile shims, `Digest` and `U256`, and `rx`, the recursion coprocessor's call and its programs' `const` encoders, which `rx_programs!` places in `.apogee.rx`; built as a static library, the C/C++ SDK with `include/apogee_guest.h` and `cmake/apogee-rv64.cmake`; `cxa/` is `__cxa_atexit`, an archive member of its own. Guest-only, outside the workspace.

Specified in [ecall-abi.md](../../docs/spec/ecall-abi.md), [public-values.md](../../docs/spec/public-values.md), [precompiles.md](../../docs/spec/precompiles.md) §5 and §7.7, [rx.md](../../docs/spec/rx.md) §3.1 and §4.1, [guest-program-manual.md](../../docs/guest-program-manual.md).
