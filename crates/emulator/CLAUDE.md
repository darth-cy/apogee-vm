# emulator

The RV64IMAC executor, bounded or not, its tracer and the streaming tracer, and the precompiles' functions.

Specified in [execution-trace.md](../../docs/spec/execution-trace.md) §10, [precompiles.md](../../docs/spec/precompiles.md).

`src/rx.rs` is `RX_RUN`'s `Machine::rx_run` and its entries, `src/rx/chal.rs` the challenge ops' place ([rx.md](../../docs/spec/rx.md) §2, §4, §7).
