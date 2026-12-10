//! `host::setup` refuses an image declaring `RX_RUN`, by name. The image is
//! synthetic, the proving suites' driver with `RX_RUN`'s record: the record
//! alone is what the refusal reads.

#[path = "../../prover/tests/common/mod.rs"]
mod common;

use constants::ecall;
use host::SetupError;

/// An image declaring `RX_RUN` is refused as [`SetupError::Rx`].
#[test]
fn an_image_declaring_rx_is_refused_by_name() {
    let elf = common::elf_declaring(&common::driver_words(1), &[ecall::RX_RUN]);
    let refused = host::setup(&elf).err();
    assert!(matches!(refused, Some(SetupError::Rx)), "{refused:?}");
}
