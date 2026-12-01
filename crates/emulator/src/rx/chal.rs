//! A challenge's ops, `PICK` and `CHECK` (`docs/spec/rx.md` §2.4, §5.4,
//! §6.5): **not executable yet**. [`Call::challenge`] is the one place they
//! run, and it refuses them as `EmuError::DelegationFrame` until it draws
//! the members `pcs_verify::sample::Shell` draws natively.
//!
//! What a call gives them, on [`Call`]:
//! - `self.entry(i, d, x)`: the challenge store at `K·i − d + K·x`, a
//!   `TABLE` op's entry, so a `PICK`'s `α^{c_q}` at `x = c_q` and a
//!   `CHECK`'s root and nonce at `x = 0` and `1`. A later op's reads resolve
//!   too, so a first `PICK` can find its challenge's `CHECK` in `self.ops`,
//!   read that `CHECK`'s root and nonce and draw the member before any of its
//!   positions is needed.
//! - `self.read(at)` and `self.write(at, x, y)`: the pending tuples of `RX`
//!   (§4.2), so a challenge's sums `ai` at `K·i + 1 … 4` and `ao` at
//!   `K·(i + 1) + 1 … 4`, and a `CHECK`'s `c(α)` to its ports `K·i + 8` and
//!   `K·i + 9`; a call ends with every written tuple read.
//! - `self.permute(i, true, y)`: the `CHECK`'s permutation of its stream's
//!   input `[root.c0, root.c1, nonce.c0, i, 0, 2, 0, …]`, its `RX_ROUNDS`
//!   entry under `narrow`, whose pairs 0 and 1 the `CHECK` then reads at
//!   `K·i + 256` and `K·i + 257` (`l0 … l3`).
//! - `self.entries.chal`: each op's [`program::rx::ChalCarry`], in op order.

use program::rx::{ChalKind, ChalMask, ChalOp};

use super::Call;
use crate::EmuError;

impl Call<'_, '_> {
    /// Op `i`, rpc `rpc`, a `PICK` (`kind` [`ChalKind::Pick`]) or a `CHECK`
    /// of either family, its mask's bits `mask`.
    pub(super) fn challenge(
        &mut self,
        _i: u32,
        _rpc: u64,
        _op: &ChalOp,
        _mask: &ChalMask,
        _kind: ChalKind,
    ) -> Result<(), EmuError> {
        Err(self.refuse("rx_run's PICK and CHECK are not executable yet"))
    }
}
