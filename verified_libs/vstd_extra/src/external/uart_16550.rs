//! Trusted driver contracts for uart_16550 0.10.0.
use vstd::prelude::*;

use ::uart_16550::{
    BaudRate, ByteReceiveError, Config, InitError, Uart16550,
    backend::Backend,
    spec::{
        NUM_REGISTERS,
        registers::{FifoTriggerLevel, IER, LSR, Parity, WordLength, offsets},
    },
};

// Check the register layout used in the contracts against the linked driver.
const _: () = {
    assert!(NUM_REGISTERS == 8);
    assert!(offsets::LSR == 5 && offsets::DATA == 0);
    assert!(IER::DATA_READY.bits() == 1 && LSR::DATA_READY.bits() == 1);
};

verus! {

pub assume_specification[ NUM_REGISTERS ] -> usize
;

/// Both unsafe methods require offsets below NUM_REGISTERS.
#[verifier::external_trait_specification]
pub trait ExBackend {
    type ExternalTraitSpecificationFor: Backend;

    unsafe fn read(&mut self, register_offset: u8) -> u8
        requires
            register_offset < 8,
    ;

    unsafe fn write(&mut self, register_offset: u8, value: u8)
        requires
            register_offset < 8,
    ;
}

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(B)]
pub struct ExUart16550<B: Backend>(Uart16550<B>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInitError(InitError);

#[verifier::external_type_specification]
pub struct ExByteReceiveError(ByteReceiveError);

#[verifier::external_type_specification]
pub struct ExConfig(Config);

#[verifier::external_type_specification]
pub struct ExBaudRate(BaudRate);

#[verifier::external_type_specification]
pub struct ExFifoTriggerLevel(FifoTriggerLevel);

#[verifier::external_type_specification]
pub struct ExParity(Parity);

#[verifier::external_type_specification]
pub struct ExWordLength(WordLength);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIER(IER);

pub uninterp spec fn ier_bits(ier: IER) -> u8;

pub assume_specification[ IER::DATA_READY ] -> (ier: IER)
    ensures
        ier_bits(ier) == 1,
;

pub assume_specification[ Config::DEFAULT ] -> Config
;

/// The driver's stored configuration. It does not describe physical register contents.
pub uninterp spec fn uart_config<B: Backend>(uart: &Uart16550<B>) -> Config;

/// The driver stores the configuration before probing the device, so failure need not preserve it.
pub assume_specification<B: Backend>[ Uart16550::<B>::init ](
    uart: &mut Uart16550<B>,
    config: Config,
) -> (ret: Result<(), InitError>)
    ensures
        ret is Ok ==> uart_config(final(uart)) == config,
;

/// Sending may spin or change saved status flags but does not reconfigure the driver.
pub assume_specification<B: Backend>[ Uart16550::<B>::send_bytes_exact ](
    uart: &mut Uart16550<B>,
    bytes: &[u8],
)
    ensures
        uart_config(final(uart)) == uart_config(old(uart)),
;

/// A possible backend observation for one register read, including any backend state change.
pub uninterp spec fn register_read<B: Backend>(before: B, offset: u8, value: u8, after: B) -> bool;

pub uninterp spec fn uart_backend<B: Backend>(uart: &Uart16550<B>) -> B;

/// The driver samples LSR (offset 5) and reads DATA (offset 0) only when DATA_READY is set.
pub open spec fn receive_post<B: Backend>(
    before: &Uart16550<B>,
    after: &Uart16550<B>,
    byte: Option<u8>,
) -> bool {
    exists|lsr: u8, mid: B| #[trigger]
        register_read(uart_backend(before), 5, lsr, mid) && match byte {
            Some(data) => (lsr & 1) != 0 && register_read(mid, 0, data, uart_backend(after)),
            None => (lsr & 1) == 0 && mid == uart_backend(after),
        }
}

/// Internal reads may update saved line-status flags, independently of the configuration.
pub assume_specification<B: Backend>[ Uart16550::<B>::try_receive_byte ](
    uart: &mut Uart16550<B>,
) -> (ret: Result<u8, ByteReceiveError>)
    ensures
        uart_config(final(uart)) == uart_config(old(uart)),
        receive_post(old(uart), final(uart), ret.ok()),
;

} // verus!
