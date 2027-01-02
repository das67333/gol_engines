use std::sync::atomic::AtomicU16;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Lanes {
    pub directions: u8,
    pub occupied: u16,
}

impl Lanes {
    pub const EMPTY: Self = Self { directions: 0xff, occupied: 0 };
}

// A nonzero mask starts with at least two bits (0b11 or 0b111).
// Rotations and unions preserve that property, so single bits are free.
pub(super) struct LaneMask(pub AtomicU16);

impl LaneMask {
    pub const UNCLASSIFIED: u16 = 1;
    pub const CLASSIFYING: u16 = 2;
}

impl Default for LaneMask {
    fn default() -> Self {
        Self(AtomicU16::new(Self::UNCLASSIFIED))
    }
}
