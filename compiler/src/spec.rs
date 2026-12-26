use core::fmt;

/// The build-time hash implementation, tested against independent vectors,
/// also addresses the build cache's records.
pub(crate) mod sha256;

/// The redesigned specification's rule order, rejection lines and rule map.
pub(crate) mod draft;

/// The SHA-256 identity of one exact kernel specification.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SpecHash([u8; 32]);

impl SpecHash {
    /// Create an identity from its exact SHA-256 bytes.
    #[must_use]
    pub const fn from_sha256(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Return the exact SHA-256 bytes.
    #[must_use]
    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }
}

impl fmt::Debug for SpecHash {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl fmt::Display for SpecHash {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// The rules a unit is formed and judged under.
///
/// The active specification's rules are the acceptance path: the command
/// line and every documented entry use them. The redesigned specification
/// drafted in `spec/next/` has no authority before the switch; its rules run
/// only where a test or the verdict ledger names them. A build cache may
/// serve both: the key of every verdict and receipt holds the rule set it was
/// judged under [MOD-8]. Each rule set reads its own
/// specification's grammar. Today the two also differ in shared state, in relation formation and in one effect. In shared state an
/// atomic statement holds one shared object beside any cancellation states, a `ConcurrentHashMap<V>` is an
/// ordinary value made by `map_new`, and an atomic block that rebinds its
/// binding leaves the state's type invariants unproved at each edge that
/// leaves it [REL-6]. A relation the draft does not form is rejected where
/// it is written [REL-5], with the reason and its repair. Forming a
/// reference through a subscript of a ring reads the place it names [REF-1].
/// A rejection both make cites the rule of the set it is judged under that
/// states the failed condition.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum RuleSet {
    /// The active specification's rules.
    #[default]
    Active,
    /// The draft specification's grammar, its shared-state and
    /// relation-formation rules and its read at a ring element's formation,
    /// beside the active rules for everything else; the new checker alone
    /// judges what they owe a proof of.
    Draft,
}

impl RuleSet {
    /// `active` under the active specification, `draft` under the draft.
    pub(crate) fn select<Value>(self, active: Value, draft: Value) -> Value {
        match self {
            Self::Active => active,
            Self::Draft => draft,
        }
    }

    /// The identity of the specification whose grammar the rules read: the
    /// contract a terminal classification and a parse under them name.
    #[must_use]
    pub const fn grammar_hash(self) -> SpecHash {
        match self {
            Self::Active => ACTIVE_KERNEL_SPEC_HASH,
            Self::Draft => NEXT_KERNEL_SPEC_HASH,
        }
    }
}

/// Repository-relative stable paths of the active kernel specification's two
/// files, the core and then its appendix, in the order their bytes are read.
pub const ACTIVE_KERNEL_SPEC_PATHS: [&str; 2] = ["spec/kernel-spec.md", "spec/kernel-appendix.md"];

/// Exact UTF-8 text of the active kernel specification: the core's bytes
/// followed by the appendix's, the same bytes `build.rs` hashes.
pub const ACTIVE_KERNEL_SPEC_TEXT: &str = concat!(
    include_str!("../../spec/kernel-spec.md"),
    include_str!("../../spec/kernel-appendix.md")
);

/// Exact bytes of the active kernel specification.
pub const ACTIVE_KERNEL_SPEC_BYTES: &[u8] = ACTIVE_KERNEL_SPEC_TEXT.as_bytes();

/// SHA-256 identity of the active kernel specification, decoded at compile
/// time from the generated identity module.
///
/// Decoded rather than computed here only because a constant is re-evaluated
/// in every crate that reads it, and hashing the whole specification in the
/// constant evaluator costs about twelve seconds per crate. Cargo derives
/// this value once from the same specification bytes embedded above.
pub const ACTIVE_KERNEL_SPEC_HASH: SpecHash =
    SpecHash::from_sha256(sha256_from_hex(crate::spec_identity::SPEC_SHA256_HEX));

/// SHA-256 identity of the redesigned specification drafted in `spec/next/`.
const NEXT_KERNEL_SPEC_HASH: SpecHash =
    SpecHash::from_sha256(sha256_from_hex(crate::spec_identity::NEXT_SPEC_SHA256_HEX));

/// Decode 64 lowercase hex digits into 32 bytes at compile time. A malformed
/// digest is a compile-time panic, never a wrong identity.
const fn sha256_from_hex(hex: &str) -> [u8; 32] {
    let digits = hex.as_bytes();
    assert!(digits.len() == 64, "a SHA-256 digest is 64 hex digits");
    let mut bytes = [0u8; 32];
    let mut index = 0;
    while index < 32 {
        bytes[index] = (hex_value(digits[2 * index]) << 4) | hex_value(digits[2 * index + 1]);
        index += 1;
    }
    bytes
}

const fn hex_value(digit: u8) -> u8 {
    match digit {
        b'0'..=b'9' => digit - b'0',
        b'a'..=b'f' => digit - b'a' + 10,
        _ => panic!("a SHA-256 digest is lowercase hex"),
    }
}

#[cfg(test)]
mod tests {
    use super::{ACTIVE_KERNEL_SPEC_BYTES, ACTIVE_KERNEL_SPEC_HASH, ACTIVE_KERNEL_SPEC_PATHS, sha256};

    /// The embedded text and the identity are both the core's bytes followed
    /// by the appendix's, read here from the checkout apart from the build
    /// script, so a build that dropped or reordered a file fails.
    #[test]
    fn the_active_specification_is_the_core_followed_by_the_appendix() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut bytes = Vec::new();
        for path in ACTIVE_KERNEL_SPEC_PATHS {
            bytes.extend(std::fs::read(root.join(path)).expect("the specification file reads"));
        }
        assert_eq!(ACTIVE_KERNEL_SPEC_BYTES, bytes.as_slice());
        assert_eq!(ACTIVE_KERNEL_SPEC_HASH.as_bytes(), sha256::digest(&bytes));
    }
}
