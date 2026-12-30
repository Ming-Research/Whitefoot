//! Bounded source spellings shared by checker and target diagnostics.

use std::fmt::Write as _;

pub(crate) const WRITTEN_ARGUMENTS: usize = 1_000;

/// A shortened type makes every enclosing type list too long. A function
/// argument instead enters the list with its own already bounded spelling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeDisplay {
    pub(crate) text: String,
    shortened: bool,
}

impl TypeDisplay {
    pub(crate) fn written(text: String) -> Self {
        Self { text, shortened: false }
    }

    pub(crate) fn applied(name: impl Into<String>, arguments: Vec<Self>) -> Self {
        // Extend the qualified name in place, or copy a borrowed name once.
        let mut text = name.into();
        if arguments.is_empty() {
            return Self::written(text);
        }
        let mut bytes = (arguments.len() - 1).saturating_mul(2);
        for argument in &arguments {
            bytes = bytes.saturating_add(argument.text.len());
        }
        let shortened = bytes > WRITTEN_ARGUMENTS || arguments.iter().any(|arg| arg.shortened);
        text.push('<');
        if shortened {
            use sha2::{Digest, Sha256};
            let mut hash = Sha256::new();
            for arg in arguments {
                hash.update((arg.text.len() as u64).to_be_bytes());
                hash.update(arg.text.as_bytes());
            }
            let description = argument_description(&hash.finalize());
            text.push_str(&description);
        } else {
            text.reserve(bytes + 1);
            for (index, argument) in arguments.iter().enumerate() {
                if index != 0 {
                    text.push_str(", ");
                }
                text.push_str(&argument.text);
            }
        }
        text.push('>');
        Self { text, shortened }
    }
}

pub(crate) fn argument_description(digest: &[u8]) -> String {
    let mut words = "arguments too long to write out, digest ".to_owned();
    for byte in &digest[..8] {
        let _ = write!(words, "{byte:02x}");
    }
    let description = crate::diagnostic_repairs::described(&words);
    // Both the digest words and described's filtered copy (which has no
    // marks to remove here) precede the marked description.
    #[cfg(test)]
    super::instance_work::add(|c| c.display_bytes += 2 * words.len() + description.len());
    description
}
