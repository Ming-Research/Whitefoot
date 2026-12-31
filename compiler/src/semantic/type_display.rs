//! Bounded source spellings shared by checker and target diagnostics.

use std::fmt::Write as _;

pub(crate) const WRITTEN_ARGUMENTS: usize = 1_000;

/// A shortened type makes every enclosing type list too long. A function
/// argument instead enters the list with its own already bounded spelling.
#[derive(Clone)]
pub(crate) struct TypeDisplay(std::sync::Arc<Spelling>);

struct Spelling {
    name: String,
    arguments: Vec<TypeDisplay>,
    bytes: usize,
    digest: std::sync::OnceLock<[u8; 32]>,
}

impl TypeDisplay {
    pub(crate) fn written(text: String) -> Self {
        Self::applied(text, Vec::new())
    }

    pub(crate) fn applied(name: impl Into<String>, arguments: Vec<Self>) -> Self {
        let name = name.into();
        #[cfg(test)]
        super::instance_work::add(|c| c.display_bytes += name.len());
        let mut bytes = name.len();
        for argument in &arguments {
            // Two delimiters and two bytes between adjacent arguments.
            bytes = bytes.saturating_add(2).saturating_add(argument.0.bytes);
        }
        Self(std::sync::Arc::new(Spelling {
            name,
            arguments,
            bytes,
            digest: Default::default(),
        }))
    }

    fn digest(&self) -> &[u8; 32] {
        self.0.digest.get_or_init(|| {
            use sha2::{Digest, Sha256};
            let mut hash = Sha256::new();
            hash.update((self.0.name.len() as u64).to_be_bytes());
            hash.update(self.0.name.as_bytes());
            for argument in &self.0.arguments {
                hash.update(argument.digest());
            }
            hash.finalize().into()
        })
    }

    // Only render descendants when the entire list fits. Every ancestor
    // sees the original length even if the child would be abbreviated.
    fn append(&self, out: &mut String) {
        let node = &self.0;
        out.push_str(&node.name);
        if node.arguments.is_empty() {
            return;
        }
        out.push('<');
        if node.bytes - node.name.len() - 2 > WRITTEN_ARGUMENTS {
            out.push_str(&argument_description(self.digest()));
        } else {
            for (index, argument) in node.arguments.iter().enumerate() {
                if index != 0 {
                    out.push_str(", ");
                }
                argument.append(out);
            }
        }
        out.push('>');
    }

    pub(crate) fn text(&self) -> String {
        let mut out = String::new();
        self.append(&mut out);
        #[cfg(test)]
        super::instance_work::add(|c| c.display_bytes += out.len());
        out
    }
}

impl std::fmt::Debug for TypeDisplay {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.text(), f)
    }
}

impl PartialEq for TypeDisplay {
    fn eq(&self, other: &Self) -> bool {
        self.text() == other.text()
    }
}

impl Eq for TypeDisplay {}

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
