//! Lexicographic order of a sequence with shared subsequences. Schema
//! discovery compares bytes, atomic targets compare whole string components.

use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

#[derive(Clone, Default)]
pub(crate) struct OrderKey<T> {
    pub(super) local: Vec<T>,
    children: Vec<(usize, Arc<Self>)>,
}

impl<T> OrderKey<T> {
    pub(super) fn append(&mut self, child: Arc<Self>) {
        self.children.push((self.local.len(), child));
    }

    pub(super) fn prepend(&mut self, value: T) {
        self.local.insert(0, value);
        for (at, _) in &mut self.children {
            *at += 1;
        }
    }
}

impl OrderKey<u8> {
    pub(super) fn push_str(&mut self, text: &str) {
        self.local.extend_from_slice(text.as_bytes());
    }

    pub(super) fn push(&mut self, ch: char) {
        self.push_str(ch.encode_utf8(&mut [0; 4]));
    }

    pub(super) fn into_string(self) -> String {
        debug_assert!(self.children.is_empty());
        String::from_utf8(self.local).expect("identity writers append UTF-8")
    }
}

impl fmt::Write for OrderKey<u8> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

// The receipt's Debug rendering records the graph in first-use order.
// Pointer equality recognizes sharing but no address enters the rendering.
impl fmt::Debug for OrderKey<String> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut ids = std::collections::HashMap::new();
        let mut nodes = vec![self];
        let mut list = f.debug_list();
        let mut index = 0;
        while let Some(&node) = nodes.get(index) {
            #[cfg(test)]
            super::instance_work::add(|c| c.receipt_nodes += 1);
            let mut edges = Vec::with_capacity(node.children.len());
            for (at, child) in &node.children {
                let id = ids.entry(Arc::as_ptr(child)).or_insert_with(|| {
                    nodes.push(child.as_ref());
                    nodes.len() - 1
                });
                edges.push((*at, *id));
            }
            list.entry(&(&node.local, edges));
            index += 1;
        }
        list.finish()
    }
}

enum Part<'a, T> {
    Data(&'a [T]),
    Child(&'a OrderKey<T>),
    // Only simultaneous ends of the same comparison prove equal lengths.
    End((*const OrderKey<T>, *const OrderKey<T>)),
}

impl<'a, T> Part<'a, T> {
    fn expand(key: &'a OrderKey<T>, stack: &mut Vec<Self>) {
        #[cfg(test)]
        super::instance_work::add(|c| c.order_expansions += 1);
        let mut end = key.local.len();
        for (at, child) in key.children.iter().rev() {
            if *at < end {
                stack.push(Self::Data(&key.local[*at..end]));
            }
            stack.push(Self::Child(child));
            end = *at;
        }
        if end > 0 {
            stack.push(Self::Data(&key.local[..end]));
        }
    }
}

impl<T: Ord> Ord for OrderKey<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        use Part::{Child, Data, End};
        let mut equal = std::collections::HashSet::new();
        let mut left = vec![Child(self)];
        let mut right = vec![Child(other)];
        loop {
            match (left.last(), right.last()) {
                (Some(End(a)), Some(End(b))) if a == b => {
                    equal.insert(*a);
                    left.pop();
                    right.pop();
                }
                (Some(End(_)), _) => {
                    left.pop();
                }
                (_, Some(End(_))) => {
                    right.pop();
                }
                (Some(Child(a)), Some(Child(b))) => {
                    let (a, b) = (*a, *b);
                    left.pop();
                    right.pop();
                    let pair = (std::ptr::from_ref(a), std::ptr::from_ref(b));
                    if !std::ptr::eq(a, b) && !equal.contains(&pair) {
                        left.push(End(pair));
                        right.push(End(pair));
                        Part::expand(a, &mut left);
                        Part::expand(b, &mut right);
                    }
                }
                (Some(Child(a)), _) => {
                    let key = *a;
                    left.pop();
                    Part::expand(key, &mut left);
                }
                (_, Some(Child(b))) => {
                    let key = *b;
                    right.pop();
                    Part::expand(key, &mut right);
                }
                (Some(Data(a)), Some(Data(b))) => {
                    let (a, b) = (*a, *b);
                    let n = a.len().min(b.len());
                    let order = a[..n].cmp(&b[..n]);
                    if order != Ordering::Equal {
                        return order;
                    }
                    left.pop();
                    right.pop();
                    if n < a.len() {
                        left.push(Data(&a[n..]));
                    }
                    if n < b.len() {
                        right.push(Data(&b[n..]));
                    }
                }
                _ => return left.len().cmp(&right.len()),
            }
        }
    }
}

impl<T: Ord> PartialOrd for OrderKey<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord> PartialEq for OrderKey<T> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl<T: Ord> Eq for OrderKey<T> {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_keys_keep_flat_lexicographic_order() {
        let mut part = OrderKey::default();
        part.push_str("ab");
        let part = Arc::new(part);
        let mut shared = OrderKey::default();
        shared.push('x');
        shared.append(part.clone());
        shared.append(part);
        shared.push('z');
        for text in ["", "xa", "xabab", "xababz", "xababzz", "xac", "y"] {
            let mut flat = OrderKey::default();
            flat.push_str(text);
            assert_eq!(shared.cmp(&flat), "xababz".cmp(text));
            assert_eq!(flat.cmp(&shared), text.cmp("xababz"));
        }
    }

    /// Two inventories can share no addresses yet agree through a repeated
    /// prefix. The last component still decides the comparison.
    #[test]
    fn independent_shared_prefixes_are_compared_once_per_level() {
        fn key(last: char) -> OrderKey<u8> {
            let mut node = OrderKey::default();
            node.push('a');
            for _ in 0..12 {
                let child = Arc::new(node);
                node = OrderKey::default();
                node.append(child.clone());
                node.append(child);
            }
            node.push(last);
            node
        }
        let left = key('b');
        let right = key('c');
        crate::semantic::instance_work::take();
        assert!(left < right);
        let work = crate::semantic::instance_work::take();
        assert!(work.order_expansions <= 2 * 13, "{work:?}");
    }
}
