//! Independent small cases for the written graph. The compiler's instance
//! inventory cannot serve as the input to a test of early refusal.
#![forbid(unsafe_code)]

mod model;
use model::*;
use std::collections::BTreeSet;

fn key(target: usize, args: &[Id]) -> Key {
    Key { target, args: args.to_vec() }
}

fn pair(separate: bool, reverse: bool) {
    // The concrete projection of small/sources.wf. Only the two calls in
    // main are closed as written. The third declaration has no path to leaf.
    let mut g = Graph::new(5);
    let [x, y, z] = [8, 16, 32].map(|n| g.terms.atom(n));
    let a = g.terms.param(1, 0);
    let b = g.terms.param(1, 1);
    let c = g.terms.param(2, 0);
    let (s, t) = (Origin::Site(10), Origin::Site(11));
    let leaf = 3;
    g.root(Origin::Ordinary(0), key(0, &[]));
    g.root(Origin::Ordinary(4), key(4, &[]));
    g.apply(0, 10, key(1, &[x, y]));
    g.apply(0, 11, key(2, &[if separate { z } else { x }]));
    g.apply(1, 12, key(leaf, &[a]));
    g.apply(1, 13, key(leaf, &[b]));
    g.apply(2, 14, key(leaf, &[c]));
    if reverse {
        g.reverse();
    }
    let xy = BTreeSet::from([vec![x], vec![y]]);
    let xyz = BTreeSet::from([vec![x], vec![y], vec![z]]);
    let check_sets = |sets: &Counts| {
        assert_eq!(sets.by_origin.len(), 2);
        assert_eq!(sets.by_origin[&(leaf, s)], xy);
        assert_eq!(sets.by_origin[&(leaf, t)], BTreeSet::from([vec![if separate { z } else { x }]]));
        assert_eq!(&sets.union[&leaf], if separate { &xyz } else { &xy });
    };
    let eligible = g.eligible();
    assert_eq!(eligible[&leaf], BTreeSet::from([s, t]));
    assert_eq!(eligible.len(), 1);
    let full = g.complete().unwrap();
    check_sets(&full.counts);
    assert_eq!(full.counts.minimum(&eligible), (2, if separate { 2 } else { 1 }));
    for limit in [Limit::A, Limit::B(1), Limit::B(2), Limit::C(1), Limit::C(2)] {
        let walk = g.bounded(limit).unwrap();
        assert_eq!(walk.eligible[&leaf], BTreeSet::from([s, t]));
        match limit {
            Limit::A | Limit::B(1) => {
                let excess = walk.excess.as_ref().unwrap();
                assert_eq!((excess.target, excess.origin), (leaf, Some(s)));
                assert_eq!(excess.vectors, xy);
            }
            Limit::C(1) if separate => {
                let excess = walk.excess.as_ref().unwrap();
                assert_eq!((excess.target, excess.origin), (leaf, None));
                assert_eq!(excess.vectors, xyz);
            }
            _ => {
                assert!(walk.excess.is_none());
                assert_eq!(walk.pending, 0);
                check_sets(&walk.counts);
            }
        }
    }
}

#[test]
fn two_closed_sites_and_one_implicit_target() {
    for reverse in [false, true] {
        pair(false, reverse);
        pair(true, reverse);
    }
}

#[test]
fn each_recursive_position_resets_independently() {
    let mut g = Graph::new(1);
    let x = g.terms.atom(8);
    let y = g.terms.atom(16);
    let a = g.terms.param(0, 0);
    let b = g.terms.param(0, 1);
    let s = Origin::Site(0);
    g.root(s, key(0, &[x, x]));
    g.apply(0, 1, key(0, &[y, b]));
    g.apply(0, 2, key(0, &[a, y]));
    let full = g.complete().unwrap();
    assert_eq!(full.requests.len(), 4);
    assert_eq!(full.counts.by_origin[&(0, s)], BTreeSet::from([vec![y, x], vec![x, y], vec![y, y]]));
    for limit in [Limit::B(2), Limit::C(2)] {
        assert_eq!(g.bounded(limit).unwrap().excess.unwrap().vectors.len(), 3);
    }
    let walk = g.bounded(Limit::B(3)).unwrap();
    assert_eq!(walk.counts, full.counts);
    assert!(walk.excess.is_none());
    assert_eq!(walk.work.expansions, 4);
    assert_eq!(walk.work.repeats, 5);
}

fn chain(depth: usize, constructors: &[usize], doubled_child: bool) -> Graph {
    let mut g = Graph::new(depth + 1);
    let x = g.terms.atom(8);
    g.root(Origin::Site(0), key(0, &[x]));
    for level in 0..depth {
        let p = g.terms.param(level, 0);
        for (i, target) in constructors.iter().enumerate() {
            let children = if doubled_child { vec![p, p] } else { vec![p] };
            let t = g.terms.intern(Term::Type(*target, children));
            g.apply(level, 1 + 2 * level + i, key(level + 1, &[t]));
        }
    }
    g
}

#[test]
fn duplicate_calls_preserve_sites_without_expanding_twice() {
    for (constructors, keys, edges) in [(&[1, 2][..], 7, 6), (&[1, 1], 3, 4), (&[1][..], 3, 2)] {
        let g = chain(2, constructors, false);
        let mut full = g.complete().unwrap();
        assert_eq!(full.requests.len(), keys);
        assert_eq!(full.requests.values().map(Vec::len).sum::<usize>(), edges);
        let walk = g.bounded(Limit::B(4)).unwrap();
        assert!(walk.excess.is_none());
        let ids = full.terms.import(&walk.terms);
        assert_eq!(walk.counts.translate(&ids), full.counts);
        assert_eq!(walk.work.expansions, keys);
        assert_eq!(walk.work.edges, edges);
    }
    let walk = chain(2, &[1], true).bounded(Limit::A).unwrap();
    assert!(walk.excess.is_none());
    assert_eq!(walk.work.new_terms, 2);
}

#[test]
fn first_excess_needs_no_suffix() {
    let mut g = chain(3, &[1, 2], false);
    for limit in [Limit::A, Limit::B(1), Limit::C(1)] {
        let walk = g.bounded(limit).unwrap();
        assert_eq!(walk.work.edges, 2);
        assert_eq!(walk.work.expansions, 1);
        // Root, queued child, and the key whose arrival proves excess.
        assert_eq!(walk.work.distinct_keys, 3, "discovered through the excess");
        assert_eq!(walk.work.expanded_keys, 1);
        assert_eq!(walk.pending, 1);
        let excess = walk.excess.as_ref().unwrap();
        assert_eq!(excess.vectors.len(), 2);
        assert_eq!(excess.target, 1);
        assert_eq!(walk.paths().into_iter().collect::<BTreeSet<_>>(), BTreeSet::from([vec![1], vec![2]]));
        println!("refusal\t{limit:?}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            walk.work.distinct_keys, walk.work.expanded_keys, walk.work.expansions,
            walk.work.attempts, walk.work.edges, walk.work.repeats, walk.work.new_terms,
            walk.pending, excess.target, excess.vectors.len());
    }
    // The excess can also be a key already discovered as a separate seed.
    let x = g.terms.atom(8);
    let child = g.terms.intern(Term::Type(2, vec![x]));
    g.root(Origin::Site(9), key(1, &[child]));
    let walk = g.bounded(Limit::A).unwrap();
    assert!(walk.excess.is_some());
    assert_eq!((walk.work.distinct_keys, walk.work.expanded_keys, walk.pending), (3, 1, 2));
}

#[test]
fn a_shared_key_keeps_both_origins_and_the_bound_vector() {
    let mut g = Graph::new(5);
    let x = g.terms.atom(8);
    let y = g.terms.atom(16);
    let p = g.terms.param(1, 0);
    let arg = g.terms.param(2, 0);
    let left = g.terms.intern(Term::Function(key(4, &[x])));
    let right = g.terms.intern(Term::Function(key(4, &[y])));
    let first = g.terms.intern(Term::Function(key(2, &[left])));
    let second = g.terms.intern(Term::Function(key(2, &[right])));
    assert_ne!(first, second);
    g.root(Origin::Ordinary(0), key(0, &[]));
    g.apply(0, 10, key(1, &[first]));
    g.apply(0, 11, key(1, &[first]));
    g.apply(0, 12, key(1, &[second]));
    g.root(Origin::Symbolic(1), key(1, &[p]));
    g.bound(1, 20, 0, BTreeSet::from([2]));
    g.apply(2, 21, key(3, &[arg]));
    let full = g.complete().unwrap();
    let walk = g.bounded(Limit::A).unwrap();
    assert!(walk.excess.is_none());
    assert_eq!(walk.counts, full.counts);
    assert_eq!(walk.work.distinct_keys, full.requests.len());
    assert_eq!(walk.work.expanded_keys, full.requests.len());
    assert!(walk.work.expansions > walk.work.distinct_keys);
    assert!(walk.eligible[&3].contains(&Origin::Symbolic(1)));
    assert!(!walk.counts.by_origin.contains_key(&(3, Origin::Symbolic(1))));
    for (site, value) in [(10, left), (11, left), (12, right)] {
        assert_eq!(walk.counts.by_origin[&(3, Origin::Site(site))], BTreeSet::from([vec![value]]));
    }
}

fn circuit(inputs: &[(u64, u64)], correlated: bool) -> Graph {
    let mut g = Graph::new(5);
    let bits = [0, 1].map(|n| g.terms.intern(Term::Value(8, n)));
    let max = g.terms.intern(Term::Value(8, 255));
    let args = [0, 1].map(|n| g.terms.param(0, n));
    g.root(Origin::Site(0), key(0, &bits));
    for (i, &(a, b)) in inputs.iter().enumerate() {
        g.apply(0, i + 1, key(1, &[args[a as usize], args[b as usize]]));
    }
    let x = g.terms.param(1, 0);
    let y = g.terms.param(1, 1);
    let rhs = if correlated { x } else { y };
    let complement = g.terms.operation(8, 255, '-', bits[1], rhs, 5).unwrap();
    g.apply(1, 5, key(2, &[x, complement]));
    let a = g.terms.param(2, 0);
    let b = g.terms.param(2, 1);
    let product = g.terms.operation(8, 255, '*', a, b, 6).unwrap();
    g.apply(2, 6, key(3, &[product]));
    let bit = g.terms.param(3, 0);
    let result = g.terms.operation(8, 255, '+', max, bit, 7).unwrap();
    g.apply(3, 7, key(4, &[result]));
    g
}

#[test]
fn only_the_last_assignment_overflows() {
    let inputs = [(0, 0), (0, 1), (1, 1), (1, 0)];
    let outside = ConstError { site: 7, value: Some(256) };
    for correlated in [true, false] {
        for &pair in &inputs {
            let graph = circuit(&[pair], correlated);
            let bad = !correlated && pair == (1, 0);
            let expected = bad.then_some(outside.clone());
            assert_eq!(graph.complete().err(), expected);
            let walk = graph.bounded(Limit::A);
            if !bad {
                let walk = walk.as_ref().unwrap();
                assert!(walk.excess.is_none());
                let mut terms = walk.terms.clone();
                let max = terms.intern(Term::Value(8, 255));
                assert_eq!(walk.counts.union[&4], BTreeSet::from([vec![max]]));
            }
            assert_eq!(walk.err(), expected);
        }
        let mut graph = circuit(&inputs, correlated);
        for _ in 0..2 {
            let expected = (!correlated).then_some(outside.clone());
            assert_eq!(graph.complete().err(), expected);
            for limit in [Limit::B(4), Limit::C(4)] {
                let walk = graph.bounded(limit);
                if correlated {
                    assert!(walk.as_ref().unwrap().excess.is_none());
                }
                assert_eq!(walk.err(), expected);
            }
            let early = graph.bounded(Limit::A).unwrap();
            assert_eq!(early.excess.unwrap().target, 1);
            assert_eq!(early.work.expansions, 1);
            graph.reverse();
        }
    }
}

// Decls: 0 main, 1 grow, 2 leaf, 3 other, 4 relay. Main fixes grow at one
// closed site; grow names leaf with two vectors. The unrelated `other`
// reaches leaf through relay from a closed site of its own.
fn unrelated(with_other: bool) -> Graph {
    let mut g = Graph::new(5);
    let x = g.terms.atom(8);
    let t = g.terms.param(1, 0);
    let boxed = g.terms.intern(Term::Type(20, vec![t]));
    let optional = g.terms.intern(Term::Type(21, vec![t]));
    g.root(Origin::Ordinary(0), key(0, &[]));
    g.apply(0, 10, key(1, &[x]));
    g.apply(1, 11, key(2, &[boxed]));
    g.apply(1, 12, key(2, &[optional]));
    if with_other {
        let boxed_x = g.terms.intern(Term::Type(20, vec![x]));
        let r = g.terms.param(4, 0);
        g.root(Origin::Ordinary(3), key(3, &[]));
        g.apply(3, 13, key(4, &[boxed_x]));
        g.apply(4, 14, key(2, &[r]));
    }
    g
}

#[test]
fn an_unrelated_declaration_moves_only_the_pooled_verdict() {
    for with_other in [false, true] {
        let g = unrelated(with_other);
        let full = g.complete().unwrap();
        let eligible = g.eligible();
        assert_eq!(eligible[&2].len(), if with_other { 2 } else { 1 });
        assert_eq!(full.counts.minimum(&eligible), (2, if with_other { 1 } else { 2 }));
        for limit in [Limit::A, Limit::B(2), Limit::C(1)] {
            let walk = g.bounded(limit).unwrap();
            // Only the pool's verdict depends on the unrelated declaration.
            let refused = match limit {
                Limit::A => true,
                Limit::C(_) => !with_other,
                Limit::B(_) => false,
            };
            assert_eq!(walk.excess.is_some(), refused, "{limit:?} with other {with_other}");
            if let Some(excess) = &walk.excess {
                assert_eq!(excess.target, 2);
                assert_eq!(excess.vectors.len(), 2);
                let origin = if matches!(limit, Limit::C(_)) { None } else { Some(Origin::Site(10)) };
                assert_eq!(excess.origin, origin);
                // Both refused vectors' paths start at grow's closed site.
                let paths: BTreeSet<_> = walk.paths().into_iter().collect();
                assert_eq!(paths, BTreeSet::from([vec![10, 11], vec![10, 12]]));
            }
            println!("unrelated\t{with_other}\t{limit:?}\t{}", if refused { "excess" } else { "complete" });
        }
    }
}

// Decls: 0 main, 1 fan, 2 leaf, 3.. one relay per closed site. A fan names
// leaf with `width` vectors from one closed site; each of `others` closed
// sites reaches leaf with one shared vector through its own relay.
fn fan(width: usize, others: usize) -> Graph {
    let mut g = Graph::new(3 + others);
    let x = g.terms.atom(8);
    let t = g.terms.param(1, 0);
    g.root(Origin::Ordinary(0), key(0, &[]));
    g.apply(0, 100, key(1, &[x]));
    for i in 0..width {
        let wrapped = g.terms.intern(Term::Type(20 + i, vec![t]));
        g.apply(1, 200 + i, key(2, &[wrapped]));
    }
    for i in 0..others {
        let relay = 3 + i;
        let r = g.terms.param(relay, 0);
        g.apply(0, 300 + i, key(relay, &[x]));
        g.apply(relay, 400 + i, key(2, &[r]));
    }
    g
}

#[test]
fn families_report_their_least_limits() {
    for depth in 1..=6 {
        // Each level doubles the vectors one origin brings to the next.
        let g = chain(depth, &[1, 2], false);
        let full = g.complete().unwrap();
        let least = full.counts.minimum(&g.eligible());
        assert_eq!(least, (1 << depth, 1 << depth));
        assert_eq!(full.requests.len(), (1 << (depth + 1)) - 1);
        println!("family\tchain\t{depth}\t{}\t{}\t{}", least.0, least.1, full.requests.len());
    }
    for width in 1..=6 {
        // One origin's fan alone, then beside as many one-vector origins.
        for others in [0, width] {
            let g = fan(width, others);
            let full = g.complete().unwrap();
            let least = full.counts.minimum(&g.eligible());
            // The relays' shared vector is distinct from every fanned one.
            let vectors = width + usize::from(others > 0);
            assert_eq!(least, (width, vectors.div_ceil(1 + others)), "width {width} others {others}");
            assert_eq!(full.counts.union[&2].len(), vectors);
            let name = if others == 0 { "fan" } else { "fan-beside-origins" };
            println!("family\t{name}\t{width}\t{}\t{}\t{}", least.0, least.1, full.requests.len());
        }
    }
}
