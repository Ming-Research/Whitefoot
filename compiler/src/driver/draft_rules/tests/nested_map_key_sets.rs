//! [PAR-1, PRE-1] maps deeper than a field, which the draft alone places: in
//! a payload, in a box and as another map's entry, whose entries depend on
//! the key set that selected the map too. Both checkers must read every such
//! set where the entries are used.

use super::super::FrontEnd;
use super::super::with_checked_program_using;
use crate::semantic::kernel::permission::Verdict;
use crate::semantic::kernel::permission::recording::Recording;
use crate::{CompilerLimits, RuleSet, SourceInput};

const ITEMS: &str = "const letters: Array<u8, 2> =[97_u8, 98_u8];

fn total(entries: &Entries<u64>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}

";

/// A use of the entries of a map that is an entry of `outer`, beside a write
/// of the set `written`; the others are only read.
fn map_of_maps(written: &str) -> String {
    let read = ["first", "second", "third"]
        .into_iter()
        .filter(|set| *set != written)
        .map(|set| format!("reads({set})"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "fn probe(outer: &ConcurrentHashMap<ConcurrentHashMap<u64>>, first: &KeySet, second: &KeySet, third: &KeySet) -> result: u64 reads(outer), {read}, writes({written}) {{
  let maps = &outer^[first^];
  let spare = third^.len;
  if 0_u64 < maps^.len {{
    match maps^[0_u64] {{
      Some(value: inner) => {{
        let entries = &inner^[second^];
        let count = total(entries: entries);
        fill(keys: {written});
        return count +wrap spare;
      }}
      None() => {{
      }}
    }}
  }}
  return 0_u64;
}}
"
    )
}

/// Whether the active checker and the new one permit the calls of `total`
/// and `fill` in `probe` to overlap, or why there is no verdict.
fn verdicts(probe: &str) -> Result<(bool, bool), String> {
    let source = format!("{ITEMS}{probe}");
    let recording = Recording::start();
    let active = with_checked_program_using(
        &[SourceInput::new("draft.wf", source.as_bytes())],
        None,
        CompilerLimits::default(),
        FrontEnd::under(RuleSet::Draft),
        crate::VerdictScope::BUNDLE,
        |checked, _| Ok(checked.data.permission.clone()),
    );
    let groups = recording.finish();
    let active = active.map_err(|failure| failure.to_string())?;
    let table = active.named("probe").ok_or("no permission table")?;
    let old = table
        .pairs
        .iter()
        .find(|pair| pair.first.callee_name == "total" && pair.second.callee_name == "fill")
        .ok_or("the active checker has no such pair")?;
    let record = groups
        .iter()
        .filter(|group| group.old.is_some())
        .flat_map(|group| &group.functions)
        .find(|record| record.function == "probe")
        .ok_or("the new checker does not judge it")?;
    let new = record
        .permissions
        .as_ref()
        .map_err(|failure| failure.0.clone())?
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).contains("total(") && record.spell(&pair.second).contains("fill("))
        .ok_or("the new checker has no such pair")?;
    Ok((old.verdict.is_eligible(), matches!(new.verdict, Verdict::Granted)))
}

#[test]
fn entries_of_a_map_inside_a_map_a_box_or_a_payload_depend_on_every_set_that_selected_them() {
    let boxed = "fn probe(m: &Box<ConcurrentHashMap<u64>>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  let entries = &m^.inner[keys^];
  let count = total(entries: entries);
  fill(keys: keys);
  return count;
}
";
    let payload = "fn probe(m: &Option<ConcurrentHashMap<u64>>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  match m^ {
    Some(value: map) => {
      let entries = &map^[keys^];
      let count = total(entries: entries);
      fill(keys: keys);
      return count;
    }
    None() => {
      return 0_u64;
    }
  }
}
";
    let rows = [
        ("the outer set", map_of_maps("first"), false),
        ("the inner set", map_of_maps("second"), false),
        ("a third set", map_of_maps("third"), true),
        ("a boxed map's set", boxed.to_owned(), false),
        ("a payload map's set", payload.to_owned(), false),
    ];
    let wrong = rows
        .into_iter()
        .map(|(name, probe, overlaps)| (name, verdicts(&probe), overlaps))
        .filter(|(_, found, overlaps)| *found != Ok((*overlaps, *overlaps)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{wrong:#?}");
}
