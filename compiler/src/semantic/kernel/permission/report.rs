//! The permission report of one function: one line for each adjacent pair
//! of statements and each counted loop, saying whether its members may be
//! executed overlapped or why not, each accumulated cell with its row or
//! mark, and a separation certificate's verdict.

use super::{Accumulation, Apart, Disposition, Exclusion, Overlapping, Permissions, Resting, Verdict};
use crate::NodePath;

/// The report's lines, each node spelled by `spell`.
pub(crate) fn lines(permissions: &Permissions, spell: impl Fn(&NodePath) -> String) -> Vec<String> {
    let mut lines = Vec::new();
    for pair in &permissions.pairs {
        lines.push(format!(
            "PAR-1 {} then {}: {}",
            spell(&pair.first),
            spell(&pair.second),
            verdict(&pair.verdict, &spell)
        ));
    }
    for counted in &permissions.loops {
        let mut line = format!("PAR-2 {}: {}", spell(&counted.node), verdict(&counted.verdict, &spell));
        if !counted.cells.is_empty() {
            let cells = counted
                .cells
                .iter()
                .map(|cell| match cell.accumulation {
                    Accumulation::Row(row) => format!("{} by `{row}`", spell(&cell.node)),
                    Accumulation::Mark(_) => format!("{} by a mark", spell(&cell.node)),
                })
                .collect::<Vec<_>>();
            line.push_str(&format!("; accumulates {}", cells.join(", ")));
        }
        lines.push(line);
        if let Some(apart) = &counted.apart {
            lines.push(format!(
                "PAR-3 {}: {}",
                spell(&counted.node),
                match apart {
                    Apart::Holds => "the certificate holds".to_owned(),
                    Apart::Rejects { overlapping, .. } => format!("the certificate rejects: {}", overlap(overlapping, &spell)),
                    Apart::Rejected(rejection) => format!("the certificate is rejected by {}: {}", rejection.rule(), format!("{rejection:?}").chars().take(900).collect::<String>()),
                    Apart::Unproved(why) => format!("not proved: {why}"),
                    Apart::Gap(why) => format!("not judged: {why}"),
                }
            ));
        }
    }
    lines
}

fn verdict(verdict: &Verdict, spell: &impl Fn(&NodePath) -> String) -> String {
    match verdict {
        Verdict::Granted => "granted".to_owned(),
        Verdict::NotGranted(overlapping) => format!("not granted: {}", overlap(overlapping, spell)),
        Verdict::Excluded(exclusion) => format!(
            "not granted: {}",
            match exclusion {
                Exclusion::MayWait => "a member may wait",
                Exclusion::OneWordCell => "a call's declared boundary reaches a one-word cell",
                Exclusion::SharedHandle => "a member writes or consumes an outside place that holds a shared handle",
                Exclusion::Leaves => "a member has an edge that leaves it",
            }
        ),
        Verdict::Rests(resting) => format!("not granted: {}", rests(resting, spell)),
    }
}

fn rests(resting: &Resting, spell: &impl Fn(&NodePath) -> String) -> String {
    match resting {
        Resting::Obligation { at, what } => {
            format!("{what} {} is not derived without what the members before establish", spell(at))
        }
        Resting::Paths { at, first, second } => format!(
            "{first} and {second} at {} are not proved apart without what the members before establish",
            spell(at)
        ),
        Resting::Separation { of, overlapping } => {
            let pair = overlapping
                .as_ref()
                .map_or_else(String::new, |overlapping| format!(": {}", overlap(overlapping, spell)));
            format!(
                "the certificate of {} does not hold without what the members before establish{pair}",
                spell(of)
            )
        }
        Resting::Unjudged(why) => format!("the members alone are not judged: {why}"),
    }
}

fn overlap(overlapping: &Overlapping, spell: &impl Fn(&NodePath) -> String) -> String {
    let kind = |writes: bool| if writes { "write" } else { "read" };
    format!(
        "the {} {} and the {} {} {}",
        kind(overlapping.first.kind.writes()),
        spell(&overlapping.first.node),
        kind(overlapping.second.kind.writes()),
        spell(&overlapping.second.node),
        match overlapping.disposition {
            Disposition::Refuted => "meet",
            Disposition::Open => "are not proved disjoint",
            Disposition::OverCeiling(_) => "reach a ceiling of the derivation",
        }
    )
}
