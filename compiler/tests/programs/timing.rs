//! How a timing case judges its runs.
//!
//! A run's exit status is a lateness in milliseconds, 250 for 250 ms or more.
//! A hosted machine can leave a thread without a processor for tens of
//! milliseconds, so a run over its limit is set against what the host is
//! measured to have withheld: the time the program's threads were runnable
//! without a processor, which the runtime reports as `waited` with
//! `WF_SCHED_REPORT=2`, and the time by which the test process delivered the
//! input the program timed. Both cover more than the step that was late, so
//! they are upper bounds, and a run they account for is not counted as a
//! measurement of the runtime rather than as a pass. A run of 250 or more is
//! never accounted for, since its lateness has no known end.

use std::io::Write as _;
use std::process::Output;
use std::time::Duration;

/// Which runs a case compares with its limit: only the runs that qualify, or
/// every run, when a run that does not qualify promises the same.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Judged {
    #[cfg_attr(
        not(target_os = "linux"),
        allow(dead_code, reason = "only the Linux cases judge qualifying runs alone")
    )]
    Qualifying,
    Every,
}

/// What one run's lateness says.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Timing {
    /// Within the limit.
    Served,
    /// Over the limit by no more than the host withheld.
    HostHeld,
    /// Late, or an outcome that is no lateness.
    Late,
}

/// Judges the exit status `status` against `limit` milliseconds, `waited`
/// being the program's wait for a processor and `input_late` the delay of its
/// input. A part that was not measured is zero.
pub(super) fn judge(
    status: Option<i32>,
    limit: i32,
    waited: Option<Duration>,
    input_late: Duration,
) -> Timing {
    match status {
        Some(late) if (0..=limit).contains(&late) => Timing::Served,
        Some(late) if late > limit && late < 250 => {
            let excess = Duration::from_millis(u64::from((late - limit).unsigned_abs()));
            if excess <= waited.unwrap_or_default() + input_late {
                Timing::HostHeld
            } else {
                Timing::Late
            }
        }
        _ => Timing::Late,
    }
}

/// The wait the runtime reported in `stderr`.
fn reported_wait(stderr: &[u8]) -> Option<Duration> {
    String::from_utf8_lossy(stderr)
        .lines()
        .find_map(|line| line.strip_prefix("waited: us="))
        .map(|micros| Duration::from_micros(micros.parse().expect("the reported wait")))
}

/// Whether this host's kernel says how long a thread has waited for a
/// processor, in which case the runtime must report it.
fn kernel_reports_waits() -> bool {
    cfg!(target_os = "linux")
        && std::fs::read_to_string("/proc/self/schedstat")
            .is_ok_and(|text| text.split_whitespace().nth(1).is_some())
}

/// A case's limit and the runs it needs.
pub(super) struct Case<'a> {
    pub(super) name: &'a str,
    /// The counted runs the case needs; it makes at most twice as many.
    pub(super) wanted: usize,
    /// The largest lateness in milliseconds, which is also the exit status.
    pub(super) limit: i32,
    pub(super) judged: Judged,
    /// A status that stands for a lateness, and that lateness: the program
    /// saw that much time pass without the computation it times against
    /// having begun.
    pub(super) not_begun: Option<(i32, i32)>,
}

/// Makes runs until `case.wanted` of them qualify and measure the runtime, at
/// most twice that many, and answers a failure when a judged run is late or
/// too few runs counted. `run` gives a run's output and the delay of its input.
/// A run the host held is skipped, with a line a passing case shows too.
pub(super) fn require(
    case: &Case<'_>,
    run: impl FnMut() -> (Output, Duration),
    qualifies: impl Fn(&Output) -> bool,
) -> Option<String> {
    // Written past libtest's capture, so that the batch check can repeat the
    // lines from a passing job.
    require_noting(case, run, qualifies, &mut std::io::stderr())
}

/// [`require`], writing the line of each skipped run to `skipped`.
fn require_noting(
    case: &Case<'_>,
    mut run: impl FnMut() -> (Output, Duration),
    qualifies: impl Fn(&Output) -> bool,
    skipped: &mut impl std::io::Write,
) -> Option<String> {
    let Case {
        name,
        wanted,
        limit,
        judged,
        not_begun,
    } = *case;
    let mut seen = Vec::new();
    let mut counted = 0;
    for _ in 0..2 * wanted {
        let (output, input_late) = run();
        let counts = qualifies(&output);
        let code = output.status.code();
        let waited = reported_wait(&output.stderr);
        let late = match not_begun {
            Some((status, milliseconds)) if code == Some(status) => Some(milliseconds),
            _ => code,
        };
        let timing = judge(late, limit, waited, input_late);
        let drivers = String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| line.starts_with("driver: "))
            .collect::<Vec<_>>()
            .join(" | ");
        let measured = format!(
            "its threads waited {}, its input came {} ms late",
            waited.map_or("unknown".to_owned(), |wait| format!(
                "{} ms",
                wait.as_millis()
            )),
            input_late.as_millis()
        );
        seen.push(format!(
            "{code:?}{}: {measured} [{drivers}]",
            if counts { "" } else { " (not placed)" }
        ));
        let failure = |what: &str| {
            Some(format!(
                "{name}: {what}, limit {limit}:\n  {}\n{}",
                seen.join("\n  "),
                String::from_utf8_lossy(&output.stderr)
            ))
        };
        if counts || judged == Judged::Every {
            match timing {
                Timing::Late => return failure(&format!("a run ended with {code:?}")),
                Timing::HostHeld => {
                    // The form the batch check looks for.
                    writeln!(
                        skipped,
                        "a timing run of {name} is skipped: {} ms late, {measured}",
                        late.unwrap_or_default()
                    )
                    .expect("report a skipped run");
                    continue;
                }
                Timing::Served => {}
            }
        }
        if waited.is_none() && kernel_reports_waits() {
            return failure("a run reported no wait for a processor");
        }
        if counts {
            counted += 1;
            if counted == wanted {
                eprintln!(
                    "{name}: {wanted} runs within {limit}:\n  {}",
                    seen.join("\n  ")
                );
                return None;
            }
        }
    }
    Some(format!(
        "{name}: {counted} of {} runs measured the runtime, {wanted} needed, limit {limit}:\n  {}",
        seen.len(),
        seen.join("\n  ")
    ))
}

#[cfg(test)]
mod tests {
    use std::os::unix::process::ExitStatusExt as _;
    use std::process::ExitStatus;

    use super::*;

    #[test]
    fn a_run_over_its_limit_is_the_hosts_only_as_far_as_measured() {
        let judged = |status, waited: Option<u64>, input| {
            judge(
                Some(status),
                44,
                waited.map(Duration::from_millis),
                Duration::from_millis(input),
            )
        };
        assert_eq!(judged(30, Some(0), 0), Timing::Served);
        assert_eq!(judged(46, Some(1), 0), Timing::Late);
        assert_eq!(judged(46, Some(10), 0), Timing::HostHeld);
        assert_eq!(judged(46, Some(1), 46), Timing::HostHeld);
        assert_eq!(judged(250, Some(3000), 3000), Timing::Late);
        assert_eq!(judged(46, None, 0), Timing::Late);
        // 50 is what the held-statement case's 251 stands for.
        assert_eq!(judged(50, Some(5), 0), Timing::Late);
        assert_eq!(judged(50, Some(6), 0), Timing::HostHeld);
        assert_eq!(judged(251, Some(3000), 0), Timing::Late);
        assert_eq!(
            judge(None, 44, Some(Duration::from_secs(3)), Duration::ZERO),
            Timing::Late
        );
    }

    /// Runs `require` for two runs over outputs that ended with the statuses
    /// of `runs`, in turn, each with its reported wait in milliseconds.
    fn required(
        runs: &[(i32, u64)],
        not_begun: Option<(i32, i32)>,
        skipped: &mut Vec<u8>,
    ) -> Option<String> {
        let mut next = runs.iter().cycle();
        require_noting(
            &Case {
                name: "synthetic",
                wanted: 2,
                limit: 44,
                judged: Judged::Every,
                not_begun,
            },
            || {
                let &(status, waited) = next.next().expect("a run");
                let output = Output {
                    status: ExitStatus::from_raw(status << 8),
                    stdout: Vec::new(),
                    stderr: format!("waited: us={}\n", waited * 1000).into_bytes(),
                };
                (output, Duration::ZERO)
            },
            |_| true,
            skipped,
        )
    }

    #[test]
    fn skipped_runs_do_not_count_toward_a_case() {
        let mut skipped = Vec::new();
        assert_eq!(
            required(&[(46, 10), (3, 0), (3, 0)], None, &mut skipped),
            None
        );
        assert_eq!(
            String::from_utf8_lossy(&skipped),
            "a timing run of synthetic is skipped: 46 ms late, its threads waited 10 ms, \
             its input came 0 ms late\n"
        );
        let failure = required(
            &[(46, 10), (46, 10), (46, 10), (3, 0)],
            None,
            &mut Vec::new(),
        )
        .expect("one counted run of four");
        assert!(
            failure.contains("1 of 4 runs measured the runtime, 2 needed"),
            "{failure}"
        );
        assert!(
            failure.contains("Some(46): its threads waited 10 ms, its input came 0 ms late"),
            "{failure}"
        );
        assert!(!failure.contains("a run ended with"), "{failure}");
    }

    #[test]
    fn a_status_for_a_computation_not_begun_reads_as_its_lateness() {
        let runs = [(251, 6), (3, 0), (3, 0)];
        assert_eq!(required(&runs, Some((251, 50)), &mut Vec::new()), None);
        for (waited, not_begun) in [(5, Some((251, 50))), (3000, None)] {
            let failure =
                required(&[(251, waited)], not_begun, &mut Vec::new()).expect("a late run");
            assert!(failure.contains("a run ended with Some(251)"), "{failure}");
        }
    }
}
