# Rust toolchain and formatting baseline

The [host probe](https://github.com/Ming-Research/Whitefoot/actions/runs/52686808090)
ran the settings and format recipe of commit `3663d36d973ca0e80b07df108e361731acbf669e`
on Ubuntu 24.04 x86-64, macOS 15 arm64 and Windows Server 2025 x86-64.
After `rustup default stable`, each host used Rust and Cargo 1.100.1 outside the
checkout. Inside it, each selected `nightly-2026-12-11`, with Rust and Cargo
1.102.0-nightly, Clippy 0.1.102 and rustfmt 1.12.0-nightly. On each host the
formatter's check exited 1 and printed 8,253 diff hunks, starting in
`compiler/src/semantic/kernel/property/source.rs`. This is the hunk count, not
the file count. The probe records tool selection and formatting, without
running a release or package qualification.

The release builds run Cargo in the source checkout. The package qualification
workflow instead builds some test executables from outside the candidate
checkout, naming the candidate only through `--manifest-path`. Those call
sites also need to resolve Rust from the candidate's checkout.
