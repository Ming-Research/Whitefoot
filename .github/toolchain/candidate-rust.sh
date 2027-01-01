#!/usr/bin/env bash

# Source this from the release recipe. Cargo and rustup both resolve settings
# from their working directory, even when Cargo receives --manifest-path.
candidate_rust() (
    cd "$1/compiler" || exit 1
    shift
    if [[ ! -f rust-toolchain.toml && ! -f rust-toolchain &&
          ! -f ../rust-toolchain.toml && ! -f ../rust-toolchain ]]; then
        # Historical candidates without a declaration used stable.
        export RUSTUP_TOOLCHAIN=stable
    fi
    "$@"
)
